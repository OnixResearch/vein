//! Token interning, allocation-free 64-bit shingling, and MinHash/LSH signatures.
//!
//! Tokens are interned once to dense `u32` IDs; each `width`-gram window is then
//! hashed with a SplitMix64 chain (no per-window heap allocation, no cryptographic
//! hashing). Shingle sets are stored as sorted, deduplicated `Vec<u64>` so overlap
//! is a linear merge ([`sorted_intersection_count`]).
//!
//! Shingle hashes depend on interner IDs, so shingle sets are only comparable when
//! produced through the same [`TokenInterner`].

use std::collections::HashMap;

/// Number of MinHash permutations per signature.
pub const MINHASH_SIZE: usize = 128;
/// Number of LSH bands.
pub const LSH_BANDS: usize = 16;
/// Rows (signature slots) per LSH band; `LSH_BANDS * LSH_ROWS == MINHASH_SIZE`.
pub const LSH_ROWS: usize = 8;

const GOLDEN_GAMMA: u64 = 0x9E37_79B9_7F4A_7C15;
const MINHASH_SEED: u64 = 0x5EA1_C0DE_D15C_0FF5;

/// SplitMix64 finalizer: a fast, well-avalanched 64-bit bijection.
#[inline]
pub const fn mix64(mut z: u64) -> u64 {
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// Maps token strings to dense `u32` IDs in first-seen order.
#[derive(Debug, Default, Clone)]
pub struct TokenInterner {
    ids: HashMap<String, u32>,
}

impl TokenInterner {
    pub fn new() -> Self {
        Self::default()
    }

    /// Return the ID for `s`, assigning the next dense ID on first sight.
    ///
    /// IDs saturate at `u32::MAX` (more than four billion distinct tokens).
    pub fn intern(&mut self, s: &str) -> u32 {
        if let Some(&id) = self.ids.get(s) {
            return id;
        }
        let id = u32::try_from(self.ids.len()).unwrap_or(u32::MAX);
        self.ids.insert(s.to_owned(), id);
        id
    }

    /// Intern every token of a normalized stream.
    pub fn intern_slice(&mut self, tokens: &[String]) -> Vec<u32> {
        tokens.iter().map(|t| self.intern(t)).collect()
    }

    /// Number of distinct tokens interned so far.
    pub fn len(&self) -> usize {
        self.ids.len()
    }

    pub fn is_empty(&self) -> bool {
        self.ids.is_empty()
    }
}

/// Hash every `width`-gram window of interned token IDs into a sorted, deduplicated set.
///
/// The window hash is an order-sensitive SplitMix64 chain, so it is identical across
/// platforms and runs for the same IDs.
pub fn compute_shingles_u32(tokens: &[u32], width: usize) -> Vec<u64> {
    if width == 0 || tokens.len() < width {
        return Vec::new();
    }
    let mut out: Vec<u64> = tokens
        .windows(width)
        .map(|win| {
            let h = win.iter().fold(GOLDEN_GAMMA, |h, &id| {
                mix64(h.wrapping_add(GOLDEN_GAMMA) ^ u64::from(id))
            });
            mix64(h ^ width as u64)
        })
        .collect();
    out.sort_unstable();
    out.dedup();
    out
}

/// Count common elements of two ascending, deduplicated slices in linear time.
pub fn sorted_intersection_count(a: &[u64], b: &[u64]) -> usize {
    let (mut i, mut j, mut n) = (0, 0, 0);
    while i < a.len() && j < b.len() {
        match a[i].cmp(&b[j]) {
            std::cmp::Ordering::Less => i += 1,
            std::cmp::Ordering::Greater => j += 1,
            std::cmp::Ordering::Equal => {
                n += 1;
                i += 1;
                j += 1;
            }
        }
    }
    n
}

/// Fixed `(a, b)` permutation parameters derived from a SplitMix64 stream; `a` is odd.
const MINHASH_PERMS: [(u64, u64); MINHASH_SIZE] = build_minhash_perms();

const fn build_minhash_perms() -> [(u64, u64); MINHASH_SIZE] {
    let mut perms = [(0u64, 0u64); MINHASH_SIZE];
    let mut state = MINHASH_SEED;
    let mut k = 0;
    while k < MINHASH_SIZE {
        state = state.wrapping_add(GOLDEN_GAMMA);
        let a = mix64(state) | 1;
        state = state.wrapping_add(GOLDEN_GAMMA);
        let b = mix64(state);
        perms[k] = (a, b);
        k += 1;
    }
    perms
}

/// 128-slot MinHash signature of a shingle set.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MinHashSignature(pub [u64; MINHASH_SIZE]);

impl MinHashSignature {
    /// Compute the signature; slot `k` is `min over x of mix64(a_k * x + b_k)`.
    ///
    /// An empty set yields all `u64::MAX` slots.
    pub fn from_shingles(shingles: &[u64]) -> Self {
        let mut sig = [u64::MAX; MINHASH_SIZE];
        for &x in shingles {
            for (slot, &(a, b)) in sig.iter_mut().zip(MINHASH_PERMS.iter()) {
                let h = mix64(a.wrapping_mul(x).wrapping_add(b));
                if h < *slot {
                    *slot = h;
                }
            }
        }
        Self(sig)
    }

    /// Fraction of agreeing slots: an unbiased Jaccard estimate.
    pub fn estimated_jaccard(&self, other: &Self) -> f64 {
        let eq = self.0.iter().zip(other.0.iter()).filter(|(x, y)| x == y).count();
        eq as f64 / MINHASH_SIZE as f64
    }
}

/// Hash each band of `LSH_ROWS` signature slots into a 64-bit bucket key, tagged by band index.
pub fn lsh_band_keys(sig: &MinHashSignature) -> [(u8, u64); LSH_BANDS] {
    let mut keys = [(0u8, 0u64); LSH_BANDS];
    for (band, (key, rows)) in keys.iter_mut().zip(sig.0.chunks_exact(LSH_ROWS)).enumerate() {
        let seed = mix64(GOLDEN_GAMMA.wrapping_mul(band as u64 + 1));
        let h = rows.iter().fold(seed, |h, &v| mix64(h.wrapping_add(GOLDEN_GAMMA) ^ v));
        // `band < LSH_BANDS == 16`, so the narrowing is lossless.
        *key = (band as u8, h);
    }
    keys
}

#[cfg(test)]
mod tests {
    use super::*;

    fn toks(s: &str) -> Vec<String> {
        s.split_whitespace().map(str::to_owned).collect()
    }

    #[test]
    fn interner_assigns_dense_stable_ids() {
        let mut it = TokenInterner::new();
        let ids = it.intern_slice(&toks("fn $v0 ( ) fn $v0"));
        assert_eq!(ids, vec![0, 1, 2, 3, 0, 1]);
        assert_eq!(it.len(), 4);
        assert_eq!(it.intern("("), 2);
    }

    #[test]
    fn shingles_are_sorted_deduped_and_order_sensitive() {
        let a = compute_shingles_u32(&[1, 2, 3, 1, 2, 3, 1, 2, 3], 3);
        // Windows: 123, 231, 312 repeated -> 3 distinct.
        assert_eq!(a.len(), 3);
        assert!(a.windows(2).all(|w| w[0] < w[1]));
        let fwd = compute_shingles_u32(&[1, 2, 3], 3);
        let rev = compute_shingles_u32(&[3, 2, 1], 3);
        assert_ne!(fwd, rev);
        assert_eq!(fwd, compute_shingles_u32(&[1, 2, 3], 3));
        assert!(compute_shingles_u32(&[1, 2], 3).is_empty());
        assert!(compute_shingles_u32(&[1, 2], 0).is_empty());
    }

    #[test]
    fn sorted_intersection_counts_common_elements() {
        assert_eq!(sorted_intersection_count(&[1, 3, 5, 7], &[2, 3, 4, 7, 9]), 2);
        assert_eq!(sorted_intersection_count(&[], &[1]), 0);
        assert_eq!(sorted_intersection_count(&[4, 5], &[4, 5]), 2);
    }

    #[test]
    fn minhash_estimates_jaccard_and_bands_collide_for_identical_sets() {
        let base: Vec<u32> = (0..400).map(|i| (i * 7919 % 1013) as u32).collect();
        let mut near = base.clone();
        near[200] = 5000;
        let sa = compute_shingles_u32(&base, 5);
        let sb = compute_shingles_u32(&near, 5);
        let true_j = sorted_intersection_count(&sa, &sb) as f64
            / (sa.len() + sb.len() - sorted_intersection_count(&sa, &sb)) as f64;
        let ma = MinHashSignature::from_shingles(&sa);
        let mb = MinHashSignature::from_shingles(&sb);
        assert!((ma.estimated_jaccard(&mb) - true_j).abs() < 0.15);
        assert_eq!(ma, MinHashSignature::from_shingles(&sa));

        let ka = lsh_band_keys(&ma);
        assert_eq!(ka, lsh_band_keys(&ma));
        assert!(ka.iter().enumerate().all(|(i, (b, _))| usize::from(*b) == i));
        let kb = lsh_band_keys(&mb);
        assert!(ka.iter().zip(kb.iter()).any(|(x, y)| x == y));
    }

    #[test]
    fn minhash_perms_have_odd_multipliers() {
        assert!(MINHASH_PERMS.iter().all(|(a, _)| a & 1 == 1));
    }
}
