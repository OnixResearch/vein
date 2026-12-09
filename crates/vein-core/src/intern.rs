//! Content-addressed, allocation-light 64-bit shingling and MinHash/LSH signatures.
//!
//! Each token is hashed from its UTF-8 bytes with a fixed-seed FNV-1a + SplitMix64
//! finalizer ([`hash_token_str`]); each `width`-gram window is then hashed with a
//! SplitMix64 chain (no per-window heap allocation, no cryptographic hashing).
//! Shingle values therefore depend only on a unit's own token strings: never on
//! ingestion order, other units, or process state. Shingle sets are stored as
//! sorted, deduplicated `Vec<u64>` so overlap is a linear merge
//! ([`sorted_intersection_count`]).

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

const FNV_OFFSET_BASIS: u64 = 0xCBF2_9CE4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01B3;

/// Deterministic fixed-seed 64-bit hash of a token's UTF-8 bytes (FNV-1a, then a
/// SplitMix64 finalizer for avalanche). Identical across platforms, runs, and processes.
#[inline]
pub fn hash_token_str(token: &str) -> u64 {
    let h = token
        .as_bytes()
        .iter()
        .fold(FNV_OFFSET_BASIS, |h, &b| (h ^ u64::from(b)).wrapping_mul(FNV_PRIME));
    mix64(h ^ token.len() as u64)
}

/// Hash every `width`-gram window of `tokens` into a sorted, deduplicated set.
///
/// Each window hash is an order-sensitive SplitMix64 chain over [`hash_token_str`]
/// values, so the result is a pure function of the token strings and `width`.
pub fn compute_shingles_tokens(tokens: &[String], width: usize) -> Vec<u64> {
    if width == 0 || tokens.len() < width {
        return Vec::new();
    }
    let token_hashes: Vec<u64> = tokens.iter().map(|t| hash_token_str(t)).collect();
    let mut out: Vec<u64> = token_hashes
        .windows(width)
        .map(|win| {
            let h = win
                .iter()
                .fold(GOLDEN_GAMMA, |h, &t| mix64(h.wrapping_add(GOLDEN_GAMMA) ^ t));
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
    for (band, (key, rows)) in keys
        .iter_mut()
        .zip(sig.0.as_chunks::<LSH_ROWS>().0)
        .enumerate()
    {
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
    fn token_hash_is_content_addressed() {
        assert_eq!(hash_token_str("$p0"), hash_token_str("$p0"));
        assert_ne!(hash_token_str("$p0"), hash_token_str("$p1"));
        assert_ne!(hash_token_str(""), hash_token_str("\0"));
    }

    #[test]
    fn shingles_are_sorted_deduped_order_sensitive_and_context_free() {
        let a = compute_shingles_tokens(&toks("a b c a b c a b c"), 3);
        // Windows: abc, bca, cab repeated -> 3 distinct.
        assert_eq!(a.len(), 3);
        assert!(a.windows(2).all(|w| w[0] < w[1]));
        let fwd = compute_shingles_tokens(&toks("a b c"), 3);
        let rev = compute_shingles_tokens(&toks("c b a"), 3);
        assert_ne!(fwd, rev);
        // A unit's shingles never depend on which other units were hashed first.
        let _ = compute_shingles_tokens(&toks("z y x w v u"), 3);
        assert_eq!(fwd, compute_shingles_tokens(&toks("a b c"), 3));
        assert!(compute_shingles_tokens(&toks("a b"), 3).is_empty());
        assert!(compute_shingles_tokens(&toks("a b"), 0).is_empty());
    }

    #[test]
    fn minhash_estimates_jaccard_and_bands_collide_for_identical_sets() {
        let base: Vec<String> = (0..400).map(|i| format!("t{}", i * 7919 % 1013)).collect();
        let mut near = base.clone();
        near[200] = "t5000".to_owned();
        let sa = compute_shingles_tokens(&base, 5);
        let sb = compute_shingles_tokens(&near, 5);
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
