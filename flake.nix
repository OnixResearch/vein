{
  description = "vein — cross-repo Rust structural similarity and earned-abstraction seam finder";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
  };

  outputs = { self, nixpkgs }:
    let
      systems = [
        "x86_64-linux"
        "aarch64-linux"
        "aarch64-darwin"
        "x86_64-darwin"
      ];
      forAllSystems = f: nixpkgs.lib.genAttrs systems (system: f nixpkgs.legacyPackages.${system});
    in
    {
      packages = forAllSystems (pkgs:
        let
          vein = pkgs.rustPlatform.buildRustPackage {
            pname = "vein";
            version = "0.1.0";
            src = self;
            cargoLock.lockFile = ./Cargo.lock;
            nativeCheckInputs = [ pkgs.git pkgs.nickel pkgs.lean4 ];
            meta = {
              description = "Cross-repo structural similarity and earned-abstraction seam finder (importable by octet)";
              license = with pkgs.lib.licenses; [ mit asl20 ];
              mainProgram = "vein";
            };
          };
        in
        {
          inherit vein;
          default = vein;
        });

      apps = forAllSystems (pkgs: {
        default = {
          type = "app";
          program = "${self.packages.${pkgs.stdenv.hostPlatform.system}.default}/bin/vein";
        };
      });

      checks = forAllSystems (pkgs: {
        vein = self.packages.${pkgs.stdenv.hostPlatform.system}.default;
      });

      devShells = forAllSystems (pkgs: {
        default = pkgs.mkShell {
          packages = with pkgs; [
            cargo
            rustc
            rustfmt
            clippy
            rust-analyzer
            nickel
            lean4
          ];
        };
      });
    };
}
