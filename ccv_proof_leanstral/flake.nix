{
  description = "Lean 4 project environment";

  inputs = {
    lean4-nix.url = "github:lenianiva/lean4-nix";
    nixpkgs.follows = "lean4-nix/nixpkgs";
  };

  outputs =
    {
      nixpkgs,
      lean4-nix,
      ...
    }:
    let
      system = "x86_64-linux";
      pkgs = import nixpkgs {
        inherit system;
        overlays = [ (lean4-nix.readToolchainFile ./lean-toolchain) ];
      };
      lake2nix = pkgs.callPackage lean4-nix.lake { };
    in
    {
      packages.${system}.default = lake2nix.mkPackage {
        name = "example";
        src = pkgs.lib.cleanSource ./.;
      };

      devShells.${system}.default = pkgs.mkShell {
        packages = [
          pkgs.lean.lean-all
          pkgs.git
        ];
      };
    };
}
