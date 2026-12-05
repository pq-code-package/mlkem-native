# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

# To pin a specific upstream revision instead of nixpkgs' hol_light, comment
# out `pkgs.hol_light` below and uncomment the override, adjusting
# `version`/`rev`/`hash`.

{ pkgs }:

# pkgs.hol_light

pkgs.hol_light.overrideAttrs (old: rec {
  version = "unstable-2026-12-02";
  src = pkgs.fetchFromGitHub {
    owner = "jrh13";
    repo = "hol-light";
    rev = "7356947b91db562a0f1623645e6d488d97869e16";
    hash = "sha256-vZ8ViM3PY4KUrpYYHCMie1L5+E6fPnpl08C1jL5eAXE=";
  };
  patches = [ ];
  postPatch = (old.postPatch or "") + ''
    substituteInPlace Makefile \
      --replace-fail "ocamlfind ocamlmktop -package zarith -o ocaml-hol" \
      "ocamlfind ocamlmktop -package zarith,findlib -o ocaml-hol"
  '';
  postInstall = (old.postInstall or "") + ''
    holVersion=$(sed -n 's/^version: *"\(.*\)"/\1/p' opam)
    substituteInPlace "$out/lib/hol_light/hol.sh" \
      --replace-fail "__VERSION__" "$holVersion" \
      --replace-fail "__COMMIT__" "commit ${src.rev}"
  '';
})
