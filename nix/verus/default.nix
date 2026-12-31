# Copyright (c) The mlkem-native project authors
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

# Verus, from the upstream binary release, with the exact Rust toolchain that
# it links against (see `toolchain` in the release's version.json).
#
# To update, take `version` from https://github.com/verus-lang/verus/releases
# and `rustVersion` from version.json in the archive. Set each hash to
# `lib.fakeSha256`; `nix develop .#verus` then prints the right one. Run
# proofs/verus/verify for every backend: proofs can fail with another version.

{ lib, stdenv, stdenvNoCC, fetchurl, autoPatchelfHook, makeWrapper, unzip, zlib }:
let
  version = "0.2026.12.27.fb52791";
  rustVersion = "1.100.1";
  target = "x86_64-unknown-linux-gnu";

  rustComponent = name: sha256: fetchurl {
    url = "https://static.rust-lang.org/dist/${name}-${rustVersion}-${target}.tar.xz";
    inherit sha256;
  };

  rust = stdenvNoCC.mkDerivation {
    pname = "verus-rust";
    version = rustVersion;
    srcs = [
      (rustComponent "rustc" "e8e8f0a79da23a7526aea34f2da59e96ea8f51e4ef5e5a3831f71f41e63a495e")
      (rustComponent "rust-std" "27c6ff8ce7d6a968dc98c74e0c214a92a1e7b61d7c2b027189040bc649a4bdc1")
      (rustComponent "cargo" "f0a81f7ea2e3238e85fadb3b9f5bc03111ed368697a04dd350567f6ed836d638")
    ];
    sourceRoot = ".";
    nativeBuildInputs = [ autoPatchelfHook ];
    buildInputs = [ stdenv.cc.cc.lib zlib ];
    dontStrip = true;
    installPhase = ''
      for component in */install.sh; do
        bash "$component" --prefix=$out --disable-ldconfig
      done
    '';
  };
in
stdenvNoCC.mkDerivation {
  pname = "verus";
  inherit version;
  src = fetchurl {
    url = "https://github.com/verus-lang/verus/releases/download/release%2F${version}/verus-${version}-x86-linux.zip";
    sha256 = "5ba9497f2f90cf652b3aced4b5cb259cac6345b69f47c4c704c6a8702e78ac75";
  };
  nativeBuildInputs = [ autoPatchelfHook makeWrapper unzip ];
  buildInputs = [ stdenv.cc.cc.lib rust ];
  dontStrip = true;
  preFixup = ''
    addAutoPatchelfSearchPath ${rust}/lib
  '';
  installPhase = ''
    mkdir -p $out/lib/verus $out/bin
    cp -r . $out/lib/verus
    chmod +x $out/lib/verus/{verus,rust_verify,cargo-verus,z3}
    for tool in verus cargo-verus; do
      makeWrapper $out/lib/verus/$tool $out/bin/$tool \
        --set VERUS_USE_RUSTUP 0 \
        --prefix PATH : ${rust}/bin \
        --prefix LD_LIBRARY_PATH : ${rust}/lib
    done
  '';
  passthru = { inherit rust; };
  meta = {
    description = "Verifier for Rust code";
    homepage = "https://github.com/verus-lang/verus";
    license = lib.licenses.mit;
    platforms = [ "x86_64-linux" ];
  };
}
