# Copyright (c) The mlkem-native project authors
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

# The shell with Verus, for the proofs of rust/ in proofs/verus. Other systems
# than x86_64-linux have no such shell.

{
  perSystem = { lib, pkgs, system, util, ... }: lib.mkIf (system == "x86_64-linux") {
    devShells.verus =
      let verus = pkgs.callPackage ./. { };
      in util.mkShell { packages = [ verus verus.rust util.pythonEnv ]; };
  };
}
