<!-- SPDX-License-Identifier: CC-BY-4.0 -->

# Nettle import

Nettle's importer reads `manifest` from a pinned mlkem-native commit.
Each row gives a source path in this repository and its destination in
Nettle. The import preserves the C sources' relative include paths and
uses the generated `.asm` files with Nettle's m4 assembly rules.

From a Nettle checkout with the integration, run
`tools/import-mlkem-native.sh <tag-or-commit>`. A second argument can
point to a local mlkem-native checkout for testing a new revision.

The exports contain the AArch64 and x86_64 arithmetic backends. They
also include scalar Keccak and the Armv8-A hybrid x4 Keccak on AArch64,
and AVX2 x4 Keccak on x86_64. C and assembly use the private shared
namespace `_nettle_mlkem_native`.

Regenerate the manifest and assembly with `scripts/autogen --force-cross`
in the `cross-autogen` Nix shell. Commit the outputs alongside changes
to their sources so that the C and assembly can be imported from the
same revision. In the Nettle build, use `scripts/check-binary` on the
imported assembly objects to compare them with the HOL Light bindings.

The Nettle integration workflow fetches `mlkem-native-integration` from
`hanno-becker/nettle`. It runs the updater against the mlkem-native
revision under test.
