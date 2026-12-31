// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT

//! Mirrors the assembly macros of `mlkem/src/common.h`: defines and declares
//! the functions of `mlkem/src/native/*/src/*.S` and
//! `mlkem/src/fips202/native/*/src/*.S`, and wraps them for the native API.

use crate::poly::{Poly, PolyMulcache};

/// Data with the alignment that the assembly needs; `MLK_ALIGN` in C.
#[repr(C, align(32))]
pub(crate) struct Aligned<T>(pub(crate) T);

/// The symbol of an assembly function; `MLK_NAMESPACE` in C.
///
/// It carries the semver-compatible part of the crate version, so that two
/// incompatible releases can be linked into one program.
macro_rules! asm_namespace {
    ($name:ident) => {
        concat!(
            "mlkem_native_rs_asm_",
            env!("CARGO_PKG_VERSION_MAJOR"),
            "_",
            env!("CARGO_PKG_VERSION_MINOR"),
            "_",
            stringify!($name)
        )
    };
}
pub(crate) use asm_namespace;

/// The directives before an assembly function, up to its label;
/// `MLK_ASM_FN_SYMBOL` in C. Every function has its own section, so that the
/// linker can drop the unused ones.
#[cfg(not(any(target_vendor = "apple", windows)))]
macro_rules! asm_fn_begin {
    ($symbol:expr) => {
        concat!(
            // check-binary takes a section for a function if its name ends
            // like one.
            ".pushsection .text.",
            $symbol,
            ".S,\"ax\",%progbits\n",
            ".balign 4\n",
            ".globl ",
            $symbol,
            "\n",
            ".hidden ",
            $symbol,
            "\n",
            ".type ",
            $symbol,
            ", %function\n",
            $symbol,
            ":\n",
        )
    };
}
#[cfg(target_vendor = "apple")]
macro_rules! asm_fn_begin {
    ($symbol:expr) => {
        concat!(
            ".pushsection __TEXT,__text,regular,pure_instructions\n",
            ".balign 4\n",
            ".globl _",
            $symbol,
            "\n",
            ".private_extern _",
            $symbol,
            "\n",
            "_",
            $symbol,
            ":\n",
        )
    };
}
#[cfg(windows)]
macro_rules! asm_fn_begin {
    ($symbol:expr) => {
        concat!(
            ".pushsection .text.",
            $symbol,
            ",\"xr\"\n",
            ".balign 4\n",
            ".globl ",
            $symbol,
            "\n",
            ".def ",
            $symbol,
            "\n.scl 2\n.type 32\n.endef\n",
            $symbol,
            ":\n",
        )
    };
}
pub(crate) use asm_fn_begin;

/// The directives after an assembly function; `MLK_ASM_FN_SIZE` in C.
#[cfg(not(any(target_vendor = "apple", windows)))]
macro_rules! asm_fn_end {
    ($symbol:expr) => {
        concat!(".size ", $symbol, ", . - ", $symbol, "\n.popsection")
    };
}
#[cfg(any(target_vendor = "apple", windows))]
macro_rules! asm_fn_end {
    ($symbol:expr) => {
        ".popsection"
    };
}
pub(crate) use asm_fn_end;

/// The instructions of an assembly function, as extracted by build.rs.
macro_rules! asm_code {
    ($name:ident) => {
        include_str!(concat!(env!("OUT_DIR"), "/", stringify!($name), ".s"))
    };
}
pub(crate) use asm_code;

/// Defines an assembly function with the instructions that build.rs extracted
/// from its .S file, and declares it.
macro_rules! asm_fn {
    (
        $(#[doc = $doc:literal])*
        $(#[cfg($cfg:meta)])?
        $(#[arch_extension($ext:literal)])?
        extern $abi:literal
        fn $name:ident($($arg:ident: $ty:ty),* $(,)?) $(-> $ret:ty)?;
    ) => {
        $(#[cfg($cfg)])?
        #[cfg(target_arch = "x86_64")]
        core::arch::global_asm!(
            asm_fn_begin!(asm_namespace!($name)),
            asm_code!($name),
            asm_fn_end!(asm_namespace!($name)),
            options(att_syntax, raw)
        );
        $(#[cfg($cfg)])?
        #[cfg(not(target_arch = "x86_64"))]
        core::arch::global_asm!(
            // Rust 1.85 does not apply the target features to `global_asm!`.
            $(concat!(".arch_extension ", $ext),)?
            asm_fn_begin!(asm_namespace!($name)),
            asm_code!($name),
            asm_fn_end!(asm_namespace!($name)),
            options(raw)
        );
        $(#[cfg($cfg)])?
        extern $abi {
            $(#[doc = $doc])*
            #[link_name = asm_namespace!($name)]
            pub(crate) fn $name($($arg: $ty),*) $(-> $ret)?;
        }
    };
}
pub(crate) use asm_fn;

/// Arguments of the native functions that some assembly requires to be
/// aligned. As the functions take plain arrays, their types don't imply it.
pub(crate) trait AsmArg {
    /// Panics if the argument is not aligned. The compiler drops the check for
    /// arrays that it knows to be aligned, such as those in `Poly`.
    fn check_aligned(&self);
}

impl<const N: usize> AsmArg for [i16; N] {
    #[inline(always)]
    fn check_aligned(&self) {
        assert!(self.as_ptr().cast::<Aligned<u8>>().is_aligned());
    }
}

/// Types that carry the alignment, or for which the assembly needs none.
macro_rules! no_align_check {
    ($([$($params:tt)*] $ty:ty),* $(,)?) => {
        $(impl<$($params)*> AsmArg for $ty {
            #[inline(always)]
            fn check_aligned(&self) {}
        })*
    };
}
no_align_check!(
    [const N: usize] [u8; N],
    [const N: usize] [u64; N],
    [const N: usize, const K: usize] [[u64; N]; K],
    [const K: usize] [Poly; K],
    [const K: usize] [PolyMulcache; K],
);

/// Defines functions of the native API which run assembly if the CPU has the
/// given capabilities, and fall back otherwise.
///
/// SAFETY: the assembly functions read and write only the arrays they are
/// given. The generated declarations have the size and the mutability of each,
/// so the compiler checks both, and `AsmArg` checks the alignment. References
/// don't alias. `sys_check_capability` checks for the instructions used, as far
/// as the target features don't promise them; see there.
macro_rules! native_fn {
    ($(
        $(#[$attr:meta])*
        $([$($cap:ident),+])?
        fn $name:ident($($arg:ident: $ty:ty),*) = $($asm_name:ident($($asm_arg:expr),*));+;
    )*) => {
        $(
            $(#[$attr])*
            #[inline]
            pub(crate) fn $name($($arg: $ty),*) -> NativeResult {
                if true $($(&& sys_check_capability(SysCap::$cap))+)? {
                    $(AsmArg::check_aligned($arg);)*
                    // SAFETY: see above.
                    unsafe {
                        $($asm_name($($asm_arg),*);)+
                    }
                    NativeResult::Success
                } else {
                    NativeResult::Fallback
                }
            }
        )*
    };
}
pub(crate) use native_fn;

/// The coefficients of a vector of polynomials.
#[inline(always)]
pub(crate) fn polyvec<const K: usize, const N: usize>(v: &[Poly; K]) -> *const [i16; N] {
    const { assert!(size_of::<[Poly; K]>() == size_of::<[i16; N]>()) };
    v.as_ptr().cast()
}

/// The coefficients of a vector of mulcaches.
#[inline(always)]
pub(crate) fn polyvec_mulcache<const K: usize, const N: usize>(
    v: &[PolyMulcache; K],
) -> *const [i16; N] {
    const { assert!(size_of::<[PolyMulcache; K]>() == size_of::<[i16; N]>()) };
    v.as_ptr().cast()
}
