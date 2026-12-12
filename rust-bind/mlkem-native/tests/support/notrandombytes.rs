// Copyright (c) The mlkem-native project authors
// SPDX-License-Identifier: LicenseRef-PD-hp OR CC0-1.0 OR 0BSD OR MIT-0 OR MIT

//! A port of `test/notrandombytes/notrandombytes.c` of the mlkem-native
//! repository: the deterministic `randombytes()` of the C tests, based on
//! SURF by Daniel J. Bernstein (<https://cr.yp.to/papers.html#surf>).
//!
//! For testing only: the output is not random.

const SEED: [u32; 32] = [
    3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8, 9, 7, 9, 3, 2, 3, 8, 4, 6, 2, 6, 4, 3, 3, 8, 3, 2, 7, 9, 5,
];

/// The stream of `randombytes()` from `randombytes_reset()` on.
pub struct NotRandomBytes {
    input: [u32; 12],
    out: [u32; 8],
    outleft: usize,
}

impl NotRandomBytes {
    /// The state after `randombytes_reset()`.
    pub fn new() -> Self {
        Self {
            input: [0; 12],
            out: [0; 8],
            outleft: 0,
        }
    }

    fn surf(&mut self) {
        let mut t = [0u32; 12];
        for i in 0..12 {
            t[i] = self.input[i] ^ SEED[12 + i];
        }
        self.out.copy_from_slice(&SEED[24..]);
        let mut x = t[11];
        let mut sum = 0u32;
        for _ in 0..2 {
            for _ in 0..16 {
                sum = sum.wrapping_add(0x9e37_79b9);
                // MUSH(i, b) for i = 0, ..., 11.
                for (i, b) in [5, 7, 9, 13, 5, 7, 9, 13, 5, 7, 9, 13]
                    .into_iter()
                    .enumerate()
                {
                    t[i] = t[i].wrapping_add((x ^ SEED[i]).wrapping_add(sum) ^ x.rotate_left(b));
                    x = t[i];
                }
            }
            for i in 0..8 {
                self.out[i] ^= t[i + 4];
            }
        }
    }

    /// `randombytes(buf, buf.len())`.
    pub fn fill(&mut self, buf: &mut [u8]) {
        for byte in buf {
            if self.outleft == 0 {
                // A 128-bit counter in input[0..4].
                for word in &mut self.input[..4] {
                    *word = word.wrapping_add(1);
                    if *word != 0 {
                        break;
                    }
                }
                self.surf();
                self.outleft = 8;
            }
            self.outleft -= 1;
            *byte = self.out[self.outleft] as u8;
        }
    }
}
