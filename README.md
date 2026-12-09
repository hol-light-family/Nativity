<img src="img/nativity.svg" width="240" alt="Nativity logo, a donkey with a lambda-shaped lead">

Nativity provides machine-checked, binary-level correctness proofs for
selected AArch64, x86-64 and RV32IM builds of [mlkem-native] v2.1.0 and
[mldsa-native] v2.1.0. The proofs establish that the compiled machine
code for the API functions implements ML-KEM as specified by FIPS 203
and ML-DSA as specified by FIPS 204, under the hypotheses of each
theorem. The proofs for hand-written ML-KEM assembly cover key
generation and encapsulation only in their deterministic form, with
the randomness as an argument, as well as decapsulation and the key
checks `check_pk` and `check_sk`.

The proofs run in [HOL Light] and build on [s2n-bignum] for the AArch64,
x86-64 and RV32IM instruction models, program logic, and proof tools.

## Repository layout

- `s2n-bignum/` contains the verification infrastructure as a pinned
  Git submodule.
- [`mlx-native/`](mlx-native/README.md) contains the specifications and
  proofs, lists the covered builds, and explains how to run them. It
  also includes proofs for hand-written ML-KEM assembly.

[mlkem-native]: https://github.com/pq-code-package/mlkem-native
[mldsa-native]: https://github.com/pq-code-package/mldsa-native
[HOL Light]: https://github.com/jrh13/hol-light
[s2n-bignum]: https://github.com/awslabs/s2n-bignum
