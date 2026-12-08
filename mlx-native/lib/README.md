# Shared proof infrastructure

This directory contains the HOL Light infrastructure shared by the
proofs of all builds of mlkem-native and mldsa-native. It proves nothing
about FIPS 202, 203 or 204 by itself; the specifications are in
[spec/](../spec).

The files at the top level are independent of the architecture;
[arm/](arm) and [x86/](x86) build on them for AArch64 and x86_64.

- [relative.ml](relative.ml): Proofs relative to the contracts of the
  callees. Each function has its theorems stated in `<function>_spec.ml`
  and proved in `<function>_proof.ml`; the link file of a build
  discharges the contracts.
- [layout.ml](layout.ml): Symbolic names for the addresses in a binary.
- [mlkem_native_image.ml](mlkem_native_image.ml): Proofs about the
  image of a whole library.
- [mlkem_native_libc.ml](mlkem_native_libc.ml),
  [mlkem_native_libc_full.ml](mlkem_native_libc_full.ml): Contracts for
  `memset`, `memcpy` and `randombytes` (AArch64 in [arm/](arm), x86_64 in
  `mlkem/x86/lib/` and `mldsa/x86/lib/`). Their code is not part of the
  image, so the contracts remain hypotheses of the final theorems.
- `arm/keccak_*.ml`, `x86/keccak_fips202.ml`: Keccak-f1600 in memory is
  `keccak_f1600` of FIPS 202; used by the proofs of the SHA-3 code.
- [arm/mlkem_bytes.ml](arm/mlkem_bytes.ml): Byte arrays as numbers, for
  the ML-KEM encodings.

Lemmas about one library are in `mlkem/lib/` and `mldsa/lib/`, and in
`mlkem/<arch>/lib/` and `mldsa/<arch>/lib/`.
