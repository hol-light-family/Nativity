# mlx-native

HOL Light proofs about the machine code of
[mlkem-native](https://github.com/pq-code-package/mlkem-native) and
[mldsa-native](https://github.com/pq-code-package/mldsa-native), the
ML-KEM (FIPS 203) and ML-DSA (FIPS 204) libraries of the Post-Quantum
Cryptography Alliance.

For each build below, the proofs show three things about the API
functions: ML-KEM key generation, encapsulation, decapsulation,
`check_pk` and `check_sk`, and ML-DSA key generation, signing and
verification.

 - They compute what FIPS 203 or FIPS 204 specifies.
 - Their memory accesses stay within the buffers they are given.
 - Their branches, memory addresses and the operands of their
   divisions depend only on public values. For ML-KEM, these are
   public data such as rho and the encapsulation key. For ML-DSA,
   they also include what mldsa-native declassifies (see "The public
   arguments of the events" in `mldsa/arm/README.md`).

The code is that of pre-built binaries of mlkem-native and
mldsa-native, for AArch64, x86-64 and RV32IM. It also includes an implementation of the ML-KEM API in
assembly, for AArch64 and for x86-64 with AVX2 and AVX-512.

The proofs build on [s2n-bignum](https://github.com/awslabs/s2n-bignum)
(`../s2n-bignum`) for the instruction models, the program logic and
the proof tools.

## Status

Open points:

 - The ML-KEM API in assembly has key generation and encapsulation
   only in the `_derand` form, which takes the randomness as an
   argument.
 - Of the ML-KEM API functions, only `check_pk` and `check_sk` of the
   compiled builds have `FULL` theorems.
 - With `HOL_PAR=1`, the link of `mlkem/arm/asm` can fail in the job
   `decompress_d11`, for a reason not yet known.
 - Two checks run by hand, not in `make` or CI:
    - that the transcriptions match the binaries;
    - the proofs that the second models of FIPS 203 and FIPS 204
      equal the specifications.

## The builds

| Directory | Code | Compiler |
|---|---|---|
| `mlkem/arm/gcc12_O2` | mlkem-native v2.1.0, multilevel build | gcc 12.3.0 `-O2` |
| `mlkem/arm/gcc12_O3` | the same | gcc 12.3.0 `-O3` |
| `mlkem/arm/gcc12_Os` | the same | gcc 12.3.0 `-Os` |
| `mlkem/arm/gcc12_O2_mono` | mlkem-native v2.1.0, one translation unit | gcc 12.3.0 `-O2` |
| `mlkem/arm/clang17_O2` | mlkem-native v2.1.0, multilevel build | clang 17.0.6 `-O2` |
| `mlkem/arm/clang17_O3` | the same | clang 17.0.6 `-O3` |
| `mlkem/arm/asm` | the ML-KEM API in assembly | hand-written |
| `mlkem/x86/gcc12_O2` | mlkem-native v2.1.0, multilevel build | gcc 12.3.0 `-O2` |
| `mlkem/x86/asm` | the ML-KEM API in AVX2 assembly | hand-written |
| `mlkem/x86/asm_avx512` | the ML-KEM API in AVX-512 assembly | hand-written |
| `mldsa/arm/gcc12_O2` | mldsa-native v2.1.0, multilevel build | gcc 12.3.0 `-O2` |
| `mldsa/arm/gcc12_O2_reduced_ram` | the same, reduced RAM | gcc 12.3.0 `-O2` |
| `mldsa/arm/gcc12_Os` | mldsa-native v2.1.0, multilevel build | gcc 12.3.0 `-Os` |
| `mldsa/arm/clang23_O3_mono_reduced_ram` | mldsa-native v2.1.0, one translation unit, reduced RAM | clang 23.1.3 `-O3` |
| `mldsa/x86/gcc12_O2` | mldsa-native v2.1.0, multilevel build | gcc 12.3.0 `-O2` |
| `mldsa/x86/gcc12_O2_reduced_ram` | the same, reduced RAM | gcc 12.3.0 `-O2` |
| `mldsa/x86/clang23_O3_mono_reduced_ram` | mldsa-native v2.1.0, one translation unit, reduced RAM | clang 23.1.3 `-O3` |
| `mlkem/riscv/clang21_O2` | mlkem-native v2.1.0, multilevel build | clang 21.1.8 `-O2` |
| `mldsa/riscv/clang21_O2` | mldsa-native v2.1.0, multilevel build | clang 21.1.8 `-O2` |

The READMEs in `mlkem/<arch>/` and `mldsa/<arch>/` cover each binary:
where it comes from, how its code is transcribed and checked, and the
hypotheses of its theorems. Those in `mlkem/<arch>/asm*/` describe the
ML-KEM API in assembly.

Terms:

 - *Multilevel build*: one library for the three parameter sets. The
   code that the sets share is compiled once, and the rest once per
   set, with the set in the names (`mlkem768_enc`).
 - *One translation unit* (`mono`): the multilevel build compiled from
   one C file that includes the whole library.
 - *Reduced RAM*: built with `MLD_CONFIG_REDUCE_RAM`.
 - *Image*: the code and data of a whole library as one HOL Light
   constant, read from an ELF file. The theorems assume that the image
   is loaded at an address `pc`.
 - *Contract*: a theorem about a function that the proofs of its
   callers assume (`assume_spec` in `lib/relative.ml`). The link file
   discharges it. memset, memcpy and randombytes have contracts too:
   their code is not in the image, so their contracts remain hypotheses
   of the final theorems.
 - *Link file*: `<build>/link.ml`. It runs all the proof files of a
   build in one session, discharges the contracts and prints the
   theorems of the API functions.

## Where the theorems are

A theorem name gives the library, the function, the parameter set, the
build and the kind of theorem, e.g.
`MLKEM_NATIVE_ENC_DERAND_K3_GCC12_O2_IMAGE_SUBROUTINE_FIPS203`.
`K2`, `K3` and `K4` are ML-KEM-512, -768 and -1024. `44`, `65` and `87`
are the ML-DSA parameter sets. The name does not say the instruction
set: `GCC12_O2` names both `mlkem/arm/gcc12_O2` and `mlkem/x86/gcc12_O2`.

| Kind | What it states |
|---|---|
| `CORRECT` | the outputs, as functions of the inputs |
| `SAFE` | constant time and memory safety |
| `FULL` | both |
| `FIPS203`, `SAFE_FIPS203` | ML-KEM: `CORRECT` and `SAFE` without the hypothesis that SampleNTT terminates; for `check_pk` and `check_sk`, `CORRECT` with the input checks of FIPS 203 (`fips203.ml`) |
| `FIPS204`, `SAFE_FIPS204` | ML-DSA: `CORRECT` on byte strings with the functions of FIPS 204, and `SAFE`, both without the hypotheses that the samplers terminate (`fips204*.ml`) |

A theorem `T` is stated as `T_STMT` in
`<build>/proofs/<function>_spec.ml`. The end of `link.ml` closes the
theorems of the API functions and prints them:

 - for the compiled ML-KEM builds:
    - `FIPS203` and `SAFE_FIPS203` of `keypair_derand`, `keypair`,
      `enc_derand`, `enc` and `dec`;
    - `FULL` and `FIPS203` of `check_pk` and `check_sk`.
 - for the ML-KEM API in assembly:
    - `FIPS203` and `SAFE_FIPS203` of `keypair_derand`, `enc_derand`
      and `dec`;
    - `CORRECT`, `SAFE` and `FIPS203` of `check_pk` and `check_sk`.
 - for mldsa-native:
    - `FULL` of its 14 API functions for each parameter set;
    - `FIPS204` and `SAFE_FIPS204` of all of them except
      `prepare_domain_separation_prefix`.

The FIPS functions come from `spec/fips203/fips203.ml` and
`spec/fips204/fips204.ml`:

 - ML-KEM: `mlkem_keygen_internal`, `mlkem_encaps_internal` and
   `mlkem_decaps_internal`, with the input checks `mlkem_ek_check` and
   `mlkem_decaps_check`.
 - ML-DSA: `mldsa_keygen`, `mldsa_sign`, `mldsa_verify` and their
   variants.

`keypair` and `enc` either return -3 or behave as their `_derand` form
for some random bytes.

## Organization

Paths are relative to `mlx-native`. Comments name files as `needs`
does:

 - a file in `mlx-native` by its path from `mlx-native`;
 - a file of s2n-bignum by its path in s2n-bignum;
 - a file at the same path in both as `../s2n-bignum/<path>`, when it
   means the s2n-bignum one.

A README may also name files relative to its own directory.

```
Makefile             builds and runs the proofs (run make here)
spec/                FIPS 202, 203 and 204 in HOL Light (spec/README.md)
lib/                 proof tools shared by all builds (lib/README.md)
mlkem/lib/           lemmas about mlkem-native for both instruction sets
mlkem/<arch>/        arm (AArch64), x86 (x86-64) or riscv (RV32IM):
  README.md          the builds and their proofs
  lib/               lemmas and tactics for this instruction set
  scripts/           transcription, layout and checking scripts
  <build>/           one directory per binary:
    *.S              its code, transcribed from the binary (riscv:
                     read from the binary by tools/rv32im_image.py)
    layout.ml        names for the addresses in the binary
    lib*.ml          the image of the whole binary
    proofs/          a spec file and a proof file for each function
    link.ml          all the proofs of the build in one session
    link_costs.tsv   the time of each proof file, to run the costliest
                     first
    fips203.ml       the theorems of the API functions with FIPS 203
    proofs.mk        the make rules of the build (generated)
  asm/               the ML-KEM API in assembly, laid out as a build,
                     with its kernels/ and lib/, and image.mk to link it
  asm_avx512/        (x86 only) the same with AVX-512
mlkem/tests/         tests and benchmarks of the ML-KEM API in assembly
mldsa/               the same for mldsa-native, with mldsa/model/ for
                     the specifications of its C functions, and
                     fips204*.ml in place of fips203.ml
tools/               generators of link.ml, proofs.mk and
                     link_costs.tsv, checks, and the scripts that build
                     and run the proofs
```

## Running the proofs

The proofs need:

 - HOL Light built with `HOLLIGHT_USE_MODULE=1` (see "COMPILING HOL
   LIGHT" in its README). Use either:
    - stock HOL Light at `b5d59ef`;
    - `7ab61da` of [PR 214](https://github.com/jrh13/hol-light/pull/214)
      for `HOL_PAR=1`.

   Older versions can lack names that the specifications use. `make
   switch-5` in HOL Light makes a local opam switch with OCaml 5, which
   `tools/build-proof.sh` uses. The switch also needs `ocamlfind`.
 - The GNU assembler and linker for the instruction set of the build:
    - on a Linux host of that architecture, the system's `as` and `ld`;
    - otherwise, the first of `aarch64-linux-gnu-`,
      `aarch64-unknown-linux-gnu-` and `aarch64-elf-` on the PATH, and
      the same for `x86_64`;
    - for RV32IM, the first of `riscv32-unknown-linux-gnu-`,
      `riscv64-linux-gnu-` and `riscv64-unknown-elf-`;
    - or a prefix set with `ARM_PREFIX`, `X86_PREFIX` or
      `RISCV_PREFIX`.

The cross nix shells of mlkem-native put a `gcc` first on the PATH
that cannot link the proof binaries (`cannot find -lgmp`). Run make
outside the shell. Pass the tools' full prefix, e.g.
`X86_PREFIX=<dir>/x86_64-unknown-linux-gnu-`, or append their
directory to the PATH.

In `mlx-native`:

    make HOLDIR=<hol-light> mlkem/arm/gcc12_O2/link.correct

This runs every proof of the build in one session. It fails unless
every contract is proved and the theorems of the API functions have no
hypotheses left.

Other targets:

 - `make HOLDIR=<hol-light> <dir>/X.correct` runs the file `X.ml` alone.
 - `make links` runs every link file.
 - `make proofs` runs every link file and also every proof file on its
   own.

A failed run leaves its log in `X.correct.log` and no `X.correct`.
make does not run the tests in `spec/*/tests` and `mlkem/tests`.

The proofs run with HOL Light's `load_path` set to `.` (`mlx-native`),
`$` and `../s2n-bignum`, in that order.

With HOL Light `7ab61da`, the link files can run their jobs on several
OCaml 5 domains at once (see "Running proofs in parallel" in
`../s2n-bignum/README.md`):

    make clean
    make HOLDIR=<hol-light> HOL_PAR=1 mlkem/arm/gcc12_O2/link.native
    S2N_PAR_DOMAINS=12 make HOLDIR=<hol-light> HOL_PAR=1 \
      mlkem/arm/gcc12_O2/link.correct

On a 64-core machine with 12 domains, the link of one build takes
between about 20 minutes and 3 hours.

Two checks need no HOL Light:

 - `python3 tools/check-native-generated.py` checks that every
   `link.ml` and `proofs.mk` is up to date.
 - `make check-paths` checks that the paths that comments and READMEs
   name exist.
