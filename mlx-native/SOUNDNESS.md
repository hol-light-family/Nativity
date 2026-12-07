# What the theorems depend on

Each theorem here is a statement, proved in HOL Light, about the machine
code of a build. It is only as good as the parts that the proofs do not
establish. This file lists them for all builds; the sections "Trusted
base" and "Hypotheses" of `mlkem/arm/README.md`, `mlkem/x86/README.md`,
`mldsa/arm/README.md` and `mldsa/x86/README.md` give the details for each
family and instruction set, and
[s2n-bignum's SOUNDNESS.md](../s2n-bignum/SOUNDNESS.md) discusses the
gaps of s2n-bignum's proofs in general, which apply here too.

Paths are relative to `mlx-native`; those that start with
`../s2n-bignum/` are in the copy of s2n-bignum next to `mlx-native`.

## The prover

HOL Light's kernel, and the OCaml that runs it. Every proof run ends with
HOL Light's `check_axioms ()` (in `tools/build-proof.sh`), which fails
if the session has an axiom besides HOL Light's own three.
`lib/relative.ml` forms the theorems of a link file with kernel rules:
`assume_spec` states a contract with `ASSUME`, and `relative_close`
discharges each assumption with `PROVE_HYP` and fails if one is left.
With `HOL_PAR=1`, the kernel must also be sound when it is called from
several OCaml domains at once (see "Running proofs in parallel" in
`../s2n-bignum/README.md`).

The proof scripts are OCaml programs. Nothing here checks that they use
OCaml only to drive the kernel; a script could, for example, bypass the
type checker to make a theorem. The proofs therefore have to be trusted
not to do so, or checked by other means than running them.

## The models of the instruction sets

The semantics of the instructions and the decoders of machine code in
s2n-bignum (`../s2n-bignum/arm/proofs/arm.ml`, `instruction.ml` and
`decode.ml`, and the same files in `../s2n-bignum/x86/proofs`), and, for
the theorems of memory safety and constant time, the events that the
semantics emits (`../s2n-bignum/common/safety.ml`). The models are tested,
not proved, against other implementations of the instructions.

## The code

That the machine code proved is the machine code of the binary:

 - For the compiled builds, the proofs are about the transcription of the
   binary in `<build>/*.S`, as the Makefile assembles it.
   `scripts/gen_libmlkem_s.py` and `scripts/gen_libmldsa_s.py` check that
   the assembled transcription of a whole image is byte for byte the
   image of the pre-built library when they write it, and
   `scripts/check_transcription.py` compares the transcription of a single
   function with the binary. They are run by hand against a checkout of
   mlkem-native or mldsa-native; neither `make` nor CI runs them. That the
   binaries are built from the sources and with the compilers that the
   READMEs name is taken from `binaries/builds.json` of mlkem-native and
   mldsa-native and the SHA-256 hashes there; nothing here rebuilds them.
 - For the ML-KEM API in assembly, the proofs are about the image that
   GNU ld links from the objects that the Makefile assembles
   (`mlkem/<arch>/asm*/image.mk`). Its sources are written so that GNU as,
   GNU as `-O2` and clang 18 make the same code of them; other assemblers
   may not.
 - The proofs run in `mlx-native` with `../s2n-bignum` in HOL Light's
   load path. A path in a proof names a file in `mlx-native` if there is
   one, and otherwise the file in s2n-bignum. No top-level directory in
   `mlx-native` has the same name as one in s2n-bignum, so no file there
   takes the place of an s2n-bignum file. Where `mlx-native` has its own
   copy of an s2n-bignum kernel (`mlkem/<arch>/asm/kernels`), the proofs
   load the copy and not s2n-bignum's.

## The specifications

The theorems of the API functions are stated with the specifications of
FIPS 202, FIPS 203 and FIPS 204 in `spec/fips202/fips202.ml`,
`spec/fips203/fips203.ml` and `spec/fips204/fips204.ml`, written by hand.
A second model of FIPS 203 and one of FIPS 204, compiled from the
pseudocode of the standards, are proved equal to them for the operations
that the theorems are about (`spec/fips203/generated/core/README.md` and
`spec/fips204/generated/core/README.md`), so that an error in a
specification would have to be in both. Those READMEs say what is not
covered: neither model is checked against the text of the standards, and
both use the SHA-3 definitions of `fips202.ml`.

The contracts of the functions that the API functions call are stated
with specifications of those functions, such as the functional
specifications of the C functions of mldsa-native in `mldsa/model`. The
link file of a build proves them and discharges them, so they are not
part of what has to be trusted. What is claimed is in the theorems that
the link files print: for mlkem-native, the `_CORRECT` and `_SAFE`
theorems of the API functions, stated with FIPS 203, and the
`_FIPS203` theorems of `fips203.ml` of each build; for mldsa-native, the
`_FIPS204` theorems of `fips204*.ml` of each build, stated with FIPS 204,
while its `_CORRECT` and `_SAFE` theorems are stated with the functional
specifications in `mldsa/model`.

## The statements

 - The hypotheses of the theorems of the API functions, under
   "Hypotheses" in the READMEs: where the image is loaded, which buffers
   do not overlap, the stack, and the contracts of the C library
   functions and of randombytes, whose code is not in the image.
 - Which values the events of a call may depend on. A theorem of constant
   time and memory safety says that the events are a function of the
   values that it names, such as the addresses, the lengths and public
   values like rho. A reader has to agree that those values are public.
