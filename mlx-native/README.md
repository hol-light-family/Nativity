# mlx-native

Specifications and proofs, in HOL Light, about the machine code of
[mlkem-native](https://github.com/pq-code-package/mlkem-native) and
[mldsa-native](https://github.com/pq-code-package/mldsa-native), two
implementations of ML-KEM (FIPS 203) and ML-DSA (FIPS 204) developed
under the Post-Quantum Cryptography Alliance and Linux Foundation.

The proofs operate on the machine code level. For each build listed
below, they prove that the API functions of the library (key
generation, encapsulation and decapsulation for ML-KEM; key generation,
signing and verification for ML-DSA, and the input checks)
compute what FIPS 203 or FIPS 204 specifies, that their memory accesses
stay within the buffers they are given, and that their branches and
memory addresses do not depend on secret data. The machine code is that
of pre-built binaries of mlkem-native and mldsa-native, compiled from
their portable C code, and of an implementation of the ML-KEM API
written directly in assembly, for AArch64 and for x86-64 with AVX2 and
with AVX-512.

The proofs build on [s2n-bignum](https://github.com/awslabs/s2n-bignum),
the submodule at `../s2n-bignum`, for the models of the instruction sets, the
program logic and the proof tools. [SOUNDNESS.md](SOUNDNESS.md) says
what the theorems depend on.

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
| `mldsa/arm/gcc12_O2_reduced_ram` | the same, reduced-RAM configuration | gcc 12.3.0 `-O2` |
| `mldsa/arm/gcc12_Os` | mldsa-native v2.1.0, multilevel build | gcc 12.3.0 `-Os` |
| `mldsa/arm/clang23_O3_mono_reduced_ram` | mldsa-native v2.1.0, one translation unit, reduced RAM | clang 23.1.3 `-O3` |
| `mldsa/x86/gcc12_O2` | mldsa-native v2.1.0, multilevel build | gcc 12.3.0 `-O2` |
| `mldsa/x86/gcc12_O2_reduced_ram` | the same, reduced-RAM configuration | gcc 12.3.0 `-O2` |
| `mldsa/x86/clang23_O3_mono_reduced_ram` | mldsa-native v2.1.0, one translation unit, reduced RAM | clang 23.1.3 `-O3` |

`mlkem/arm/README.md`, `mlkem/x86/README.md`, `mldsa/arm/README.md` and
`mldsa/x86/README.md` say where each binary comes from, how its code is
transcribed and checked, and what is proved about it, with the
hypotheses of the theorems. `mlkem/arm/asm/README.md`,
`mlkem/x86/asm/README.md` and `mlkem/x86/asm_avx512/README.md` describe
the ML-KEM API in assembly.

## Organization

Paths here are relative to `mlx-native`; `../s2n-bignum` is the
submodule with the instruction models, the program logic and the
proof tools.

```
Makefile             builds and runs the proofs (run make here)
spec/fips202/        SHA-3 (FIPS 202), its properties and tests
spec/fips203/        ML-KEM (FIPS 203), its properties, a second model
                     compiled from the pseudocode of the standard
                     (generated/), and tests on the ACVP vectors
spec/fips204/        ML-DSA (FIPS 204), the same
lib/                 proof tools shared by all builds (relative.ml for the
                     spec and proof files, layout.ml for the names of
                     addresses), and lib/arm, lib/x86 for one instruction set
mlkem/lib/           lemmas about mlkem-native that hold for both
                     instruction sets
mlkem/<arch>/        <arch> is arm (AArch64) or x86 (x86-64):
  README.md          the builds and their proofs
  lib/               lemmas and tactics for this instruction set
  scripts/           transcription, layout and checking scripts
  <build>/           one directory per binary:
    *.S              its code, transcribed from the binary
    layout.ml        names for the addresses in the binary
    lib*.ml          the image of the whole binary
    proofs/          a spec file and a proof file for each function
    link.ml          all the proofs of the build in one session
    fips203.ml       the theorems of the API functions with FIPS 203
    proofs.mk        the make rules of the build (generated)
  asm/               the ML-KEM API in assembly, in the same way, with
    kernels/         the kernels it calls, and their standalone proofs
mlkem/tests/         tests and benchmarks of the ML-KEM API in assembly
mldsa/               the same for mldsa-native, with mldsa/model/ for the
                     functional specifications of its C functions
tools/               generators of link.ml and proofs.mk, and the scripts
                     that build and run the proofs
```

## Running the proofs

The proofs need HOL Light built with `HOLLIGHT_USE_MODULE=1` and a
version that reads `HOLLIGHT_LOAD_PATH`, OCaml with `zarith`, and the
GNU assembler and linker for the instruction set of the build. The
proofs are about ELF objects, as on Linux. On a Linux host of the same
architecture, the Makefile uses the system's `as` and `ld`; otherwise,
and always on macOS, the first of the prefixes `aarch64-linux-gnu-`,
`aarch64-unknown-linux-gnu-` and `aarch64-elf-` whose `as` is on the
PATH, and the same for `x86_64` (`ARM_PREFIX` and `X86_PREFIX` set them
explicitly). The `cross-aarch64` and `cross-x86_64` nix shells of
mlkem-native, for example, provide the `-unknown-linux-gnu-` ones.

In `mlx-native`:

    make HOLDIR=<hol-light> mlkem/arm/gcc12_O2/link.correct

runs every proof of the build `mlkem/arm/gcc12_O2` in one session and
fails unless every contract of the build is proved and the theorems of
the API functions have no hypotheses left. `make` with the path of any
`.ml` file with `.correct` for `.ml` runs that file alone, e.g.
`make HOLDIR=<hol-light> mlkem/arm/gcc12_O2/proofs/poly_ntt_proof.correct`.

`tools/build-proof.sh` compiles a proof into a native binary
(`X.native`), and `tools/run-proof.sh` runs it and writes its output to
`X.correct`. Both run in `mlx-native`, with `../s2n-bignum` in
`HOLLIGHT_LOAD_PATH`: a path in a proof, such as `arm/proofs/base.ml`,
names a file in `mlx-native` if there is one, and otherwise the file in
s2n-bignum. No top-level directory in `mlx-native` has the same name as
one in s2n-bignum, so the two never overlap.

The link files can run their proof files on several OCaml 5 domains at
the same time, with a HOL Light whose kernel can be called from several
domains (see "Running proofs in parallel" in `../s2n-bignum/README.md`):

    make clean
    make HOLDIR=<hol-light> HOL_PAR=1 mlkem/arm/gcc12_O2/link.native
    S2N_PAR_DOMAINS=12 make HOLDIR=<hol-light> HOL_PAR=1 \
      mlkem/arm/gcc12_O2/link.correct

`python3 tools/check-native-generated.py` checks that every `link.ml`
and `proofs.mk` is what `tools/native_link.py` and
`tools/native_proofs_mk.py` write now; the headers of the generators say
when to regenerate them.

### Reference run times

Wall times of the link file of each build, measured on `native-unify`
of s2n-bignum (see "Provenance") with stock HOL Light at `b5d59ef` for
serial runs, HOL Light with PR 214 at `7ab61da` for `HOL_PAR=1`, OCaml
5.5.2 and camlp5 8.05.03, on a 64-core AArch64 machine (Neoverse V1)
with `S2N_PAR_DOMAINS=12`. `Contracts` is the number of contracts that
the run states, proves and closes. Each time is one run.

| Build | Contracts | Wall time |
|---|---|---|
| mlkem/arm/gcc12_O2 | 546 | 1728 s |
| mlkem/arm/gcc12_O2_mono | 462 | 1646 s |
| mlkem/arm/gcc12_O3 | 624 | 5885 s |
| mlkem/arm/gcc12_Os | 528 | 1323 s |
| mlkem/arm/clang17_O2 | 674 | 3907 s |
| mlkem/arm/clang17_O3 | 612 | 4169 s |
| mldsa/arm/gcc12_O2 | 578 | 1898 s |
| mldsa/arm/gcc12_O2_reduced_ram | 545 | 5955 s |
| mldsa/arm/gcc12_Os | 629 | 1922 s |
| mldsa/arm/clang23_O3_mono_reduced_ram | 212 | 8814 s (8 domains) |
| mlkem/x86/gcc12_O2 | 593 | 1853 s |
| mldsa/x86/gcc12_O2 | 578 | 1860 s |
| mldsa/x86/gcc12_O2_reduced_ram | 540 | 2233 s |
| mldsa/x86/clang23_O3_mono_reduced_ram | 212 | 9967 s (8 domains) |
| mlkem/x86/asm (AVX2) | 768 | 2697 s |
| mlkem/x86/asm_avx512 | 759 | 2662 s |

The two x86 `asm` rows were measured with both link files running at the
same time, each on 12 domains of CPUs 0-31 of the machine above (other
users were on the machine too): about 14 minutes of each is the serial
loading of the spec files, which includes the definitions of the
kernels, and the 70 and 71 jobs take 1875 s and 1867 s. The AArch64
`asm` build states 160 contracts; its 60 jobs take 18700 s of CPU time
together. Its job `decompress_d11` fails with `HOL_PAR=1` when it runs
beside the other jobs and passes otherwise (see `mlkem/arm/asm/README.md`).

## The s2n-bignum submodule

`../s2n-bignum` is pinned to a commit from `origin/nativity-base`,
which adds the infrastructure these proofs need to s2n-bignum's `main`.
Initialize the pinned checkout from the repository root:

    git submodule update --init -- s2n-bignum

It has no kernels of its own: the kernels of the ML-KEM API in
assembly, including copies of the s2n-bignum kernels whose code or
proof they needed changed, are in `mlkem/<arch>/asm/kernels`. The
changes add:

 - the AArch64 and x86 instructions that the compiled code and the
   assembly use, in the instruction models, the decoders and the
   simulators;
 - `common/par.ml`, an interface for running the parts of a proof at the
   same time, and its parallel backend `common/par_domains.ml`
   (`HOL_PAR=1`);
 - tactics for safety and constant time, and rules of `x86.ml` that
   accept contracts as assumptions;
 - `common/bitmap.ml`, `common/keccak_spec.ml` and
   `common/keccak_bitblast.ml`: definitions moved out of
   `common/mlkem_mldsa.ml` and the Keccak files of each instruction set,
   unchanged, so that the specifications here can share them;
 - a change to `common/elf.ml` that looks up object files through
   HOL Light's `load_path`, as `needs` looks up proof files, so that
   s2n-bignum's proofs find their objects when they run from here.

## Provenance

The contents were moved from the branch `native-unify` of s2n-bignum at
commit `bf32338c5`, where the proofs lived under `arm/` and `x86/`. The
files are those of that commit with the paths in them changed for this
layout, the comments whose lines the new paths made too long rewrapped,
and the make rules and scripts adapted to run in `mlx-native`.
`link.ml` and `proofs.mk` are regenerated: they load the same files in
the same order and have the same dependencies as on `native-unify`, with
the new paths, apart from `signatures.ml` and the Windows objects of the
kernels in the builds of the ML-KEM API in assembly. Every `.S` file
preprocesses to the same code as on `native-unify`. The history of each
file before the move is in that branch.
