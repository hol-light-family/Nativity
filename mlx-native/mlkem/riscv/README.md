# Compiled RV32IM code from mlkem-native

This directory has proofs about the RV32IM code of [mlkem-native][1],
compiled by clang 21 with `-O2` and read from a pre-built shared
library. The proofs use the specifications of the AArch64 proofs, FIPS
203 in `spec/fips203/fips203.ml`, and the lemmas of `mlkem/lib` that
relate the code to it. `mlkem/arm/README.md` describes these, the
contracts of the C library functions, the public arguments of the events
and the trusted base; this file describes what differs.

[1]: https://github.com/pq-code-package/mlkem-native

## The binary

The proofs are about `binaries/rv32im/multilevel/O2/libmlkem.so` of
mlkem-native at commit `ce25e8a8d` of its `binary-v2.1` branch, the
commit that also has the AArch64 binaries of `mlkem/arm`. Its
`binaries/builds.json` records how the file is built: from the v2.1.0
release (commit `4d69d6b03`), as the multilevel build
(`examples/multilevel_build`), by clang 21.1.8 and LLD 21.1.8 in the nix
shell `.#binary-rv32im` of mlkem-native, with the ILP32 musl headers of
the pinned Zig package and the flags

```
-O2 -g -gdwarf-4 -gsplit-dwarf -fPIC -fno-stack-protector
--target=riscv32-linux-musl -march=rv32im -mabi=ilp32 -mno-relax
```

As in the AArch64 multilevel build, the code shared by the three
parameter sets has the namespace `mlkem_` and the rest `mlkem512_`,
`mlkem768_` and `mlkem1024_`. The file exports the 7 API functions of
each parameter set, 21 in all, and imports `memcpy`, `memset` and
`randombytes`. `tools/rv32im-pins.json` pins the commit and the SHA-256
hashes of `binaries/builds.json` and of the binary.

To get the files, from a clone of mlkem-native, and to check them, in
mlx-native:

```
mkdir -p <root>/mlkem/binaries/rv32im/multilevel/O2
git show ce25e8a8d:binaries/builds.json > <root>/mlkem/binaries/builds.json
git show ce25e8a8d:binaries/rv32im/multilevel/O2/libmlkem.so \
  > <root>/mlkem/binaries/rv32im/multilevel/O2/libmlkem.so
python3 tools/rv32im_image.py --root <root> check mlkem/multilevel/O2
```

## How the code is read into HOL

There is no assembly transcription of the image. `tools/rv32im_image.py`
reads the ELF file, checks it against the pins and writes the HOL files,
in mlx-native:

```
python3 tools/rv32im_image.py --root <root> layout mlkem/multilevel/O2 \
  > mlkem/riscv/clang21_O2/layout.ml
python3 tools/rv32im_image.py --root <root> image mlkem/multilevel/O2 \
  > mlkem/riscv/clang21_O2/image.ml
python3 tools/rv32im_image.py --root <root> function mlkem/multilevel/O2 \
  mlkem768_dec > mlkem/riscv/clang21_O2/dec_k3.ml
```

 - `clang21_O2/layout.ml` gives names to the offsets in the file, as
   `mlkem/arm/<build>/layout.ml` does (see `lib/layout.ml`): the
   functions, the two tables of read-only data
   (`rodata_mlk_KeccakF_RoundConstants` and `rodata_mlk_zetas`), the
   sections, the four PT_LOAD segments (`load0` to `load3`), the GOT
   entries (`got_memcpy`, `got_memset`, `got_randombytes`), the PLT
   entries and the size `libmlkem_size`.
 - `clang21_O2/image.ml` defines the bytes of the four segments and
   `rv32im_mlkem_multilevel_O2_image pc mc mf mr`, the list of the
   segments at the load address `pc`, each as its address and bytes,
   with the addresses `mc`, `mf` and `mr` of memcpy, memset and
   randombytes in the GOT entries. The binary has no other dynamic
   relocations.
 - `clang21_O2/<f>.ml` (`poly_ntt.ml`, `dec_k3.ml`, ...) has the
   instruction words of one function: `mlkem_<f>`, `mlk_<f>`, or for
   `<f>_k<k>` the function `mlkem<n>_<f>` of the parameter set with
   k = 2, 3, 4 for n = 512, 768, 1024. The proofs decode the code of a
   function from these words, and the rules of `lib/riscv/image*.ml`
   check that they are the words of the image at the address of the
   function.
 - `clang21_O2/poly_tobytes.S` is a transcription of `mlkem_poly_tobytes`
   in assembly, which `make` assembles with `RISCV_ASSEMBLE` and its proof
   reads with `define_assert_from_elf`. `clang21_O2/image_code.ml` checks
   that its words are those of the image.

`clang21_O2/libmlkem.ml` loads `layout.ml` and `image.ml`. As the GOT
entries depend on the addresses of the C library functions, the theorems
state that the image is loaded with

```
ALL (\(a,bs). bytes_loaded s a bs)
    (rv32im_mlkem_multilevel_O2_image pc (val mc) (val mf) (val mr))
```

rather than with `aligned_bytes_loaded` of one constant.

`poly_tobytes.o` is the only object file of the build. The Makefile
assembles it with the first of `riscv32-unknown-linux-gnu-as`,
`riscv64-linux-gnu-as` and `riscv64-unknown-elf-as` on the PATH; clang
can be used instead:

```
make RISCV_ASSEMBLE="clang --target=riscv32 -march=rv32im -mabi=ilp32 \
  -mno-relax -c" ...
```

## Organization

As in `mlkem/arm`, `clang21_O2/proofs/<f>_spec.ml` states the theorems
of a unit and `<f>_proof.ml` proves them, relative to the statements of
the units it uses (`lib/riscv/relative.ml`). The API function
`mlkem<n>_<api>` has the unit `<api>_k<k>`. The other units are the
functions of the image, the parts of the larger ones, such as the
matrix generation, the rejection sampling and the noise sampling, and
groups of lemmas that several units use. A spec file states a theorem
`T` as `mlkem/arm/README.md` describes: `let T = assume_spec T_STMT;;`,
or `let T = assuming_proofs (fun () -> E);;` if the expression `E`
proves it through a function, and the proof file has
`let T = prove(T_STMT,TAC);;` or `let T = E;;`. If `E` is long, the
spec file defines it as `T_PROOF ()` and the proof file has
`let T = T_PROOF ();;`. A lemma whose statement has type variables
stays `let L = prove(...)` in the spec file, as in `mlkem/arm`.

The files of `proofs/` without the suffix `_spec` or `_proof` have
definitions, rules and tactics shared by several units. `link.ml` loads
them and the spec files before the jobs, and `fips203.ml` after them.
`mlkem/riscv/lib` has the tools of these proofs that do not depend on
the build, and `lib/riscv` those shared with mldsa-native: the contracts
of the C library functions, the Keccak lemmas and the tools for the
image.

The proofs of the API functions state their results first in a form that
follows the code, with one variable for each part of the stack frame
that a callee uses and with the contracts of the C library functions
outside the other variables. `mlkem/riscv/lib/api_restate.ml` derives the
statements of the spec files, which have the form of the AArch64
statements, from these (`RV32_API_CORRECT_TAC` and `RV32_API_SAFE_TAC`).
For keypair, keypair_derand and enc, the rules of
`proofs/keypair_functional_link.ml`, `proofs/keypair_k<k>_safety_link.ml`
and `proofs/enc_random_weak_link.ml` put the results in the first form
together from the theorems of their parts.

`clang21_O2/fips203.ml` states the `..._FIPS203` and `..._SAFE_FIPS203`
theorems (see below). `link.ml`, `proofs.mk` and `link_costs.tsv` are
generated as for AArch64:

```
python3 tools/native_link.py mlkem riscv clang21_O2 \
  > mlkem/riscv/clang21_O2/link.ml
python3 tools/native_proofs_mk.py mlkem riscv clang21_O2 \
  > mlkem/riscv/clang21_O2/proofs.mk
python3 tools/link_costs.py mlkem riscv clang21_O2 [LOG]
```

`make mlkem/riscv/clang21_O2/link.correct` runs all proofs in one
session and closes the theorems of the API functions, on several domains
with `HOL_PAR=1` and `S2N_PAR_DOMAINS` (see "Running proofs in parallel"
in `mlkem/arm/README.md`).

## What is proved

For each of the API functions `keypair_derand`, `keypair`, `enc_derand`,
`enc`, `dec`, `check_pk` and `check_sk` and each parameter set, the link
closes `MLKEM_NATIVE_<API>_K<k>_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT` and
`..._SAFE`, for `check_pk` and `check_sk` also `..._FULL`, and the
theorems of `fips203.ml`: `..._FIPS203` for all seven functions and
`..._SAFE_FIPS203` for the first five. These are 84 theorems. They have
the meaning of the AArch64 theorems of the same names ("Hypotheses" and
"What is proved in the gcc 12 -O2 image" in `mlkem/arm/README.md`): the
functions compute key generation, encapsulation, decapsulation and the
input checks of FIPS 203, and their events, which include the addresses
of all memory accesses, depend only on the public arguments. The
`..._FIPS203` and `..._SAFE_FIPS203` theorems do not assume that
SampleNTT terminates.

## Differences from the AArch64 statements

The statements have the names, the kinds, the FIPS 203 functions, the
contracts and the arguments of the events of the AArch64 statements of
`mlkem/arm/gcc12_O2`, with these differences, which come from the
instruction set or the binary:

 - The theorems are about `ensures riscv`, with 32-bit addresses:
   `aligned 4096 (word pc:int32)` and `pc + libmlkem_size <= 2 EXP 32`.
   The return address is in `RA`, the GOT entries have 4 bytes, and the
   functions may change the registers of
   `MAYCHANGE_REGS_PERMITTED_BY_ABI` (RV32IM has no flags and no X18).
   The stack frames have other sizes.
 - The image is the list of segments described above. Since it holds the
   addresses of all three C library functions, every theorem has
   variables for all three, also for the functions that call fewer of
   them: keypair_derand, enc_derand and dec have `mr`, and check_pk and
   check_sk have `addr_memcpy` and `addr_randombytes`. In the SAFE
   theorems of keypair_derand and enc_derand, `mr` is quantified outside
   `f_events`, with the contracts. The GOT entries are part of
   `(word pc,libmlkem_size)`, so the disjointness hypotheses do not list
   them separately.
 - The return address and the addresses of the C library functions that
   the function calls are multiples of 4 (`aligned 4 returnaddress`,
   `aligned 4 mf`, ...). RV32IM without the C extension raises an
   exception on a jump to another address, and the model
   (`../s2n-bignum/riscv/proofs/instruction.ml`) allows any next state
   then.
 - The binary is built with `-fno-stack-protector`. There is no stack
   guard, so the statements have no `guard`, no `got_stack_chk_guard` and
   no `guard` argument of the events.
 - The SAFE theorems of keypair and keypair_derand for all parameter
   sets, and those of enc, enc_derand and dec for ML-KEM-768, assume
   `memcpy_full_contract` in place of `memcpy_safety_contract`. clang
   copies the 32-byte seed of the matrix A with memcpy before the matrix
   is sampled, and the events of the sampling depend on the copied
   bytes, so these proofs need the bytes that memcpy writes as well as
   its events. `memcpy_full_contract`
   implies `memcpy_safety_contract` (`MEMCPY_FULL_CONTRACT` in
   `lib/riscv/mlkem_native_libc_full.ml`). The other SAFE theorems
   assume `memcpy_safety_contract`.
 - The RV32IM code of check_sk calls memset, and the AArch64 code does
   not. Its theorems assume `memset_contract` (CORRECT) or
   `memset_full_contract` (SAFE and FULL), and its events have the
   argument `mf`.
 - `memaccess_inbounds` lists the two tables of read-only data, which are
   the only ones in the binary, and the GOT entries of the functions
   called. The other constants that the AArch64 code reads from memory,
   such as `mlkem_poly_cbd2_consts` and `mlkem_poly_tomont_consts`, are
   built in registers by the RV32IM code.

Some hypotheses, and some regions in the lists of `memaccess_inbounds`,
come in another order than in the AArch64 statements.
