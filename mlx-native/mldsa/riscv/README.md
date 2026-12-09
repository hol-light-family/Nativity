# Compiled RV32IM code from mldsa-native

This directory has proofs about the RV32IM code of [mldsa-native][1],
compiled by clang 21 with `-O2` and read from a pre-built shared
library. The proofs use the same functional specification as the
AArch64 proofs (`mldsa/model/mldsa_native_*.ml`) and the same lemmas
that relate it to FIPS 204 (`mldsa/lib/mldsa_native_fips204_*.ml`).
`mldsa/arm/README.md` describes these, the public arguments of the
events and the trusted base; this file describes what differs.

[1]: https://github.com/pq-code-package/mldsa-native

## The binary

The proofs are about `binaries/rv32im/multilevel/O2/libmldsa.so` of
mldsa-native at commit `c817bc7df` of its `binary-v2.1` branch. Its
`binaries/builds.json` records how the file is built: from the v2.1.0
release (commit `c9999d775`), as the multilevel build
(`examples/multilevel_build`), by clang 21.1.8 and LLD 21.1.8 in the nix
shell `.#binary-rv32im` of mldsa-native, with the ILP32 musl headers of
the pinned Zig package and the flags

```
-O2 -g -gdwarf-4 -gsplit-dwarf -fPIC -fno-stack-protector
--target=riscv32-linux-musl -march=rv32im -mabi=ilp32 -mno-relax
```

As in the AArch64 multilevel build, the code shared by the three
parameter sets has the namespace `mldsa_` and the rest `mldsa44_`,
`mldsa65_` and `mldsa87_`. The file has 42 exported functions, the 14
API functions for each parameter set, and imports `memcpy`, `memset`
and `randombytes`. `tools/rv32im-pins.json` pins the commit and the
SHA-256 hashes of `binaries/builds.json` and of the binary.

To get the files, from a clone of mldsa-native:

```
mkdir -p <root>/mldsa/binaries/rv32im/multilevel/O2
git show c817bc7df:binaries/builds.json > <root>/mldsa/binaries/builds.json
git show c817bc7df:binaries/rv32im/multilevel/O2/libmldsa.so \
  > <root>/mldsa/binaries/rv32im/multilevel/O2/libmldsa.so
```

## How the code is read into HOL

There is no assembly transcription. `tools/rv32im_image.py` reads the
ELF file, checks its hashes against `tools/rv32im-pins.json` and writes
the HOL files, in mlx-native:

```
python3 tools/rv32im_image.py --root <root> layout mldsa/multilevel/O2 \
  > mldsa/riscv/clang21_O2/layout.ml
python3 tools/rv32im_image.py --root <root> image mldsa/multilevel/O2 \
  > mldsa/riscv/clang21_O2/image.ml
python3 tools/rv32im_image.py --root <root> function mldsa/multilevel/O2 \
  mldsa_poly_caddq > mldsa/riscv/clang21_O2/poly_caddq.ml
```

 - `clang21_O2/layout.ml` gives names to the offsets in the file, as
   `mldsa/arm/<build>/layout.ml` does (see `lib/layout.ml`): the
   functions, the data symbols, the sections, the four PT_LOAD segments
   (`load0` to `load3`), the GOT entries (`got_memcpy`, `got_memset`,
   `got_randombytes`), the PLT entries and the size `libmldsa_size`.
   `clang21_O2/libmldsa.ml` loads it and adds names for data without a
   symbol: the three jump tables of `prepare_domain_separation_prefix`
   and the OID of SHAKE256 in each of the three OID tables.
 - `clang21_O2/image.ml` defines the bytes of the four PT_LOAD segments
   and `rv32im_mldsa_multilevel_O2_image pc mc mf mr`, the list of the
   segments at the load address `pc`, each as its address and bytes,
   with the dynamic relocations applied: the pointer tables of
   `prepare_domain_separation_prefix` hold `pc` plus the offsets of
   their targets, and the GOT entries hold the addresses `mc`, `mf` and
   `mr` of memcpy, memset and randombytes.
 - `clang21_O2/<f>.ml` (`poly_caddq.ml`, `keccakf1600_permute.ml`, ...)
   has the instruction words of one function, for the proofs that run it
   on its own and then transfer the result to the image
   (`lib/riscv/image*.ml`).

Since the relocated bytes depend on `pc`, the theorems state that the
image is loaded with

```
ALL (\(a,bs). bytes_loaded s a bs)
    (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr))
```

rather than with `aligned_bytes_loaded` of one constant.

## Organization

As in `mldsa/arm`, `clang21_O2/proofs/<f>_spec.ml` states the theorems
of a unit and `<f>_proof.ml` proves them, relative to the statements of
the units it uses. The API function `<api>` of parameter set `NN` has
the unit `<api>_NN`. The other units are the functions of the image and
parts of the larger ones (the signing loop, the samplers and the steps
of verification), which the RV32IM proofs prove separately.
`mldsa/riscv/lib` has the tools of these proofs that do not depend on
the build, and `lib/riscv` those shared with mlkem-native.

The simulation of the code of an API function gives its theorems in a
form of their own, the import form: the inputs as byte lists, for some
functions the stack frame as several regions, the events as a function
of the arguments that the simulation passes, and some results stated
with functions of the RV32IM proofs. The proofs prove these theorems as
`..._FULL_IMPORT`, `..._CORRECT_IMPORT`, `..._SAFE_IMPORT` and
`..._FIPS204_IMPORT`, and derive from them the theorems in the form of
the AArch64 build with `MLD_RV32_RESTATE_TAC`
(`mldsa/riscv/lib/api_restate.ml`): `..._FULL` and `..._FIPS204` from
the import form, and `..._CORRECT` and `..._SAFE` from `..._FULL`, as
the AArch64 proofs do. For `signature_pre_hash_internal` and
`signature_pre_hash_shake256`, `..._CORRECT` comes from
`..._CORRECT_IMPORT` instead.
`clang21_O2/proofs/signing_restate*.ml` have the lemmas for the
restatement of the signing functions.

`clang21_O2/fips204.ml`, `fips204_sign.ml` and `fips204_verify.ml` bind
the `..._FIPS204` theorems, and `fips204_safe.ml` states the
`..._SAFE_FIPS204` theorems (see below). `link.ml`, `proofs.mk` and
`link_costs.tsv` are generated as for AArch64:

```
python3 tools/native_link.py mldsa riscv clang21_O2 \
  > mldsa/riscv/clang21_O2/link.ml
python3 tools/native_proofs_mk.py mldsa riscv clang21_O2 \
  > mldsa/riscv/clang21_O2/proofs.mk
python3 tools/link_costs.py mldsa riscv clang21_O2 [LOG]
```

`make mldsa/riscv/clang21_O2/link.correct` runs all proofs in one
session and closes the theorems of the API functions.

## What is proved

For each of the 14 API functions (`keypair_internal`, `keypair`,
`pk_from_sk`, `signature_internal`, `signature`, `signature_extmu`,
`signature_pre_hash_internal`, `signature_pre_hash_shake256`,
`verify_internal`, `verify`, `verify_extmu`,
`verify_pre_hash_internal`, `verify_pre_hash_shake256` and
`prepare_domain_separation_prefix`) and each parameter set, the link
closes `MLDSA_NATIVE_<API>_<NN>_CLANG21_O2_IMAGE_SUBROUTINE_FULL`,
`..._CORRECT` and `..._SAFE`, and, for all but
`prepare_domain_separation_prefix`, `..._FIPS204` and `..._SAFE_FIPS204`:
204 theorems. They have the meaning and, but for the differences
below, the statements of the AArch64 theorems.
`..._SAFE_FIPS204` is `MLD_FIPS204_DISCHARGE` applied to `..._SAFE`, as
in `mldsa/arm/gcc12_O2/fips204_safe.ml`: it assumes no termination
hypothesis and, for signing, no bound on the secret key.

## Differences from the AArch64 statements

The theorems that the link closes have the form of those of the
AArch64 build (`mldsa/arm/gcc12_O2/proofs/*_spec.ml`): the same
arguments, the inputs as AArch64 reads them (`M`, `skb j`, ...), one
stack region `word_sub stackpointer (word N),N`, the events as
`exists f_events. forall ...` with the arguments that AArch64 passes to
`f_events`, the same termination hypotheses and the results in the
terms of `mldsa/model`. They differ where the instruction set or the
binary forces it:

 - The theorems are about `ensures riscv`, with 32-bit addresses:
   `pc + libmldsa_size <= 2 EXP 32` and lengths below `2 EXP 32`. The
   return address is in `RA`, the GOT entries have 4 bytes, and the
   functions may change the registers of
   `MAYCHANGE_REGS_PERMITTED_BY_ABI` (RV32IM has no flags).
 - The image is the relocated list of segments described above, with
   the addresses of the C library functions as arguments, rather than
   values read from the GOT.
 - The return address and the addresses `mc`, `mf` and `mr` of the C
   library functions are multiples of 4 (`aligned 4 returnaddress`,
   ...). Without the C extension, RV32IM jumps only to such addresses,
   and the model (`../s2n-bignum/riscv/proofs/instruction.ml`) leaves
   the state unconstrained after a jump to another one.
 - The binary is built with `-fno-stack-protector`, so there is no
   stack protector guard and no `got_stack_chk_guard` in the statements.
 - `N` is the size of the RV32IM stack frame, for example 49248 rather
   than 49536 for `signature_internal` of ML-DSA-44.
 - The contracts of memset and memcpy are those of
   `lib/riscv/mlkem_native_libc_full.ml`, and that of randombytes
   `randombytes_safety_contract` of `lib/riscv/mlkem_native_libc.ml`.
   They say what the AArch64 contracts say, with RA and the RV32IM ABI.
   The verification functions assume `memset_full_contract`, not
   `memset_ret_full_contract`: their RV32IM code does not use the value
   that memset returns. `keypair_internal`, `keypair`, `pk_from_sk`,
   `verify_internal` and `verify_extmu` also assume
   `memcpy_full_contract`: their RV32IM code calls memcpy, in
   `polyvec_matrix_expand_eager`.
 - `memaccess_inbounds` lists the tables that the RV32IM code reads:
   `rodata_mld_KeccakF_RoundConstants`, `rodata_mld_zetas` and the GOT
   entries; for `signature`, `signature_pre_hash_internal`,
   `signature_pre_hash_shake256`, `verify_pre_hash_internal` and
   `prepare_domain_separation_prefix` also the jump table
   `mldsaNN_prepare_domain_separation_prefix_jump_table` and the OID
   table `rodata_mld_get_hash_oidNN_oid_map`, under its AArch64 name
   `mldsaNN_prepare_domain_separation_prefix_oid_map`, which
   `libmldsa.ml` defines, and for the last three of these the pointer
   table
   `data_rel_ro__Lswitch_table_mldsaNN_prepare_domain_separation_prefix`.
   `verify_pre_hash_shake256` reads only the 11 bytes of the OID of
   SHAKE256 in the OID table, which `libmldsa.ml` names
   `rodata_mld_get_hash_oidNN_oid_map_shake256`. The binary has no other
   tables: none of the other constant tables that the AArch64
   statements list (`mldsa_poly_reduce_consts`, ...).
 - The `..._FIPS204` theorems compare `word_zx(C_RETURN s)` with the
   return codes. The return value is a 32-bit word on RV32IM, and the
   codes `MLD_ERR_...` and those that `mld_sign_status` and
   `mld_verify_status` give are 64-bit words
   (`mldsa/model/mldsa_native_errors.ml`).

## The pre-hash signing functions

On AArch64, `f_events` of `signature_pre_hash_internal` and
`signature_pre_hash_shake256` gets `mld_sign_declass_NN skb MU RND`,
where `MU` is `mld_sign_mu` of the prefix `PRE` with the length
`PLEN = mld_domain_separation_prefix_length HA ctxlen phlen`. `PLEN` is
the length of the prefix when the function signs, and 0 when it rejects
its inputs (an invalid hash ID or pre-hash length, or `255 < ctxlen`).

The import form of these functions
(`proofs/signing_prehash_common_spec.ml`,
`proofs/signing_prehash_shake256_common_spec.ml`) passes to its function
of the events `mld_sign_declass_NN` for this `MU` when the function
rejects its inputs, and for the message representative that the code
computes otherwise. The simulation proves the first case because the
function then returns before signing, and its events do not depend on
this argument. The restatement gives `MU` in both cases
(`MLD_RV32_SIGN_MU_SEQ` and `MLD_RV32_PH_ERR` in
`proofs/signing_restate.ml`).
