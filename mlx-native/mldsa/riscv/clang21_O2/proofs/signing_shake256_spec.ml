(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_internal_44_spec.ml";;

(* Pending one-shot SHAKE256 implementation at 0x48e0, specialized to
   the 64-byte output used for HashML-DSA. The trace is chosen before ml. *)
let rv32_mldsa_shake256_64_full = new_definition
 `rv32_mldsa_shake256_64_full depth (mf:int32) (mc:int32) (mr:int32) ea el ev <=>
  ?hash. !e dst src n ml pc sp ra.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size <= 2 EXP 32 /\
    aligned 16 sp /\ aligned 4 ra /\ aligned 4 mf /\ aligned 4 mc /\
    n < 2 EXP 32 /\ LENGTH ml = n /\
    nonoverlapping (dst,64) (word_sub sp (word depth),depth) /\
    ALLPAIRS nonoverlapping [dst,64;word_sub sp (word depth),depth]
      [src,n;word pc,libmldsa_size;ea,el]
    ==> ensures riscv
     (\s. ALL (\(a,bs). bytes_loaded s a bs)
             (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
          read PC s = word(pc + mldsa_shake256) /\ read SP s = sp /\ read RA s = ra /\
          C_ARGUMENTS [dst;word 64;src;word n] s /\
          read (memory :> bytes(src,n)) s = num_of_bytelist ml /\
          read (memory :> bytes(ea,el)) s = ev /\ read events s = e)
     (\s. read PC s = ra /\ read (memory :> bytes(dst,64)) s = num_of_bytelist(mldsa_h ml 64) /\
          (?delta. read events s = APPEND delta e /\ delta = hash dst src n pc sp ra /\
             memaccess_inbounds delta [dst,64;src,n;word_sub sp (word depth),depth;
                 word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el]
                [dst,64;word_sub sp (word depth),depth]))
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [memory :> bytes(dst,64);memory :> bytes(word_sub sp (word depth),depth)])`;;

needs "mldsa/riscv/clang21_O2/proofs/shake256_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/lib/mldsa_native_fips204_sample.ml";;

let MLDSA_SIGNING_SHAKE256_BYTES_STMT =
 `!ml. list_of_seq (mld_shake256_byte (LENGTH ml) (num_of_bytelist ml)) 64 = mldsa_h ml 64`;;

let MLDSA_SIGNING_SHAKE256_BYTES = assume_spec MLDSA_SIGNING_SHAKE256_BYTES_STMT;;

let MLDSA_SIGNING_SHAKE256_READS_STMT =
 `!d dst src n sp pc ea el.
    memaccess_inbounds d [dst,64;src,n;word_sub sp (word 560),560;word(pc + rodata_mld_KeccakF_RoundConstants):int32,192;
                          word(pc + got_memset),4;ea,el] [dst,64;word_sub sp (word 560),560]
    ==> memaccess_inbounds d [dst,64;src,n;word_sub sp (word 560),560;word(pc + rodata_mld_KeccakF_RoundConstants),192;
                                  word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el]
                             [dst,64;word_sub sp (word 560),560]`;;

let MLDSA_SIGNING_SHAKE256_READS = assume_spec MLDSA_SIGNING_SHAKE256_READS_STMT;;

let MLDSA_NATIVE_SIGNING_SHAKE256_64_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
 `!mf mc mr ea el ev. memset_full_contract mf ea el ev
     ==> rv32_mldsa_shake256_64_full 560 mf mc mr ea el ev`;;

let MLDSA_NATIVE_SIGNING_SHAKE256_64_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_SIGNING_SHAKE256_64_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
