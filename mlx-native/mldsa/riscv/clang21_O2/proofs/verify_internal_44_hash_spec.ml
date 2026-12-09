(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_exec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_context_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_absorb_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_finalize_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake256_short_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/lib/mldsa_native_hash.ml";;

(* The first 64 bytes occupy the low 512 bits of the little-endian
   transcript. Six rate blocks leave 16 bytes in the context. *)
let MLDSA_VERIFY44_ABSORB_ROWS_STMT =
 `!mu rows. mu < 2 EXP 512 ==>
    mld_keccak_absorb 136 (FST(mld_keccak_absorb 136 (word 0) 0 64 mu)) 64 768 rows =
    mld_keccak_absorb 136 (word 0) 0 832 (mu + 2 EXP 512 * rows)`;;

let MLDSA_VERIFY44_ABSORB_ROWS = assume_spec MLDSA_VERIFY44_ABSORB_ROWS_STMT;;

let MLDSA_VERIFY_INTERNAL_44_HASH_FINALIZE_STMT =
 `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc sp. aligned 4096 (word pc:int32) /\ pc+libmldsa_size <= 2 EXP 32 /\
      aligned 16 sp /\ aligned 4 mf /\
      ALLPAIRS nonoverlapping [word_add sp (word 0x5fb0),204;word_sub sp (word 320),320]
                              [word pc,libmldsa_size;ea,el]
    ==> ?delta. !e mu rows cp rb.
    ensures riscv
     (\s. ALL (\(a,bs). bytes_loaded s a bs)
            (rv32im_mldsa_multilevel_O2_image pc (val(cp:int32)) (val mf) (val(rb:int32))) /\
          read PC s = word(pc+0xb414) /\ read SP s = sp /\
          read(memory :> bytes(word_add sp (word 0x5c60),64)) s = mu /\
          read(memory :> bytes(word_add sp (word 0x5ca0),768)) s = rows /\
          read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
     (\s. read PC s = word(pc+0xb490) /\ read S2 s = word_add sp (word 0x5fb0) /\
          read(memory :> wbytes(word_add sp (word 0x5fb0))) s =
            mld_shake256_state 832 (mu + 2 EXP 512 * rows) /\
          read(memory :> bytes32(word_add (word_add sp (word 0x5fb0)) (word 200))) s = word 136 /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta
            [word_add sp (word 0x5c60),64;word_add sp (word 0x5ca0),768;word_add sp (word 0x5fb0),204;
             word_sub sp (word 320),320;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;ea,el]
            [word_add sp (word 0x5fb0),204;word_sub sp (word 320),320])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S2] ,,
      MAYCHANGE [memory :> bytes(word_add sp (word 0x5fb0),204);memory :> bytes(word_sub sp (word 320),320)])`;;

let MLDSA_VERIFY_INTERNAL_44_HASH_FINALIZE = assume_spec MLDSA_VERIFY_INTERNAL_44_HASH_FINALIZE_STMT;;
