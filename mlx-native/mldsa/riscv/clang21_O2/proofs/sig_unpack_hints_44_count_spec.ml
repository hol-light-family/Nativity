(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/sig_unpack_hints_44.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_hints.ml";;

let MLDSA_HINT_COUNT44_EXEC =
  let entry = rv32im_mldsa_multilevel_O2_mldsa44_sig_unpack_hints_offset in
  RISCV_IMAGE_EXEC_RULE rv32im_mldsa_multilevel_O2_load1 0x4440
    rv32im_mldsa_multilevel_O2_mldsa44_sig_unpack_hints_mc
    (entry,entry+rv32im_mldsa_multilevel_O2_mldsa44_sig_unpack_hints_size);;

let MLDSA_HINT_COUNT44_ERROR_STMT =
 `!b row. 80 < val(b(80+row)) \/ val(b(80+row)) < mld_hints_start 80 b row
     ==> mld_unpack_hints_ret 80 4 b row = word 4294967295`;;

let MLDSA_HINT_COUNT44_ERROR = assume_spec MLDSA_HINT_COUNT44_ERROR_STMT;;

(* Over-limit counts take the first error branch. A decreasing count
   within the limit takes the second. Both return before clearing h. *)
let MLDSA_SIG_UNPACK_HINTS_44_COUNT_REJECT_STMT =
 `!row. row<4 ==> !sig pc stackpointer ra over.
    aligned 4096 (word pc:int32) /\ aligned 16 stackpointer /\ aligned 4 ra /\
    ALL (nonoverlapping (word_sub stackpointer (word 32),32))
        [(word pc,libmldsa_size);(word_add sig (word 2416),4)]
    ==> ?delta. !e h b mc mf mr.
    nonoverlapping (word_sub stackpointer (word 32),32) (h,1024) /\
    (over <=> 80 < val(b(80+row))) /\ (over \/ val(b(80+row)) < mld_hints_start 80 b row)
    ==> ensures riscv
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs) (rv32im_mldsa_multilevel_O2_image pc mc mf mr) /\
          read PC s = word(pc + mldsa44_sig_unpack_hints) /\ read RA s = ra /\ read SP s = stackpointer /\
          C_ARGUMENTS [h;sig;word row] s /\
          (!k. k<4 ==> read(memory :> bytes8(word_add sig (word(2416+k)))) s = b(80+k)) /\
          read events s = e)
     (\s. read PC s = ra /\ C_RETURN s = word 4294967295 /\
          C_RETURN s = mld_unpack_hints_ret 80 4 b row /\ read events s = APPEND delta e /\
          memaccess_inbounds delta [word_add sig (word 2416),4;word_sub stackpointer (word 32),32]
                                   [word_sub stackpointer (word 32),32])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),32)])`;;

let MLDSA_SIG_UNPACK_HINTS_44_COUNT_REJECT = assume_spec MLDSA_SIG_UNPACK_HINTS_44_COUNT_REJECT_STMT;;
