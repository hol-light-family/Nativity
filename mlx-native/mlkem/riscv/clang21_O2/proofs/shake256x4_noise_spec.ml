(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/random_wrapper.ml";;
needs "lib/riscv/mlkem_native_libc_full.ml";;
needs "mlkem/riscv/lib/dec_correct_spec.ml";;

(* All four PRF inputs have 33 bytes. The two lengths used by the
   released noise functions are 128 and 192. A 32-aligned SP keeps the
   1440-byte local frame aligned. The contract reserves another 352
   bytes below it for callees. The two arguments beyond A7 are RV32 words. *)
let MLKEM_NATIVE_SHAKE256X4_NOISE_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
 vsubst[mk_small_numeral(layout "mlkem_shake256x4"),`ENTRY:num`]
 `!mf mc ea el ev. memset_full_contract mf ea el ev /\ memcpy_full_contract mc ea el ev ==>
  ?f. !e (out:num->int32) (src:num->int32) (inp:num->byte list) n pc mr sp ra.
   let outputs = MAP (\j. out j,n) [0;1;2;3] in
   let inputs = MAP (\j. src j,33) [0;1;2;3] in
   let frame = word_sub sp (word 1792),1792 in
   aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32 /\
   aligned 32 sp /\ aligned 4 ra /\ aligned 4 mf /\ aligned 4 mc /\
   (n = 128 \/ n = 192) /\ (!j. j < 4 ==> LENGTH(inp j) = 33) /\
   PAIRWISE nonoverlapping (CONS frame outputs) /\
   ALLPAIRS nonoverlapping (CONS frame outputs) (APPEND inputs [word pc,libmlkem_size; ea,el; sp,8])
   ==> ensures riscv
      (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc (val mc) (val mf) mr) /\
           read PC s = word(pc+ENTRY) /\ read SP s = sp /\ read RA s = ra /\
           C_ARGUMENTS [out 0;out 1;out 2;out 3;word n;src 0;src 1;src 2] s /\
           read(memory :> bytes32 sp) s = src 3 /\
           read(memory :> bytes32(word_add sp (word 4))) s = word 33 /\
           (!j. j < 4 ==> read(memory :> bytes(src j,33)) s = num_of_bytelist(inp j)) /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = ra /\
           (!j. j < 4 ==> read(memory :> bytes(out j,n)) s =
                          num_of_bytelist(list_of_seq (shake256(inp j)) n)) /\
           (?es. read events s = APPEND es e /\ es = f (out 0) (out 1) (out 2) (out 3)
                   (src 0) (src 1) (src 2) (src 3) n pc sp ra /\
                 memaccess_inbounds es (APPEND inputs (APPEND outputs [frame;sp,8;ea,el;
                   word(pc+got_memset),4;word(pc+got_memcpy),4;word(pc+rodata_mlk_KeccakF_RoundConstants),192]))
                   (CONS frame outputs)))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(out 0,n);memory :> bytes(out 1,n);
          memory :> bytes(out 2,n);memory :> bytes(out 3,n);memory :> bytes frame])`;;

let MLKEM_NATIVE_SHAKE256X4_NOISE_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_SHAKE256X4_NOISE_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLKEM_NATIVE_SHAKE256X4_NOISE_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  dec_correct_stmt MLKEM_NATIVE_SHAKE256X4_NOISE_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLKEM_NATIVE_SHAKE256X4_NOISE_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_SHAKE256X4_NOISE_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* The safety-only callers supply the full memset contract for initialization
   and require only the safety contract for the four output copies. *)
let MLKEM_NATIVE_SHAKE256X4_NOISE_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  dec_safe_stmt MLKEM_NATIVE_SHAKE256X4_NOISE_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT
    ["inp"] (fun clauses -> [hd clauses;last clauses]);;

let MLKEM_NATIVE_SHAKE256X4_NOISE_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_SHAKE256X4_NOISE_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;
