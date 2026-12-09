(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "riscv/proofs/base.ml";;

(* The shared proof tactics use the ABI name from the flag-bearing backends. *)
let MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI = MAYCHANGE_REGS_PERMITTED_BY_ABI;;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_row_dot_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_row_arithmetic_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_decode_hints_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_pack_row_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_sign.ml";;

let MLDSA_VERIFY_INTERNAL_44_ROW_STMT =
 `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc sp pk sig d row rho key zhat cphat hb.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mf /\ row<4 /\
    ALLPAIRS nonoverlapping [word_sub sp (word 48),48;word_add sp (word 32),2048;d,192]
      [word pc,libmldsa_size;pk,1312;word_add sig (word 2336),84;ea,el] /\
    nonoverlapping (d,192) (word_add sp (word 32),2048)
    ==> ?delta. !e mc mr.
    ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc mc (val(mf:int32)) mr) /\
           read PC s = word(pc+0xb334) /\ read SP s = sp /\ read S1 s = pk /\ read S2 s = sig /\
           read S4 s = word row /\ read S5 s = d /\ read S6 s = word 4 /\
           (!i. i<4096 ==> read(memory :> bytes32(word_add (word_add sp (word 0x820)) (word(4*i)))) s =
                           mld_polyvec_matrix_expand 4 rho i) /\
           (!i. i<1024 ==> read(memory :> bytes32(word_add (word_add sp (word 0x4c20)) (word(4*i)))) s = zhat i) /\
           (!i. i<256 ==> read(memory :> bytes32(word_add (word_add sp (word 0x4820)) (word(4*i)))) s = cphat i) /\
           (!j. j<1312 ==> read(memory :> bytes8(word_add pk (word j))) s = key j) /\
           (!i. i<84 ==> read(memory :> bytes8(word_add sig (word(2336+i)))) s = hb i) /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. let good = mld_unpack_hints_ret 80 4 hb row = word 0 in
           read PC s = word(pc+(if good then if row+1=4 then 0xb414 else 0xb334 else 0xb55c)) /\
           (good ==> read S4 s = word(row+1) /\ read S5 s = word_add d (word 192) /\
             (!i. i<192 ==> read(memory :> bytes8(word_add d (word i))) s =
                  mld_polyw1_pack_88
                    (mld_verify_w1 4 mld_poly_use_hint_88 rho zhat cphat key 80 hb row) i)) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta
             [word_sub sp (word 48),48;word_add sp (word 32),0x5ca0;d,192;
              pk,1312;word_add sig (word 2336),84;ea,el;word(pc + got_memset),4;word(pc + rodata_mld_zetas),1024]
             [word_sub sp (word 48),48;word_add sp (word 32),2048;d,192])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S4;S5] ,,
       MAYCHANGE [memory :> bytes(word_sub sp (word 48),48);
                  memory :> bytes(word_add sp (word 32),2048);memory :> bytes(d,192)])`;;

let MLDSA_VERIFY_INTERNAL_44_ROW = assume_spec MLDSA_VERIFY_INTERNAL_44_ROW_STMT;;
