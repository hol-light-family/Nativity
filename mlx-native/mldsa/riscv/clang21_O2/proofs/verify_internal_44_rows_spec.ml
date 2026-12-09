(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_row_spec.ml";;

let MLDSA_VERIFY44_PACKED_ROW_STMT =
 `!f:num->num->int32. !r j. j<192 ==>
     mld_polyvec_pack 192 mld_polyw1_pack_88 (mld_polyvec f) (192*r+j) =
       mld_polyw1_pack_88 (f r) j`;;

let MLDSA_VERIFY44_PACKED_ROW = assume_spec MLDSA_VERIFY44_PACKED_ROW_STMT;;

let MLDSA_VERIFY_INTERNAL_44_ROWS_STMT =
 `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc sp pk sig rho key zhat cphat hb.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mf /\
    ALLPAIRS nonoverlapping [word_sub sp (word 48),48;word_add sp (word 32),0x5f80]
      [word pc,libmldsa_size;pk,1312;word_add sig (word 2336),84;ea,el]
    ==> ?delta. !e mc mr.
    ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc mc (val(mf:int32)) mr) /\
           read PC s = word(pc+0xb334) /\ read SP s = sp /\ read S1 s = pk /\ read S2 s = sig /\
           read S4 s = word 0 /\ read S5 s = word_add sp (word 0x5ca0) /\ read S6 s = word 4 /\
           (!i. i<4096 ==> read(memory :> bytes32(word_add (word_add sp (word 0x820)) (word(4*i)))) s =
                           mld_polyvec_matrix_expand 4 rho i) /\
           (!i. i<1024 ==> read(memory :> bytes32(word_add (word_add sp (word 0x4c20)) (word(4*i)))) s = zhat i) /\
           (!i. i<256 ==> read(memory :> bytes32(word_add (word_add sp (word 0x4820)) (word(4*i)))) s = cphat i) /\
           (!j. j<1312 ==> read(memory :> bytes8(word_add pk (word j))) s = key j) /\
           (!i. i<84 ==> read(memory :> bytes8(word_add sig (word(2336+i)))) s = hb i) /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. let good = !i. i<4 ==> mld_unpack_hints_ret 80 4 hb i = word 0 in
           read PC s = word(pc+(if good then 0xb414 else 0xb55c)) /\
           (good ==> !j. j<768 ==> read(memory :> bytes8(word_add sp (word(0x5ca0+j)))) s =
             mld_polyvec_pack 192 mld_polyw1_pack_88
               (mld_polyvec (mld_verify_w1 4 mld_poly_use_hint_88 rho zhat cphat key 80 hb)) j) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta
             [word_sub sp (word 48),48;word_add sp (word 32),0x5f80;
              pk,1312;word_add sig (word 2336),84;ea,el;word(pc + got_memset),4;word(pc + rodata_mld_zetas),1024]
             [word_sub sp (word 48),48;word_add sp (word 32),2048;word_add sp (word 0x5ca0),768])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S4;S5] ,,
       MAYCHANGE [memory :> bytes(word_sub sp (word 48),48);
                  memory :> bytes(word_add sp (word 32),2048);
                  memory :> bytes(word_add sp (word 0x5ca0),768)])`;;

let MLDSA_VERIFY_INTERNAL_44_ROWS = assume_spec MLDSA_VERIFY_INTERNAL_44_ROWS_STMT;;
