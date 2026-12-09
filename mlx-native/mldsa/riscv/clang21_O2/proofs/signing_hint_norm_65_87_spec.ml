(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_hint_norm.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_norm_65_87_spec.ml";;

let mldsa_signing_larger_r0 =
 `!mc ea el ev. memcpy_full_contract mc ea el ev ==>
   !pc sp src d bad mf rb.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 src /\ aligned 4 d /\ aligned 4 mc /\
    PAIRWISE nonoverlapping [d,1024;word_add sp (word tmpoff),1024;word_sub sp (word 48),48] /\
    ALLPAIRS nonoverlapping [d,1024;word_add sp (word tmpoff),1024;word_sub sp (word 48),48]
                            [src,1024;word_add sp (word choff),1024;word pc,libmldsa_size;ea,el] ==>
    ?delta. !e row khat cphat w.
     (bad <=> ~(mld_poly_chknorm (mld_sign_r0 mld_poly_decompose_lo_32 w khat cphat row) (word bound) = word 0)) ==>
     ensures riscv
       (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc (val mc) mf rb) /\
            read PC s = word(pc+entry) /\ read SP s = sp /\ read srcreg s = src /\
            read dstreg s = d /\ read S5 s = word bound /\
            (!j. j<256 ==> read(memory :> bytes32(word_add d (word(4*j)))) s = mld_poly_decompose_lo_32 (mld_poly_of w row) j) /\
            (!j. j<256 ==> read(memory :> bytes32(word_add src (word(4*j)))) s = mld_poly_of khat row j) /\
            (!j. j<256 ==> read(memory :> bytes32(word_add (word_add sp (word choff)) (word(4*j)))) s = cphat j) /\
            read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
       (\s. read PC s = word(if bad then pc+reject else pc+nextpc) /\
            (!j. j<256 ==> read(memory :> bytes32(word_add (d) (word(4*j)))) s =
                              mld_sign_r0 mld_poly_decompose_lo_32 w khat cphat row j) /\
            read events s = APPEND delta e /\
            memaccess_inbounds delta [src,1024;word_add sp (word choff),1024;d,1024;word_add sp (word tmpoff),1024;
              word_sub sp (word 48),48;word(pc + rodata_mld_zetas),1024;word(pc + got_memcpy),4;ea,el]
              [d,1024;word_add sp (word tmpoff),1024;word_sub sp (word 48),48])
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(d,1024);memory :> bytes(word_add sp (word tmpoff),1024);memory :> bytes(word_sub sp (word 48),48)])`;;

let mldsa_signing_larger_ct0 =
 `!mc ea el ev. memcpy_full_contract mc ea el ev ==>
   !pc sp src bad mf rb.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 src /\ aligned 4 mc /\
    PAIRWISE nonoverlapping [word_add sp (word tmpoff),1024;word_sub sp (word 48),48] /\
    ALLPAIRS nonoverlapping [word_add sp (word tmpoff),1024;word_sub sp (word 48),48]
                            [src,1024;word_add sp (word choff),1024;word pc,libmldsa_size;ea,el] ==>
    ?delta. !e row khat cphat.
     (bad <=> ~(mld_poly_chknorm (mld_sign_ct0 khat cphat row) (word bound) = word 0)) ==>
     ensures riscv
       (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc (val mc) mf rb) /\
            read PC s = word(pc+entry) /\ read SP s = sp /\ read srcreg s = src /\ read S2 s = word 0x40000 /\
            (!j. j<256 ==> read(memory :> bytes32(word_add src (word(4*j)))) s = mld_poly_of khat row j) /\
            (!j. j<256 ==> read(memory :> bytes32(word_add (word_add sp (word choff)) (word(4*j)))) s = cphat j) /\
            read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
       (\s. read PC s = word(if bad then pc+reject else pc+nextpc) /\
            (!j. j<256 ==> read(memory :> bytes32(word_add (word_add sp (word tmpoff)) (word(4*j)))) s =
                              mld_sign_ct0 khat cphat row j) /\
            read events s = APPEND delta e /\
            memaccess_inbounds delta [src,1024;word_add sp (word choff),1024;word_add sp (word tmpoff),1024;
              word_sub sp (word 48),48;word(pc + rodata_mld_zetas),1024;word(pc + got_memcpy),4;ea,el]
              [word_add sp (word tmpoff),1024;word_sub sp (word 48),48])
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(word_add sp (word tmpoff),1024);memory :> bytes(word_sub sp (word 48),48)])`;;

let mldsa_signing_larger_hint_norm name low entry tmpoff choff src dst bound reject gate =
  let n=mk_small_numeral in
  let sites,next=if low then [24;56;76;100;112],136 else [24;56;76;96],128 in
  let at=vsubst[n entry,`entry:num`;n(entry+next),`nextpc:num`;n reject,`reject:num`;
    n tmpoff,`tmpoff:num`;n choff,`choff:num`;n bound,`bound:num`;
    src,`srcreg:(riscvstate,int32)component`;dst,`dstreg:(riscvstate,int32)component`] in
  let statement=at(if low then mldsa_signing_larger_r0 else mldsa_signing_larger_ct0) in
  mldsa_signing_hint_norm name low entry (map ((+) entry) sites) tmpoff choff
    `mld_poly_decompose_lo_32` statement gate;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_R0_AND_NORM_GATE  = assuming_proofs (fun () ->
  mldsa_signing_larger_hint_norm "sign_r0_row_65" true 0xeca4 0xe020 0xc120 `S10` `S9` 261692 0xee24
    MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_R0_NORM_GATE);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_CT0_AND_NORM_GATE  = assuming_proofs (fun () ->
  mldsa_signing_larger_hint_norm "sign_ct0_row_65" false 0xed2c 0xe020 0xc120 `S8` `S9` 261888 0xee24
    MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_CT0_NORM_GATE);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_R0_AND_NORM_GATE  = assuming_proofs (fun () ->
  mldsa_signing_larger_hint_norm "sign_r0_row_87" true 0x135c8 0x16920 0x14120 `S9` `S8` 261768 0x13748
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_R0_NORM_GATE);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_CT0_AND_NORM_GATE  = assuming_proofs (fun () ->
  mldsa_signing_larger_hint_norm "sign_ct0_row_87" false 0x13650 0x16920 0x14120 `S7` `S8` 261888 0x13748
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_CT0_NORM_GATE);;
