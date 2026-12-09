(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_hint_norm.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_norm_44_spec.ml";;

(* The hint loop checks each low-bits row and c*t0 before adding them.
   Both branches preserve the row pointers in the callee-saved registers. *)
let mldsa_sign44_r0_statement =
 `!mc ea el ev. memcpy_full_contract mc ea el ev ==>
   !pc sp src d bad mf rb.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 src /\ aligned 4 d /\ aligned 4 mc /\
    PAIRWISE nonoverlapping [d,1024;word_add sp (word 0x8c20),1024;word_sub sp (word 48),48] /\
    ALLPAIRS nonoverlapping [d,1024;word_add sp (word 0x8c20),1024;word_sub sp (word 48),48]
                            [src,1024;word_add sp (word 0x7520),1024;word_add sp (word 28),4;word pc,libmldsa_size;ea,el] ==>
    ?delta. !e row khat cphat w.
     (bad <=> ~(mld_poly_chknorm (mld_sign_r0 mld_poly_decompose_lo_88 w khat cphat row) (word 95154) = word 0)) ==>
     ensures riscv
       (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc (val mc) mf rb) /\
            read PC s = word(pc+0xa768) /\ read SP s = sp /\ read S4 s = src /\
            read S11 s = d /\ read(memory :> bytes32(word_add sp (word 28))) s = word 95154 /\
            (!j. j<256 ==> read(memory :> bytes32(word_add d (word(4*j)))) s = mld_poly_decompose_lo_88 (mld_poly_of w row) j) /\
            (!j. j<256 ==> read(memory :> bytes32(word_add src (word(4*j)))) s = mld_poly_of khat row j) /\
            (!j. j<256 ==> read(memory :> bytes32(word_add (word_add sp (word 0x7520)) (word(4*j)))) s = cphat j) /\
            read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
       (\s. read PC s = word(if bad then pc+0xa8f0 else pc+0xa7f0) /\
            (!j. j<256 ==> read(memory :> bytes32(word_add (d) (word(4*j)))) s =
                              mld_sign_r0 mld_poly_decompose_lo_88 w khat cphat row j) /\
            read events s = APPEND delta e /\
            memaccess_inbounds delta [src,1024;word_add sp (word 0x7520),1024;word_add sp (word 28),4;d,1024;word_add sp (word 0x8c20),1024;
              word_sub sp (word 48),48;word(pc + rodata_mld_zetas),1024;word(pc + got_memcpy),4;ea,el]
              [d,1024;word_add sp (word 0x8c20),1024;word_sub sp (word 48),48])
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(d,1024);memory :> bytes(word_add sp (word 0x8c20),1024);memory :> bytes(word_sub sp (word 48),48)])`;;

let mldsa_sign44_ct0_statement =
 `!mc ea el ev. memcpy_full_contract mc ea el ev ==>
   !pc sp src bad mf rb.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 src /\ aligned 4 mc /\
    PAIRWISE nonoverlapping [word_add sp (word 0x8c20),1024;word_sub sp (word 48),48] /\
    ALLPAIRS nonoverlapping [word_add sp (word 0x8c20),1024;word_sub sp (word 48),48]
                            [src,1024;word_add sp (word 0x7520),1024;word pc,libmldsa_size;ea,el] ==>
    ?delta. !e row khat cphat.
     (bad <=> ~(mld_poly_chknorm (mld_sign_ct0 khat cphat row) (word 95232) = word 0)) ==>
     ensures riscv
       (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc (val mc) mf rb) /\
            read PC s = word(pc+0xa7f0) /\ read SP s = sp /\ read S10 s = src /\
            (!j. j<256 ==> read(memory :> bytes32(word_add src (word(4*j)))) s = mld_poly_of khat row j) /\
            (!j. j<256 ==> read(memory :> bytes32(word_add (word_add sp (word 0x7520)) (word(4*j)))) s = cphat j) /\
            read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
       (\s. read PC s = word(if bad then pc+0xa8f0 else pc+0xa874) /\
            (!j. j<256 ==> read(memory :> bytes32(word_add (word_add sp (word 0x8c20)) (word(4*j)))) s =
                              mld_sign_ct0 khat cphat row j) /\
            read events s = APPEND delta e /\
            memaccess_inbounds delta [src,1024;word_add sp (word 0x7520),1024;word_add sp (word 0x8c20),1024;
              word_sub sp (word 48),48;word(pc + rodata_mld_zetas),1024;word(pc + got_memcpy),4;ea,el]
              [word_add sp (word 0x8c20),1024;word_sub sp (word 48),48])
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(word_add sp (word 0x8c20),1024);memory :> bytes(word_sub sp (word 48),48)])`;;

let mldsa_sign44_hint_norm low statement gate =
  let entry,sites = if low then 0xa768,[0xa780;0xa7a0;0xa7b4;0xa7cc;0xa7d8]
                    else 0xa7f0,[0xa808;0xa828;0xa83c;0xa850] in
  mldsa_signing_hint_norm (if low then "sign_r0" else "sign_ct0") low entry sites
    0x8c20 0x7520 `mld_poly_decompose_lo_88` statement gate;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_R0_AND_NORM_GATE  = assuming_proofs (fun () ->
  mldsa_sign44_hint_norm true mldsa_sign44_r0_statement MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_R0_NORM_GATE);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_CT0_AND_NORM_GATE  = assuming_proofs (fun () ->
  mldsa_sign44_hint_norm false mldsa_sign44_ct0_statement MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_CT0_NORM_GATE);;
