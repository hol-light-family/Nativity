(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_image.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_loop_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_rounding.ml";;

(* The arithmetic shift and the logical shift reconstruct the signed
   comparison mask used by the architecture-neutral rounding model. *)
let MLDSA_SIGNING_CMASK_STMT =
 `!v:int32. word_or (word_ushr v 31) (word_shl (word_ishr v 31) 1) = mld_ct_cmask_neg v`;;

let MLDSA_SIGNING_CMASK = assume_spec MLDSA_SIGNING_CMASK_STMT;;

let MLDSA_SIGNING_DECOMPOSE_HI_STMT =
 `!v:int32. let f = word_ishr (word_add v (word 127)) 7 in
    let g = word_ishr (word_add (word_mul (word_add f (word 744)) (word 11275)) (word 8)) 24 in
    word_and g (word_not (mld_ct_cmask_neg (word_sub (word 43) g))) = mld_decompose_hi_88 v`;;

let MLDSA_SIGNING_DECOMPOSE_HI = assume_spec MLDSA_SIGNING_DECOMPOSE_HI_STMT;;

let MLDSA_SIGNING_DECOMPOSE_LO_STMT =
 `!v:int32. let h = mld_decompose_hi_88 v in let a = word_add (word_mul h (word 4294776832)) v in
    word_xor (word_and (word_xor (word_add a (word 4286586879)) a) (mld_ct_cmask_neg(word_sub (word 4190208) a))) a =
    mld_decompose_lo_88 v`;;

let MLDSA_SIGNING_DECOMPOSE_LO = assume_spec MLDSA_SIGNING_DECOMPOSE_LO_STMT;;

let mldsa_signing_decompose_iter = new_definition
 `mldsa_signing_decompose_iter (h:int32) a pc i =
   [EventJump(word(pc+0x7e98),word(if i+1<256 then pc+0x7e1c else pc+0x7e9c),(i+1<256));
    EventStore(word_add a (word(4*i)),4);EventStore(word_add a (word(4*i)),4);
    EventStore(word_add h (word(4*i)),4);EventStore(word_add h (word(4*i)),4);EventLoad(word_add a (word(4*i)),4)]`;;

let MLDSA_SIGNING_DECOMPOSE_BOUNDS_STMT =
 `!n h a pc. n<=256 ==> memaccess_inbounds (ENUMERATEL n (mldsa_signing_decompose_iter h a pc))
                                  [a,1024;h,1024] [a,1024;h,1024]`;;

let MLDSA_SIGNING_DECOMPOSE_BOUNDS = assume_spec MLDSA_SIGNING_DECOMPOSE_BOUNDS_STMT;;

let MLDSA_NATIVE_POLY_DECOMPOSE_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
 `?trace. !e h a x pc ra cp ms rb.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 4 h /\ aligned 4 a /\ aligned 4 ra /\
    PAIRWISE nonoverlapping [h,1024;a,1024;word pc,libmldsa_size] ==>
    ensures riscv
      (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
           read PC s = word(pc + mldsa44_poly_decompose) /\ read RA s = ra /\ C_ARGUMENTS [h;a] s /\
           (!i. i<256 ==> read(memory :> bytes32(word_add a (word(4*i)))) s = x i) /\ read events s = e)
      (\s. read PC s = ra /\
           (!i. i<256 ==> read(memory :> bytes32(word_add h (word(4*i)))) s = mld_poly_decompose_hi_88 x i) /\
           (!i. i<256 ==> read(memory :> bytes32(word_add a (word(4*i)))) s = mld_poly_decompose_lo_88 x i) /\
           read events s = APPEND (trace h a pc ra) e /\ memaccess_inbounds (trace h a pc ra) [a,1024;h,1024] [a,1024;h,1024])
      (MAYCHANGE [PC;A0;A1;A2;A3;A4;A5;A6;A7;T0;T1;T2;T3] ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(h,1024);memory :> bytes(a,1024)])`;;

let MLDSA_NATIVE_POLY_DECOMPOSE_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_POLY_DECOMPOSE_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
