(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/invntt_butterfly_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_loop_spec.ml";;

needs "lib/riscv/event_bounds.ml";;

let rv32_mld_invntt_scale_events = new_definition
 `rv32_mld_invntt_scale_events (a:int32) pc i =
    [EventJump(word(pc+0x7128),word(if i + 1 < 256 then pc+0x70e4 else pc+0x712c),
               (i + 1 < 256));
     EventStore(word_add a (word(4 * i)),4);
     EventLoad(word_add a (word(4 * i)),4)]`;;

let RV32_MLD_INVNTT_SCALE_INBOUNDS_STMT =
 `!n a pc. n <= 256 ==>
      memaccess_inbounds (ENUMERATEL n (rv32_mld_invntt_scale_events a pc))
                         [a,1024] [a,1024]`;;

let RV32_MLD_INVNTT_SCALE_INBOUNDS = assume_spec RV32_MLD_INVNTT_SCALE_INBOUNDS_STMT;;

let RV32_MLD_INVNTT_SCALE_PRODUCT =
  let th = SPECL [`y:int32`;`word 41978:int32`] RV32_MLD_INV_FQMUL in
  CONV_RULE(DEPTH_CONV WORD_RED_CONV)
    (REWRITE_RULE[riscv_mulh;riscv_mulhu;LET_DEF;LET_END_DEF;mld_fqmul] th);;

let RV32_MLD_INVNTT_SCALE_STMT =
 `!e a x pc. aligned 4 a /\ nonoverlapping (a,1024) (word(pc + load1),load1_size)
    ==> ensures riscv
         (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
              read PC s = word(pc+0x70e4) /\ read A0 s = a /\
              read A4 s = word_add a (word 1024) /\ read A1 s = word 4294967295 /\
              read A3 s = word 58728449 /\ read A5 s = word 41978 /\ read A2 s = word 4286586879 /\
              (!j. j < 256 ==> read (memory :> bytes32(word_add a (word(4*j)))) s = x j) /\
              read events s = e)
         (\s. read PC s = word(pc+0x712c) /\
              (!j. j < 256 ==> read (memory :> bytes32(word_add a (word(4*j)))) s = mld_fqscale (x j)) /\
              read events s = APPEND (ENUMERATEL 256 (rv32_mld_invntt_scale_events a pc)) e)
         (MAYCHANGE [PC; A0; A6; A7; T0; T1; T2; T3] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(a,1024)])`;;

let RV32_MLD_INVNTT_SCALE = assume_spec RV32_MLD_INVNTT_SCALE_STMT;;
