(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_attempt_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_loop_model_44_spec.ml";;

let rv32_mldsa44_iteration_data = new_definition
 `rv32_mldsa44_iteration_data pc sp sig mc mf rb ea el ev A s1hat s2hat t0hat seed mu s <=>
  ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) (val(mf:int32)) (val(rb:int32))) /\
  rv32_mldsa44_attempt_inputs sp sig A s1hat s2hat t0hat seed mu s /\ read(memory :> bytes(ea,el)) s=ev`;;

let MLDSA_SIGN44_DECISION_PRESERVES_STMT =
 `!pc sp sig mc mf rb ea el ev A s1hat s2hat t0hat seed mu s s'.
    rv32_mldsa44_retry_frame s s' ==>
    (rv32_mldsa44_iteration_data pc sp sig mc mf rb ea el ev A s1hat s2hat t0hat seed mu s' <=>
     rv32_mldsa44_iteration_data pc sp sig mc mf rb ea el ev A s1hat s2hat t0hat seed mu s) /\
    read(memory :> bytes(sig,2420)) s'=read(memory :> bytes(sig,2420)) s`;;

let MLDSA_SIGN44_DECISION_PRESERVES = assume_spec MLDSA_SIGN44_DECISION_PRESERVES_STMT;;

let MLDSA_SIGN44_HISTORY_SUFFIX_STMT =
 `!pc f (D:num->num#num#(num->int32)#(num->byte)) e i. rv32_mldsa44_loop_history pc f D e i=APPEND (rv32_mldsa44_loop_history pc f D [] i) e`;;

let MLDSA_SIGN44_HISTORY_SUFFIX = assume_spec MLDSA_SIGN44_HISTORY_SUFFIX_STMT;;

let MLDSA_SIGN44_DECISION_BOUNDS_STMT =
 `!pc i r rs ws. memaccess_inbounds (rv32_mldsa44_decision_events pc i r) rs ws`;;

let MLDSA_SIGN44_DECISION_BOUNDS = assume_spec MLDSA_SIGN44_DECISION_BOUNDS_STMT;;
