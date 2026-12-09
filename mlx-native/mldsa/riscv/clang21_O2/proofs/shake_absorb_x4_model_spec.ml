(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "spec/fips202/properties/keccak_fips202.ml";;

needs "mldsa/model/mldsa_native_sampling.ml";;

(* At these lengths the entire seed and both pad bytes fit in one rate
   block. Express the two actual XORs in the sampler's message model. *)
let MLDSA_X4_SHORT_PADDED_MESSAGE_STMT =
 `!r len M. len+1<r /\ M<2 EXP (8*len) ==>
    mld_keccak_finalize r 31 (word M) len = mld_keccak_absorb_once r 31 len M`;;

let MLDSA_X4_SHORT_PADDED_MESSAGE = assume_spec MLDSA_X4_SHORT_PADDED_MESSAGE_STMT;;
