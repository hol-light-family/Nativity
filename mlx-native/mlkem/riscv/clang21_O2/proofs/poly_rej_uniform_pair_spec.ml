(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_entry_spec.ml";;
needs "mlkem/riscv/lib/rej_uniform_inline.ml";;

let RV32_REJ_SCALAR_EXEC = MLKEM_RANDOM_WRAPPER_EXEC "mlkem_poly_rej_uniform";;

let rv32_rej_loops =
  let indexed header first_branch last_branch eager ptrs count_reg output_reg
              modulus_reg limit_reg temps =
    {header;first_branch;last_branch;eager;addressing=ptrs;count_reg;
     output_reg;modulus_reg;limit_reg;temps} in
  let indexed_first h base mid high count out =
    indexed h (h+28) (h+72) false (Rej_index(base,mid,high)) count out
      `A2` `A1` [`A4`;`A5`;`A6`] in
  let immediate h skip refill count out =
    let from_reg,to_reg,modulus,limit,temps =
      if refill then `A3`,`A1`,`S9`,`S8`,[`A1`;`A2`;`A3`;`A4`]
      else `A5`,`A4`,`A2`,`A1`,[`A4`;`A5`;`A6`;`A7`] in
    indexed h (h+24) (h+64) false (Rej_immediate(skip,from_reg,to_reg))
      count out modulus limit temps in
  [indexed_first 0xb4ec `S5` `S3` `S2` `S4` `S1`;
   indexed 0xb58c 0xb5b0 0xb5d4 true (Rej_index(`S6`,`S3`,`S2`))
     `S4` `S1` `S7` `S5` [`A1`;`A2`;`A3`;`A4`];
   indexed_first 0xaf4c `S5` `T0` `A7` `S10` `S4`;
   immediate 0xafd4 512 false `S11` `S3`;
   immediate 0xb058 1024 false `S5` `S2`;
   immediate 0xb0dc 1536 false `S6` `S1`;
   indexed 0xb1e8 0xb204 0xb230 false (Rej_index(`A6`,`T0`,`A4`))
     `S10` `S4` `S9` `S8` [`A1`;`A2`;`A3`];
   immediate 0xb27c 512 true `S11` `A5`;
   immediate 0xb2f0 1024 true `S5` `S2`;
   immediate 0xb368 1536 true `S6` `S1`];;

let rv32_rej_pair_stmt = rv32_rej_pair_stmt_for `rv32im_mlkem_multilevel_O2_load1`;;
let RV32_REJ_PAIR_RULE = assuming_proofs (fun () -> RV32_REJ_PAIR_RULE_FOR `rv32im_mlkem_multilevel_O2_load1`);;

let RV32_REJ_PAIR_STEPS = map (fun l ->
  let exec = if l.header >= layout "mlkem_poly_rej_uniform" then
               RV32_REJ_SCALAR_EXEC else RV32_REJ_X4_EXEC in
  RV32_REJ_PAIR_RULE l exec) rv32_rej_loops;;
