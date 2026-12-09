(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/relative.ml";;
needs "mlkem/lib/mlkem_native_fips203.ml";;
needs "riscv/proofs/base.ml";;
needs "lib/layout.ml";;

(* A centered-binomial coefficient is the difference of two populations
   of eta bits in little-endian bit order. The compiler groups eight
   coefficients into four bytes for eta=2, and four into three for eta=3. *)

let rv32_cbd_coeff = new_definition
 `rv32_cbd_coeff eta (b:num->byte) i =
    let bit_at = \j. bitval(bit (j MOD 8) (b(j DIV 8))) in
    word_sub (word(nsum {j | j < eta} (\j. bit_at(2*eta*i + j))))
             (word(nsum {j | j < eta} (\j. bit_at(2*eta*i + eta + j)))):int16`;;

let RV32_CBD_COEFF_SHIFT = prove
 (`!eta c n b i h. 2*eta*c = 8*n ==>
     rv32_cbd_coeff eta (\j. b(n*i+j)) h = rv32_cbd_coeff eta b (c*i+h)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[rv32_cbd_coeff; LET_DEF; LET_END_DEF] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MULT_ASSOC]) THEN
  ASM_REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_ASSOC] THEN
  ASM_SIMP_TAC[GSYM ADD_ASSOC; ARITH_RULE `(8*n)*i = 8*(n*i)`;
               DIV_MULT_ADD; MOD_MULT_ADD; ARITH_EQ]);;

let rv32_cbd_machine_stmt segment eta =
  let size = mk_small_numeral(64*eta) and entry=layout("mlkem_poly_cbd"^string_of_int eta) in
  vsubst [segment,`segment:byte list`;mk_small_numeral eta,`eta:num`;size,`nbytes:num`;mk_small_numeral entry,`entry:num`]
   `?trace. !e (r:int32) a b pc ra. aligned 2 r /\ aligned 4 ra /\
     ALL (nonoverlapping (r,512)) [word pc,libmlkem_size; a,nbytes]
     ==> ensures riscv
        (\s. aligned_bytes_loaded s (word(pc+load1)) (segment:byte list) /\
             read PC s = word(pc+entry) /\ C_ARGUMENTS [r;a] s /\ read RA s = ra /\
             (!j. j < nbytes ==> read(memory :> bytes8(word_add a (word j))) s = b j) /\
             read events s = e)
        (\s. read PC s = ra /\
             (!j. j < 256 ==> read(memory :> bytes16(word_add r (word(2*j)))) s = rv32_cbd_coeff eta b j) /\
             (?es. read events s = APPEND es e /\ es = trace r a pc ra /\
                   memaccess_inbounds es [a,nbytes] [r,512]))
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(r,512)])`;;
