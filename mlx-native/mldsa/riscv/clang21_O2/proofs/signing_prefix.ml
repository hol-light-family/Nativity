(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_libc_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_prefix.ml";;

(* Choose the trace after fixing only public arguments and before quantifying
   the context, digest and incoming event list. The three tables read by the
   helper are the jump offsets, relocated pointers and DER records. *)
let mldsa_prefix_full_statement entry jump_table pointer_table records =
  vsubst [mk_small_numeral entry,`entry:num`; mk_small_numeral jump_table,`jump_table:num`;
          mk_small_numeral pointer_table,`pointer_table:num`; mk_small_numeral records,`records:num`]
 `!mc ea el ev. memcpy_full_contract mc ea el ev ==>
   !prefix ph phlen ctx ctxlen h pc stackpointer ra.
     aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
     aligned 16 stackpointer /\ aligned 4 ra /\ aligned 4 mc /\
     ctxlen < 2 EXP 32 /\ phlen < 2 EXP 32 /\ h < 2 EXP 32 /\
     nonoverlapping (prefix,332) (word_sub stackpointer (word 32),32) /\
     ALLPAIRS nonoverlapping [prefix,332; word_sub stackpointer (word 32),32]
       [ph,phlen; ctx,ctxlen; word pc,libmldsa_size; ea,el]
     ==> ?delta. !e cl pl addr_memset addr_randombytes.
      LENGTH cl = ctxlen /\ LENGTH pl = phlen ==>
      ensures riscv
       (\s. ALL (\(a,bs). bytes_loaded s a bs)
              (rv32im_mldsa_multilevel_O2_image pc (val mc) addr_memset addr_randombytes) /\
            read PC s = word(pc + entry) /\ read SP s = stackpointer /\ read RA s = ra /\
            C_ARGUMENTS [prefix; ph; word phlen; ctx; word ctxlen; word h] s /\
            read (memory :> bytes(ea,el)) s = ev /\
            read (memory :> bytes(ctx,ctxlen)) s = num_of_bytelist cl /\
            read (memory :> bytes(ph,phlen)) s = num_of_bytelist pl /\ read events s = e)
       (\s. read PC s = ra /\
            (let n = mld_domain_separation_prefix_length h ctxlen phlen in
             C_RETURN s = word n /\
             (~(n = 0) ==> read (memory :> bytes(prefix,n)) s =
                          num_of_bytelist(mld_domain_separation_prefix h cl pl))) /\
            read events s = APPEND delta e /\
            memaccess_inbounds delta [prefix,332; ph,phlen; ctx,ctxlen;
              word_sub stackpointer (word 32),32; ea,el; word(pc + got_memcpy),4;
              word(pc+jump_table),52; word(pc+pointer_table),48; word(pc+records),192]
              [prefix,332; word_sub stackpointer (word 32),32])
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(prefix,332);
                   memory :> bytes(word_sub stackpointer (word 32),32)])`;;
