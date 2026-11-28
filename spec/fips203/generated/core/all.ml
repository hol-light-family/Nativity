(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Load every equivalence proof in dependency order and check that each     *)
(* interface lemma is proved exactly as stated. Load from the repository    *)
(* root: loadt "spec/fips203/generated/core/all.ml";;                  *)
(* stubs.ml is deliberately not loaded.                                      *)
(* ========================================================================= *)

loadt "spec/fips203/generated/core/base.ml";;
loadt "spec/fips203/generated/core/interface.ml";;
loadt "spec/fips203/generated/core/foundation.ml";;
loadt "spec/fips203/generated/core/bytes.ml";;
loadt "spec/fips203/generated/core/rq.ml";;
loadt "spec/fips203/generated/core/ntt.ml";;
loadt "spec/fips203/generated/core/nttinv.ml";;
loadt "spec/fips203/generated/core/sample_ntt.ml";;
loadt "spec/fips203/generated/core/tq.ml";;
loadt "spec/fips203/generated/core/kpke.ml";;
loadt "spec/fips203/generated/core/mlkem.ml";;
loadt "spec/fips203/generated/core/final.ml";;
loadt "spec/fips203/generated/core/check.ml";;
