(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Load both ML-DSA specifications into one HOL Light session, from the      *)
(* repository root: the compiler-generated one (spec/fips204/generated,      *)
(* see core/compiler/README.md) and the handwritten one of                   *)
(* spec/fips204/fips204.ml with its properties. The generated file first     *)
(* checks that none of its variable names is a constant, so it is loaded     *)
(* first.                                                                    *)
(* ========================================================================= *)

loadt "spec/fips204/generated/core/compiler/fips_hol_prelude.ml";;
type_invention_error := true;;
loadt "spec/fips204/generated/fips204_generated.ml";;
loadt "spec/fips204/generated/core/compiler/fips204_obligations.ml";;
type_invention_error := false;;

needs "spec/fips204/fips204.ml";;
needs "spec/fips204/properties/fips204_properties.ml";;
needs "spec/fips204/properties/terminates.ml";;
