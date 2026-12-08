#!/bin/bash
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

# Build one of the proofs here into a native binary, as s2n-bignum's
# tools/build-proof.sh does for s2n-bignum's proofs. Run it in mlx-native:
# the paths in the proofs are relative to it, and the s2n-bignum files
# (arm/proofs/base.ml, common/misc.ml, ...) are found in the copy of
# s2n-bignum in ../s2n-bignum through HOLLIGHT_LOAD_PATH, which HOL Light
# appends to its load_path. s2n-bignum's common/elf.ml looks up the object
# files that its proofs read in the same way.

if [ "$#" -ne 3 ]; then
  echo "tools/build-proof.sh <.ml file path> <hol.sh> <output .native path>"
  echo "Builds a HOL Light proof with the OCaml native compiler and puts the"
  echo "binary at <output .native path>. Run it in mlx-native."
  exit 1
fi

set -e

if [ ! -d ../s2n-bignum/common ] || [ ! -d tools ]; then
  echo "tools/build-proof.sh: run it in mlx-native, with s2n-bignum"
  echo "in ../s2n-bignum"
  exit 1
fi

ml_path=$1
hol_sh_cmd=$2
output_path=$3

export HOLLIGHT_DIR="$(dirname ${hol_sh_cmd})"
if [ ! -f "${HOLLIGHT_DIR}/hol_lib.cmxa" ]; then
  echo "hol_lib.cmxa does not exist in HOLLIGHT_DIR('${HOLLIGHT_DIR}')."
  echo "Did you compile HOL Light with HOLLIGHT_USE_MODULE set to 1?"
  exit 1
fi
export HOLLIGHT_LOAD_PATH="$(cd ../s2n-bignum && pwd)${HOLLIGHT_LOAD_PATH:+:${HOLLIGHT_LOAD_PATH}}"

# The temporary files of the build: the template, the inlined file and
# what ocamlopt makes of it (.cmx, .o, .cmi). Their directory is removed
# when the script exits, also after a failure.
tmp_dir="$(mktemp -d)"
trap 'rm -rf "${tmp_dir}"' EXIT

template_ml="${tmp_dir}/template.ml"
echo "Generating a template .ml that loads the file...: ${template_ml}"

# With HOL_PAR=1, the proof runs the computations that common/par.ml spawns
# on several OCaml 5 domains (S2N_PAR_DOMAINS at run time): the parallel
# backend common/par_domains.ml of s2n-bignum is loaded first, before any
# file makes state that proofs share. HOL_PAR=1 asserts that the HOL Light
# used meets the requirements stated there.
par_backend=""
if [ "${HOL_PAR:-0}" = "1" ]; then
  par_backend='loadt "common/par_domains.ml";;'
  echo "Parallel backend: common/par_domains.ml"
fi

(echo 'let s2n_bignum_build_proof_start_time = Unix.time();;'; \
 if [ -n "${par_backend}" ]; then echo "${par_backend}"; fi; \
 echo "loadt \"${ml_path}\";;"; \
 echo "check_axioms ();;") >> ${template_ml}

# Print the statements of the subroutine theorems that the file states, as
# s2n-bignum's tools/collect-specs.sh finds them
for spec in $( (grep 'let [A-Z_0-9]*_SUBROUTINE_CORRECT' "${ml_path}";
                grep 'let [A-Z_0-9]*_SUBROUTINE_SAFE' "${ml_path}") |
              cut -f2 -d' ' | LC_ALL=C sort); do
  echo "Printf.printf \"val ${spec} : thm = %s\n\" (string_of_thm ${spec});;"
done >> ${template_ml}

(echo 'let s2n_bignum_build_proof_end_time = Unix.time();;'; \
 echo 'Printf.printf "Running time: %f sec, Start unixtime: %f, End unixtime: %f\n" (s2n_bignum_build_proof_end_time -. s2n_bignum_build_proof_start_time) s2n_bignum_build_proof_start_time s2n_bignum_build_proof_end_time;;') >> ${template_ml}

if [ -d "${HOLLIGHT_DIR}/_opam" ]; then
  eval $(opam env --switch "${HOLLIGHT_DIR}/" --set-switch)
fi

inlined_prefix="${tmp_dir}/tmp"
inlined_ml="${inlined_prefix}.ml"
inlined_cmx="${inlined_prefix}.cmx"
ocaml ${HOLLIGHT_DIR}/inline_load.ml ${template_ml} ${inlined_ml}

# Give a large stack size.
OCAMLRUNPARAM=l=2000000000 \
ocamlopt.byte -pp "$(${hol_sh_cmd} -pp)" -I "${HOLLIGHT_DIR}" -I +unix -c \
    hol_lib.cmxa ${inlined_ml} -o ${inlined_cmx} -w -a
ocamlfind ocamlopt -package zarith,unix -linkpkg hol_lib.cmxa \
    -I "${HOLLIGHT_DIR}" ${inlined_cmx} \
    -o "${output_path}"
