#!/bin/bash
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

# Run a proof binary built by tools/build-proof.sh, write its output to the
# log file, and fail if the log reports an error or an exception, as
# s2n-bignum's tools/run-proof.sh does. Run it in the repository root: the
# proof reads object files relative to it, and those of s2n-bignum through
# HOLLIGHT_LOAD_PATH.

if [ "$#" -ne 2 ]; then
  echo "tools/run-proof.sh <.native file to run> <output log path>"
  exit 1
fi

set -e

export HOLLIGHT_LOAD_PATH="$(pwd)/s2n-bignum${HOLLIGHT_LOAD_PATH:+:${HOLLIGHT_LOAD_PATH}}"

native_path=$1
output_path=$2

"./$native_path" 2>&1 > "$output_path"

set +e

grep -i "error:\|exception:" "$output_path"
if [ $? -eq 0 ]; then
  echo "${native_path} had error(s)"
  exit 1
fi
exit 0
