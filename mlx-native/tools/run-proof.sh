#!/bin/bash
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

# Run a proof binary built by tools/build-proof.sh and check its output.
# Run it in mlx-native: the proof reads object files relative to it, and
# those of s2n-bignum through HOLLIGHT_LOAD_PATH.
#
# The standard output and standard error of the run go to the log
# <output path>.log while it runs. The run passes if the binary exits with
# status 0 and the log reports no error or exception, as s2n-bignum's
# tools/run-proof.sh checks; the log then becomes <output path>. Unlike
# s2n-bignum's script, which writes to <output path> directly, a failed
# run leaves no file at <output path>, so that make runs the proof again,
# and keeps its log at <output path>.log, which the script prints.

if [ "$#" -ne 2 ]; then
  echo "tools/run-proof.sh <.native file to run> <output log path>"
  exit 1
fi

export HOLLIGHT_LOAD_PATH="$(cd ../s2n-bignum && pwd)${HOLLIGHT_LOAD_PATH:+:${HOLLIGHT_LOAD_PATH}}"

native_path=$1
output_path=$2
log_path="${output_path}.log"

# A path without a slash would be looked up on the PATH
case "$native_path" in
  */*) ;;
  *) native_path="./$native_path" ;;
esac

rm -f "$output_path"

"$native_path" > "$log_path" 2>&1
status=$?

if [ $status -ne 0 ]; then
  echo "${native_path} exited with status ${status}; its log is ${log_path}"
  exit 1
fi

if grep -i "error:\|exception:" "$log_path"; then
  echo "${native_path} had error(s); its log is ${log_path}"
  exit 1
fi

mv "$log_path" "$output_path"
