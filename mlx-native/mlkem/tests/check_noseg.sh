#!/bin/bash
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

# x86_64: check that no instruction of the given objects uses the segment
# register fs or gs (the only ones with a base in 64-bit mode), as the
# stack-protector code that compilers add does: the x86 model of the
# proofs has no segmentation.
#
# usage: check_noseg.sh OBJECT...
st=0; n=0
dis=$(mktemp) || exit 1
trap 'rm -f "$dis"' EXIT
for o in "$@"; do
  objdump -d -M intel --no-show-raw-insn "$o" > "$dis" || st=1
  n=$((n + $(grep -c -E '^ +[0-9a-f]+:' "$dis")))
  if sed -e 's/<[^>]*>//g' "$dis" | grep -E '^ +[0-9a-f]+:' |
     grep -E '(^|[^a-z0-9_])(fs|gs)([^a-z0-9_]|$)'; then
    echo "$o: uses fs or gs"; st=1
  fi
done
echo "$n instructions checked"
[ $n = 0 ] && { echo "no instruction found"; st=1; }
exit $st
