#!/usr/bin/env python3
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

# Check that the paths that the files of mlx-native name, mostly in
# comments and READMEs, are those of files that exist.
#
# The convention, as for the paths of `needs` and `loadt`: a path is
# relative to mlx-native (lib/arm/mlkem_native_image.ml); a file of
# s2n-bignum is named by its path in s2n-bignum (arm/proofs/base.ml), or
# as ../s2n-bignum/<path> when mlx-native has a file at the same path
# (../s2n-bignum/README.md); a README may also name a file relative to its
# own directory, and the repository as mlx-native/<path>.
#
# Not every token with a slash is a path here: there are paths in
# mlkem-native and mldsa-native, shell variables, and prose such as
# "input/output". So only the tokens that look like paths of this
# repository or of the proofs of s2n-bignum are checked:
#
#  - those that start with a directory of mlx-native: lib/, spec/,
#    tools/, mlkem/{arm,x86,lib,tests}/ or mldsa/{arm,x86,lib,model}/
#    (but not, e.g., mlkem/src/, which is a directory of mlkem-native),
#    or with mlx-native/ or ../s2n-bignum/;
#  - those that start with arm/proofs/ or x86/proofs/ of s2n-bignum.
#
# A token is a valid path if it exists relative to mlx-native, to
# ../s2n-bignum or to the directory of the file, also as the product of a
# source (X.o of X.S, X.native, X.correct and X.correct.log of X.ml, the
# .elf of a directory with an image.mk) or as the name of an .ml file
# without its extension. Tokens that continue with a variable, a pattern
# or a placeholder ($, %, <, {, [, ?, *) are not checked, and neither are
# the placeholders X_proof.ml, f_spec.ml and the like, and the paths in
# other repositories listed in ALLOW.
#
# usage: python3 tools/check-paths.py
#        (in mlx-native, with s2n-bignum at ../s2n-bignum)
#
# Exits with status 1, after listing each path that is not valid as
# file:line: path, if there is one, and with status 2 if it is not run in
# mlx-native or ../s2n-bignum is missing.

import os, re, subprocess, sys

TOKEN = re.compile(r'(?<![\w/.$<>*-])'
                   r'((?:\.\./|\./)*(?:[A-Za-z0-9_.-]+/)+[A-Za-z0-9_.-]*)')
URL = re.compile(r'[a-z]+://\S+')

CHECKED = re.compile(r'^(lib|spec|tools|mlkem/(arm|x86|lib|tests)|'
                     r'mldsa/(arm|x86|lib|model)|mlx-native|\.\./s2n-bignum|'
                     r'(arm|x86)/proofs)/')

# Files that are not text, or data; .gitignore, which names files that
# the builds and tests make; and this file, whose patterns are not paths.
SKIP = ('.json', '.rsp', '.svg', '.tsv', '.png', '.pdf', '.gitignore',
        'tools/check-paths.py')

# Paths in other repositories that CHECKED matches, as (file, token).
ALLOW = set()

# Placeholders: X_proof.ml, f_spec.ml.
PLACEHOLDER = re.compile(r'(^|/)([A-Z]|f)_(proof|spec)\.')

def candidates(tok):
    yield tok
    base, ext = os.path.splitext(tok)
    if tok.endswith('.correct.log'):
        yield tok[:-len('.correct.log')] + '.ml'
    elif ext in ('.o', '.obj'):
        yield base + '.S'
    elif ext in ('.native', '.correct'):
        yield base + '.ml'
    elif ext == '.elf':
        yield os.path.join(os.path.dirname(tok), 'image.mk')
    elif ext == '':
        yield tok + '.ml'

def valid(f, tok):
    if tok.startswith('mlx-native/'):
        tok = tok[len('mlx-native/'):]
    for c in candidates(tok):
        for base in ('.', '../s2n-bignum', os.path.dirname(f) or '.'):
            if os.path.exists(os.path.join(base, c)):
                return True
    return False

def main():
    if len(sys.argv) > 1:
        print('usage: python3 tools/check-paths.py\n'
              '       (in mlx-native, with s2n-bignum at ../s2n-bignum)',
              file=sys.stderr)
        return 2
    if not os.path.exists('tools/check-paths.py'):
        print('check-paths.py: run it in mlx-native', file=sys.stderr)
        return 2
    if not os.path.isdir('../s2n-bignum/arm/proofs'):
        print('check-paths.py: ../s2n-bignum is missing (git submodule '
              'update --init)', file=sys.stderr)
        return 2
    files = subprocess.run(['git', 'ls-files', '-z', '.'], capture_output=True,
                           text=True, check=True).stdout.split('\0')
    bad = 0
    n = 0
    for f in files:
        if not f or f.endswith(SKIP) or not os.path.isfile(f):
            continue
        try:
            text = open(f, encoding='utf-8').read()
        except UnicodeDecodeError:
            continue
        n += 1
        for i, line in enumerate(text.split('\n')):
            if '/' not in line:
                continue
            line = URL.sub(lambda m: ' ' * len(m.group(0)), line)
            for m in TOKEN.finditer(line):
                tok = m.group(1).rstrip('.')
                nxt = line[m.end(1):m.end(1) + 1]
                if nxt and nxt in '$%<{[?*':
                    continue
                if not CHECKED.match(tok) or PLACEHOLDER.search(tok):
                    continue
                if (f, tok) in ALLOW or valid(f, tok):
                    continue
                print('%s:%d: %s' % (f, i + 1, tok))
                bad += 1
    print('%d files checked, %d paths not found' % (n, bad), file=sys.stderr)
    return 1 if bad else 0

if __name__ == '__main__':
    sys.exit(main())
