#!/usr/bin/env python3
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

# Check that the generated files of the builds are what their generators
# write now: for each build <family>/<arch>/<build> with a proofs.mk, that
# tools/native_proofs_mk.py writes that proofs.mk and, if the build has a
# link.ml, that tools/native_link.py writes it; the same for the proofs.mk
# of the kernels of a build of the ML-KEM API in assembly
# (mlkem/<arch>/asm/kernels). After a change to the proofs of a build (the
# files they load, a new proof file) or to the generators, both files must
# be regenerated, as the generators' headers say, link.ml first, as
# proofs.mk has the files that link.ml loads; this catches the cases where
# that was forgotten.
#
# usage: python3 tools/check-native-generated.py [ARCH...]
#        (in mlx-native; ARCH is arm, x86 or riscv, default all)
#
# Exits with status 1, after showing the first lines of each difference,
# if a file differs from what its generator writes, and also if it found
# no file to check (e.g. outside mlx-native). Exits with status 2 for an
# argument that is not an ARCH.

import difflib, os, subprocess, sys

ARCHES = ('arm', 'x86', 'riscv')
USAGE = ('usage: python3 tools/check-native-generated.py [ARCH...]\n'
         '       (in mlx-native; ARCH is arm, x86 or riscv, default all)')

def generated(tool, family, arch, build):
    r = subprocess.run([sys.executable, os.path.join('tools', tool),
                        family, arch, build], capture_output=True, text=True)
    if r.returncode != 0:
        return None, r.stderr.strip()
    return r.stdout, None

def builds(family, arch):
    fdir = os.path.join(family, arch)
    if not os.path.isdir(fdir):
        return []
    out = []
    for build in sorted(os.listdir(fdir)):
        for b in (build, os.path.join(build, 'kernels')):
            if os.path.isfile(os.path.join(fdir, b, 'proofs.mk')):
                out.append(b)
    return out

def main():
    args = sys.argv[1:]
    if args in (['-h'], ['--help']):
        print(USAGE)
        sys.exit(0)
    unknown = [a for a in args if a not in ARCHES]
    if unknown:
        print('check-native-generated.py: unknown argument %s' % unknown[0],
              file=sys.stderr)
        print(USAGE, file=sys.stderr)
        sys.exit(2)
    arches = args or list(ARCHES)
    bad = checked = 0
    for arch in arches:
        for family in ('mlkem', 'mldsa'):
            for build in builds(family, arch):
                bld = os.path.join(family, arch, build)
                for tool, path in (
                        ('native_link.py', os.path.join(bld, 'link.ml')),
                        ('native_proofs_mk.py', os.path.join(bld, 'proofs.mk'))):
                    if not os.path.isfile(path):
                        continue
                    checked += 1
                    out, err = generated(tool, family, arch, build)
                    if out is None:
                        print('%s: %s failed: %s' % (path, tool, err))
                        bad += 1
                        continue
                    old = open(path).read()
                    if out != old:
                        bad += 1
                        print('%s differs from what tools/%s writes;'
                              ' regenerate it with' % (path, tool))
                        print('  python3 tools/%s %s %s %s > %s'
                              % (tool, family, arch, build, path))
                        diff = list(difflib.unified_diff(
                            old.splitlines(), out.splitlines(),
                            'committed', 'generated', lineterm='', n=1))
                        for line in diff[:20]:
                            print('    ' + line)
                        if len(diff) > 20:
                            print('    ... (%d more lines)' % (len(diff) - 20))
    print('%d generated files checked, %d differ' % (checked, bad))
    if checked == 0:
        print('check-native-generated.py: no generated files found;'
              ' run it in mlx-native')
        sys.exit(1)
    sys.exit(1 if bad else 0)

if __name__ == '__main__':
    main()
