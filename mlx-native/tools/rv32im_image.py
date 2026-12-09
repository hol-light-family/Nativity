#!/usr/bin/env python3
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
"""Transcribe a pinned binary-v2.1 RV32IM shared object for HOL Light.

From mlx-native, with ROOT containing mlkem/ and mldsa/ release trees:

  python3 tools/rv32im_image.py --root ROOT check
  python3 tools/rv32im_image.py --root ROOT function mlkem/multilevel/O2 mlkem_poly_tobytes
  python3 tools/rv32im_image.py --root ROOT layout mlkem/multilevel/O2 > layout.ml
  python3 tools/rv32im_image.py --root ROOT image mlkem/multilevel/O2 > image.ml

Place binaries/builds.json and the binaries/rv32im/ artifacts under their
family directories. ROOT/<family>-builds.json also works for the study
downloads. The adjacent rv32im-pins.json pins the release commit, manifest
and ELF digests. All commands check the input bytes before transcribing.

The layout installs offsets from the load bias, including named functions,
data, sections, load segments, GOT slots and PLT entries, via lib/layout.ml.
Use one build's layout per HOL session. The function output is standalone
and provides its ELF offset (st_value), byte size, LE instruction words and
checked byte-list definition. The image defines the initial bytes of each
PT_LOAD (including zero-fill), and a HOL function of the load bias and
resolved import addresses giving (int32 address, byte list) pairs after
RELA relocation. For example, libmlkem_align divides load_bias and
load_bias + libmlkem_size <= 2^32 are the bounds for placing an ML-KEM
image. Segment gaps have no contents. Segment flags describe PT_LOAD at
load time. The model supplies resolved imports directly at the GOT slots.
"""

import argparse
from collections import namedtuple
from hashlib import sha256
import json
from pathlib import Path
import re
import struct


Program = namedtuple("Program", "kind offset addr paddr filesz memsz flags align")
Section = namedtuple("Section", "name kind flags addr offset size link info align entsize")
Symbol = namedtuple("Symbol", "name addr size info other section")
Relocation = namedtuple("Relocation", "slot symbol addend")

PT_LOAD = 1
PF_X, PF_W = 1, 2
SHF_WRITE, SHF_ALLOC, SHF_EXECINSTR = 1, 2, 4
SHT_PROGBITS, SHT_RELA, SHT_NOBITS = 1, 4, 8
STT_OBJECT, STT_FUNC = 1, 2
R_RISCV_RELATIVE, R_RISCV_JUMP_SLOT = 3, 5


def require(ok, message):
    if not ok:
        raise ValueError(message)


def contains(start, length, addr, size):
    return start <= addr and addr + size <= start + length


def string_at(table, offset):
    return table[offset:table.index(b"\0", offset)].decode("ascii")


class Image:
    """The ELF subset used by the pins. All addresses here are ELF VAs."""

    def __init__(self, data, manifest):
        self.data = data
        (ident, kind, machine, version, _, phoff, shoff, flags, ehsize,
         phsize, phnum, shsize, shnum, shstrndx) = struct.unpack_from("<16sHH5I6H", data)
        require(ident[:7] == b"\x7fELF\x01\x01\x01" and
                (kind, machine, version, flags) == (3, 243, 1, 0),
                "expected little-endian ELF32 RISC-V ET_DYN with ILP32 flags")
        require((ehsize, phsize, shsize) == (52, 32, 40), "unexpected ELF header sizes")

        self.loads = self.read_loads(phoff, phsize, phnum)
        headers = [Section(*struct.unpack_from("<10I", data, shoff + i * shsize))
                   for i in range(shnum)]
        names = self.section_bytes(headers[shstrndx])
        self.sections = [s._replace(name=string_at(names, s.name)) for s in headers]
        self.named = {s.name: s for s in self.sections}
        self.check_sections()
        self.functions, self.objects = self.read_symbols()

        dynsym = self.named[".dynsym"]
        dyn = self.symbols(dynsym)
        imports = sorted(s.name for s in dyn if s.name and not s.section)
        self.exports = [s for s in dyn if s.section]
        for s in self.exports:
            require(self.functions.get(s.name) == s, f"dynamic symbol mismatch for {s.name}")
        self.relocs = self.read_relocations(dynsym, dyn)
        expected = manifest["dynamic_relocations"]
        jumps = [r for r in self.relocs if r.symbol is not None]
        require(imports == sorted(expected["undefined_symbols"]) == sorted(r.symbol for r in jumps)
                and len(self.relocs) == expected["count"]
                and len(self.relocs) - len(jumps) == expected.get("relative_count", 0)
                and len(self.exports) == manifest["dynamic_exports"],
                "ELF dynamic symbols or relocations disagree with builds.json")
        self.plt = self.plt_stubs(jumps)

    def read_loads(self, phoff, phsize, phnum):
        programs = (Program(*struct.unpack_from("<8I", self.data, phoff + i * phsize))
                    for i in range(phnum))
        loads = sorted((p for p in programs if p.kind == PT_LOAD), key=lambda p: p.addr)
        end = 0
        for p in loads:
            require(end <= p.addr and p.addr + p.memsz <= 2**32 and
                    p.filesz <= p.memsz and p.offset + p.filesz <= len(self.data),
                    "overlapping, wrapping or truncated PT_LOAD")
            require(p.align > 0 and p.align & (p.align - 1) == 0 and
                    (p.addr - p.offset) % p.align == 0, "invalid PT_LOAD alignment")
            end = p.addr + p.memsz
        require(loads and loads[0].addr == 0, "expected image at VA zero")
        return loads

    def check_sections(self):
        for s in self.sections:
            if s.flags & SHF_ALLOC:
                p = self.segment(s.addr, s.size)
                if s.kind != SHT_NOBITS:
                    require(s.offset == p.offset + s.addr - p.addr and
                            s.addr + s.size <= p.addr + p.filesz,
                            f"{s.name} disagrees with PT_LOAD file mapping")
                else:
                    require(s.addr >= p.addr + p.filesz, f"{s.name} overlaps file data")
                require(not s.flags & SHF_EXECINSTR or p.flags & PF_X, f"{s.name} lacks PF_X")
                require(not s.flags & SHF_WRITE or p.flags & PF_W, f"{s.name} lacks PF_W")
        for name in (".text", ".plt", ".rodata"):
            s = self.named[name]
            require(s.kind == SHT_PROGBITS and s.flags & SHF_ALLOC and
                    bool(s.flags & SHF_EXECINSTR) == (name != ".rodata"),
                    f"unexpected section type or flags for {name}")

    def read_symbols(self):
        functions = {}
        objects = {}
        for sym in self.symbols(self.named[".symtab"]):
            typ = sym.info & 15
            if not sym.section or typ not in (STT_FUNC, STT_OBJECT):
                continue
            s = self.sections[sym.section]
            require(s.flags & SHF_ALLOC and sym.size and
                    contains(s.addr, s.size, sym.addr, sym.size),
                    f"symbol outside allocated section: {sym.name}")
            if typ == STT_FUNC:
                require(s.name == ".text" and sym.addr % 4 == 0 and sym.size % 4 == 0,
                        f"unaligned or non-text function {sym.name}")
            table = functions if typ == STT_FUNC else objects
            require(sym.name not in table, f"ambiguous symbol {sym.name}")
            table[sym.name] = sym

        return functions, objects

    def read_relocations(self, dynsym, dyn):
        relocs = []
        for s in self.sections:
            if s.kind == SHT_RELA and s.flags & SHF_ALLOC:
                require(self.sections[s.link] == dynsym and s.entsize == 12,
                        f"unexpected relocation table {s.name}")
                for slot, info, addend in struct.iter_unpack("<IIi", self.section_bytes(s)):
                    require(slot % 4 == 0 and self.segment(slot, 4).flags & PF_W,
                            f"unaligned or read-only relocation slot {slot:#x}")
                    index, typ = info >> 8, info & 255
                    if typ == R_RISCV_RELATIVE and index == 0:
                        self.segment(addend, 1)  # the pinned tables point into the image
                        symbol = None
                    elif typ == R_RISCV_JUMP_SLOT and index and not dyn[index].section and addend == 0:
                        symbol = dyn[index].name
                    else:
                        raise ValueError(f"unsupported relocation at {slot:#x} (info {info:#x})")
                    relocs.append(Relocation(slot, symbol, addend))
        require(len({r.slot for r in relocs}) == len(relocs), "duplicate relocation")
        return sorted(relocs, key=lambda r: r.slot)

    def symbols(self, table):
        names = self.section_bytes(self.sections[table.link])
        require(table.entsize == 16, f"unexpected entry size for {table.name}")
        return [Symbol(string_at(names, name), *fields) for name, *fields in
                struct.iter_unpack("<IIIBBH", self.section_bytes(table))]

    def segment(self, addr, size):
        for p in self.loads:
            if contains(p.addr, p.memsz, addr, size):
                return p
        raise ValueError(f"no PT_LOAD covers [{addr:#x}, {addr + size:#x})")

    def section_bytes(self, s):
        return self.data[s.offset:s.offset + s.size]

    def load_bytes(self, p):
        return self.data[p.offset:p.offset + p.filesz] + bytes(p.memsz - p.filesz)

    def function_bytes(self, sym):
        p = self.segment(sym.addr, sym.size)
        offset = p.offset + sym.addr - p.addr
        return self.data[offset:offset + sym.size]

    def plt_stubs(self, jumps):
        # LLD's RV32 PLT has a 32-byte resolver and 16-byte stubs. Recover
        # the slot from auipc/lw, independently of the order in .rela.plt.
        s = self.named[".plt"]
        require(s.size == 32 + 16 * len(jumps), "unexpected RV32 PLT length")
        slots = {r.slot: r.symbol for r in jumps}
        stubs = {}
        for i in range(32, s.size, 16):
            pc = s.addr + i
            auipc, lw, jalr, nop = struct.unpack_from("<4I", self.data, s.offset + i)
            require(auipc & 0xfff == 0xe17 and lw & 0xfffff == 0xe2e03 and
                    (jalr, nop) == (0xe0367, 0x13), f"unexpected PLT stub at {pc:#x}")
            disp = (lw >> 20) - ((lw >> 31) << 12)
            slot = (pc + (auipc & 0xfffff000) + disp) % 2**32
            require(slot in slots, f"no matching JUMP_SLOT at {slot:#x}")
            stubs[slots.pop(slot)] = pc
        return stubs


def identifier(name):
    return re.sub(r"[^a-zA-Z0-9_]", "_", name)


def layout(im, family, prefix):
    objects = []
    values = [(f"lib{family}_size", max(p.addr + p.memsz for p in im.loads)),
              (f"lib{family}_align", max(p.align for p in im.loads))]
    for i, p in enumerate(im.loads):
        name = f"load{i}"
        objects.append((name, p.addr, p.memsz))
        for field in ("offset", "filesz", "flags", "align"):
            values.append((f"{name}_{field}", getattr(p, field)))
    for s in im.sections:
        if s.flags & SHF_ALLOC:
            objects.append(("section_" + identifier(s.name[1:]), s.addr, s.size))
    for sym in sorted(im.functions.values(), key=lambda s: s.addr):
        # The unprefixed ML-DSA sponge symbols share names with the
        # FIPS 202 model. Keep the code addresses distinct in HOL terms.
        name = identifier(sym.name)
        if name in ("keccak_absorb", "keccak_squeeze"):
            name = "elf_" + name
        objects.append((name, sym.addr, sym.size))
    for sym in sorted(im.objects.values(), key=lambda s: s.addr):
        section = im.sections[sym.section].name
        label = identifier(section.lstrip(".")) + "_" + identifier(sym.name)
        objects.append((label, sym.addr, sym.size))
    for r in im.relocs:
        if r.symbol:
            objects.append(("plt_" + r.symbol, im.plt[r.symbol], 16))
            values.append(("got_" + r.symbol, r.slot))

    keys = [k for k, _ in values]
    for k, _, _ in objects:
        keys.extend((k, k + "_size"))
    require(len(keys) == len(set(keys)), "ambiguous HOL layout name")
    lines = ['needs "lib/layout.ml";;', '', 'install_layout (layout_objects [']
    lines += [f'  "{name}", {va:#x}, {size:#x};' for name, va, size in objects]
    lines += [']);;', '', 'install_layout [']
    lines += [f'  "{name}", {value:#x};' for name, value in values]
    lines += ['];;', '', '(* R_RISCV_RELATIVE: slot VA, target VA. *)',
              f'let {prefix}_relative_relocations : (int * int) list = [']
    lines += [f'  {r.slot:#x}, {r.addend:#x};' for r in im.relocs if r.symbol is None]
    lines += ['];;']
    return "\n".join(lines)


def ml_bytes(data):
    # OCaml discards backslash-newline and its indentation inside a string.
    chunks = [''.join(f'\\x{b:02x}' for b in data[i:i + 24]) for i in range(0, len(data), 24)]
    return '(term_of_bytes (Bytes.of_string "' + '\\\n    '.join(chunks) + '"))'


def function(im, prefix, name):
    require(name in im.functions, f"no STT_FUNC named {name} in this build")
    sym = im.functions[name]
    data = im.function_bytes(sym)
    label = prefix + "_" + identifier(name)
    code = [word for word, in struct.iter_unpack("<I", data)]
    lines = ['needs "riscv/proofs/base.ml";;', '',
             f'let {label}_offset = {sym.addr:#x};;', f'let {label}_size = {sym.size:#x};;',
             f'let {label}_words = [']
    for i in range(0, len(code), 4):
        lines.append('  ' + ' '.join(f'{w:#010x};' for w in code[i:i + 4]))
    lines += ['];;', f'let {label}_mc = define_assert_word_list "{label}_mc"',
              '  ' + ml_bytes(data), f'  {label}_words;;']
    return "\n".join(lines)


def image(im, prefix):
    lines = ['needs "riscv/proofs/base.ml";;', '']
    segments = []
    for i, p in enumerate(im.loads):
        label = f"{prefix}_load{i}"
        lines += [f'(* PT_LOAD at {p.addr:#x}, {p.filesz:#x} file bytes, {p.memsz:#x} memory bytes. *)',
                  f'let {label} = define_word_list "{label}"',
                  '  ' + ml_bytes(im.load_bytes(p)) + ';;', '']
        parts = []
        pos = 0
        for r in im.relocs:
            if contains(p.addr, p.memsz, r.slot, 4):
                offset = r.slot - p.addr
                if offset > pos:
                    parts.append(f'SUB_LIST ({pos:#x},{offset - pos:#x}) {label}')
                address = f'addr_{r.symbol}' if r.symbol else f'(load_bias + {r.addend:#x})'
                parts.append(f'bytelist_of_num 4 {address}')
                pos = offset + 4
        if parts and pos < p.memsz:
            parts.append(f'SUB_LIST ({pos:#x},{p.memsz - pos:#x}) {label}')
        contents = 'ITLIST APPEND\n      [' + ';\n       '.join(parts) + '] []' if parts else label
        segments.append(f'    (word (load_bias + {p.addr:#x}):int32), {contents}')
    imports = sorted(im.plt)
    args = ' '.join('addr_' + name for name in imports)
    lines += [f'let {prefix}_image = new_definition',
              f' `{prefix}_image load_bias {args} =',
              '  [\n' + ';\n'.join(segments) + ']`;;']
    return "\n".join(lines)


def checked_input(root, pins, pin):
    family, variant = pin.split("/", 1)
    release = pins[family]
    path = f"binaries/rv32im/{variant}/lib{family}.so"
    digest = release["artifacts"][path]
    manifest = root / family / "binaries/builds.json"
    if not manifest.exists():
        manifest = root / (family + "-builds.json")
    raw = manifest.read_bytes()
    require(sha256(raw).hexdigest() == release["manifest_sha256"], f"{manifest}: SHA-256 mismatch")
    entries = json.loads(raw)["rv32im"]["artifacts"]
    keys = variant.split("/")
    if family == "mldsa" and keys[0] != "reduced-ram":
        keys.insert(0, "default")
    for key in keys:
        entries = entries[key]
    require(entries["path"] == path and entries["sha256"] == digest,
            f"{pin}: path or digest disagrees with pinned builds.json")
    data = (root / family / path).read_bytes()
    require(sha256(data).hexdigest() == digest and len(data) == entries["size_bytes"],
            f"{path}: SHA-256 or size mismatch")
    header = (f'(* Generated by rv32im_image.py from {release["repository"]} at\n'
              f'   {release["release_commit"]}, {path}\n   SHA-256 {digest} *)\n')
    return Image(data, entries), header


def main():
    pins = json.loads(Path(__file__).with_name("rv32im-pins.json").read_bytes())
    known = [family + "/" + str(Path(path).parent.relative_to("binaries/rv32im"))
             for family, release in pins.items() for path in release["artifacts"]]
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--root", type=Path, required=True, help="parent directory of the release trees")
    commands = parser.add_subparsers(dest="command", required=True)
    for cmd in ("function", "layout", "image", "check"):
        sub = commands.add_parser(cmd)
        if cmd == "check":
            sub.add_argument("pin", nargs="?", help="default: check all pins")
        else:
            sub.add_argument("pin", choices=known)
        if cmd == "function":
            sub.add_argument("symbol", help="exact ELF function name")
    args = parser.parse_args()
    for pin in [args.pin] if args.pin else known:
        try:
            require(pin in known, "unknown pin")
            im, header = checked_input(args.root, pins, pin)
            prefix = "rv32im_" + identifier(pin)
            family = pin.split("/")[0]
            if args.command == "function":
                out = function(im, prefix, args.symbol)
            elif args.command == "image":
                out = image(im, prefix)
            else:
                out = layout(im, family, prefix)
            if args.command == "check":
                print(f"{pin}: {len(im.loads)} loads, {len(im.functions)} functions, "
                      f"{len(im.exports)} exports, {len(im.relocs) - len(im.plt)} relative, "
                      f"{len(im.plt)} jump slots")
            else:
                print(header + "\n" + out)
        except (OSError, ValueError, KeyError, IndexError, struct.error) as exc:
            parser.exit(1, f"{pin}: {exc}\n")


if __name__ == "__main__":
    main()
