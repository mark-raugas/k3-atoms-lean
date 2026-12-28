#!/usr/bin/env python3
"""Check the `v3:` paper references in Lean docstrings against the arXiv v3 source.

Every Lean declaration that corresponds to something printed in arXiv:2608.12191v3
carries, at the end of its docstring, a line such as

    v3: thm:selection, l. 712
    v3: l. 1520–1531
    v3: prop:prod-entry, l. 1801; eq:gap, l. 1790
    v3: beyond (cf. rem:legendre, l. 6330)

(a tag starts a line, or follows an opening parenthesis), where `N` in `<label>, l. N` is the line of `\\label{<label>}` in the v3 main.tex and
`l. N–M` is a span of that file containing an unlabelled claim.  `beyond` marks a Lean
result with no printed counterpart; its optional `cf.` references are checked like
ordinary ones.  The same syntax may be used inline in module docstrings.

A declaration docstring may also carry a paragraph starting `v3-note:` (up to the next
blank line or `v3:` line): a caveat on how the Lean statement relates to the tagged claim
(an input taken as a hypothesis, a weaker form, ...).  It is copied into the Caveat
column of the results map.  Within a map row, `*_wkb` declarations are listed first.

Usage:
    check_v3_refs.py MAIN_TEX [LEAN_ROOT ...] [--map OUT.md] [--quiet]

MAIN_TEX is the main.tex of the arXiv v3 source tarball of arXiv:2608.12191, as replaced on
2026-12-27/28, last replacement v3r5 (download "TeX source" from the arXiv abstract page of v3; SHA-256
ad511b62b562c3e3c7a4341d9312f3fff015d138153072fb994c818007dff80d; earlier uploads of v3 have
other line numbers or text).  LEAN_ROOT defaults to
K3Atoms (directories are searched recursively for *.lean; files may be given too).

Errors (exit status 1): unparseable tag; label missing, duplicated, or not on line N;
span outside the file, reversed, or blank.  Warnings: a declaration whose docstring
names a paper label but carries no `v3:` tag; a bare line reference ("l. 1069",
"line 5486") outside a tag; a span longer than 20 lines.
"""

import argparse
import os
import re
import sys
from collections import OrderedDict, defaultdict

LABEL_PREFIXES = ("thm", "prop", "lem", "eq", "conj", "conv", "ques", "rem", "def", "cor", "sec",
                  "subsec", "app", "tab", "fig", "ex")
LABEL_RE = r"(?:%s):[A-Za-z0-9:_.\-]*[A-Za-z0-9_]" % "|".join(LABEL_PREFIXES)
DASH = r"\s*(?:–|-|--)\s*"
ITEM_LAB = re.compile(r"`?(?P<label>%s)`?,\s*l\.\s*(?P<n>\d+)" % LABEL_RE)
ITEM_SPAN = re.compile(r"l\.\s*(?P<a>\d+)(?:%s(?P<b>\d+))?" % DASH)
TAG_START = re.compile(r"(?:^[ \t]*|\()v3:[ \t]*", re.M)
NOTE_RE = re.compile(r"^[ \t]*v3-note:[ \t]*(.*?)(?=\n[ \t]*\n|\n[ \t]*v3:|\Z)", re.M | re.S)
MENTION_RE = re.compile(r"(?<![A-Za-z0-9_])(%s)" % LABEL_RE)
BARE_LINE_RE = re.compile(r"(?<![A-Za-z])(?:l\.|ll\.|line|lines)\s*\d{3,4}\b")
DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe|nonrec)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class|inductive|instance|example|opaque|axiom)"
    r"(?:\s+([^\s:({\[]+))?")
MAX_SPAN = 20


class Tex:
    def __init__(self, path):
        with open(path, encoding="utf-8") as f:
            self.lines = f.read().split("\n")
        if self.lines and self.lines[-1] == "":
            self.lines.pop()
        self.labels = defaultdict(list)
        for i, line in enumerate(self.lines, 1):
            code = re.split(r"(?<!\\)%", line, maxsplit=1)[0]
            for m in re.finditer(r"\\label\{([^}]*)\}", code):
                self.labels[m.group(1)].append(i)
        self.sections = self._sections()

    def _sections(self):
        """(line, level, number, title) for \\section/\\subsection in line order."""
        out = []
        sec = sub = 0
        appendix = False
        text = "\n".join(self.lines)
        starts = [0]
        for line in self.lines:
            starts.append(starts[-1] + len(line) + 1)
        pat = re.compile(r"^[ \t]*\\(?:(appendix)\b|(section|subsection)(\*?)\{)", re.M)
        for m in pat.finditer(text):
            lineno = text.count("\n", 0, m.start()) + 1
            if m.group(1):
                appendix, sec = True, 0
                continue
            kind, star = m.group(2), m.group(3)
            depth, j = 1, m.end()
            while j < len(text) and depth:
                if text[j] == "{":
                    depth += 1
                elif text[j] == "}":
                    depth -= 1
                j += 1
            title = re.sub(r"\s+", " ", text[m.end():j - 1]).strip()
            if star:
                num = ""
            elif kind == "section":
                sec, sub = sec + 1, 0
                num = chr(ord("A") + sec - 1) if appendix else str(sec)
            else:
                sub += 1
                num = "%s.%d" % (chr(ord("A") + sec - 1) if appendix else str(sec), sub)
            out.append((lineno, 1 if kind == "section" else 2, num, title))
        return out

    def section_of(self, n):
        """The (section, subsection) entries enclosing line n."""
        s = ss = None
        for entry in self.sections:
            if entry[0] > n:
                break
            if entry[1] == 1:
                s, ss = entry, None
            else:
                ss = entry
        return s, ss


def lean_files(roots):
    for r in roots:
        if os.path.isfile(r):
            yield r
            continue
        for d, _, fs in os.walk(r):
            for f in sorted(fs):
                if f.endswith(".lean"):
                    yield os.path.join(d, f)


def parse_lean(path):
    """Yield (kind, decl_name or None, doc_text, doc_start_line) for each docstring.

    kind is 'module' for /-! -/ blocks and 'decl' for /-- -/ blocks; for 'decl' the
    name is that of the declaration following the docstring (qualified by the
    enclosing namespaces)."""
    with open(path, encoding="utf-8") as f:
        src = f.read()
    lines = src.split("\n")
    ns = []
    i = 0
    pending = None  # (doc, line)
    while i < len(lines):
        line = lines[i]
        s = line.strip()
        if s.startswith("/--") or s.startswith("/-!"):
            kind = "module" if s.startswith("/-!") else "decl"
            start = i
            buf = [line]
            while "-/" not in buf[-1][3 if len(buf) == 1 else 0:] and i + 1 < len(lines):
                i += 1
                buf.append(lines[i])
            doc = "\n".join(buf)
            if kind == "module":
                yield ("module", None, doc, start + 1)
            else:
                pending = (doc, start + 1)
                # the declaration may start on the same line as the closing -/
                tail = buf[-1].split("-/", 1)[1].strip()
                if tail:
                    m = DECL_RE.match(tail)
                    if m:
                        yield ("decl", qual(ns, m.group(2), m.group(1)), doc, start + 1)
                        pending = None
            i += 1
            continue
        m = re.match(r"^namespace\s+(\S+)", s)
        if m:
            ns.append(m.group(1))
        m = re.match(r"^end\s+(\S+)", s)
        if m and ns and ns[-1] == m.group(1):
            ns.pop()
        if pending is not None and s and not s.startswith("--"):
            m = DECL_RE.match(s)
            if m:
                yield ("decl", qual(ns, m.group(2), m.group(1)), pending[0], pending[1])
                pending = None
            elif not s.startswith("@["):
                # docstring on something we do not recognise (e.g. a field): skip
                pending = None
        i += 1


def qual(ns, name, kind):
    if not name:
        return "(%s)" % kind
    if name.startswith("_root_."):
        return name[len("_root_."):]
    return ".".join(ns + [name])


def parse_tags(doc):
    """Return (tags, errors, consumed_spans). A tag is a dict with keys
    'beyond' (bool) and 'items' (list of ('label', name, n) / ('span', a, b))."""
    tags, errors, spans = [], [], []
    for m in TAG_START.finditer(doc):
        pos = m.end()
        tag = {"beyond": False, "items": []}
        cf = False
        if doc.startswith("beyond", pos):
            tag["beyond"] = True
            pos += len("beyond")
            mm = re.match(r"\s*\(cf\.\s*", doc[pos:])
            if mm:
                cf = True
                pos += mm.end()
            else:
                tags.append(tag)
                spans.append((m.start(), pos))
                continue
        while True:
            mm = ITEM_LAB.match(doc, pos) or ITEM_SPAN.match(doc, pos)
            if not mm:
                errors.append("unparseable v3 tag: %r" % doc[m.start():m.start() + 70].split("\n")[0])
                break
            if "label" in mm.groupdict() and mm.groupdict().get("label"):
                tag["items"].append(("label", mm.group("label"), int(mm.group("n"))))
            else:
                a = int(mm.group("a"))
                b = int(mm.group("b")) if mm.group("b") else a
                tag["items"].append(("span", a, b))
            pos = mm.end()
            sep = re.match(r"[ \t]*;[ \t\n]*(?:--\s*)?", doc[pos:])
            if sep and (ITEM_LAB.match(doc, pos + sep.end()) or ITEM_SPAN.match(doc, pos + sep.end())):
                pos += sep.end()
                continue
            break
        if cf:
            mm = re.match(r"\s*\)", doc[pos:])
            if not mm:
                errors.append("v3 beyond tag: missing ')' after cf. references")
            else:
                pos += mm.end()
        tags.append(tag)
        spans.append((m.start(), pos))
    return tags, errors, spans


def check_item(tex, item):
    if item[0] == "label":
        _, lab, n = item
        where = tex.labels.get(lab, [])
        if not where:
            return "label %s not found in main.tex" % lab
        if len(where) > 1:
            return "label %s defined %d times (lines %s)" % (lab, len(where), where)
        if where[0] != n:
            return "label %s is on line %d, tag says %d" % (lab, where[0], n)
        return None
    _, a, b = item
    if a < 1 or b > len(tex.lines):
        return "span l. %d–%d outside main.tex (%d lines)" % (a, b, len(tex.lines))
    if b < a:
        return "span l. %d–%d is reversed" % (a, b)
    if not any(tex.lines[k - 1].strip() for k in range(a, b + 1)):
        return "span l. %d–%d is blank" % (a, b)
    return None


def item_key(item):
    if item[0] == "label":
        return (item[2], item[1], "%d" % item[2])
    _, a, b = item
    return (a, "l. %d–%d" % (a, b) if b != a else "l. %d" % a, "%d" % a if a == b else "%d–%d" % (a, b))


def md_escape(s):
    return s.replace("|", "\\|")


def short(decl):
    return decl[len("K3Atoms."):] if decl.startswith("K3Atoms.") else decl


def write_map(tex, rows, beyond_rows, out, notes=None):
    notes = notes or {}
    by_line = OrderedDict()
    for key, decl, mod in rows:
        by_line.setdefault(key, []).append((decl, mod))
    for key in by_line:
        by_line[key].sort(key=lambda e: 0 if e[0].endswith("_wkb") else 1)

    def caveat(decls):
        return "; ".join("`%s`: %s" % (short(d).split(".")[-1], notes[d]) for d in decls
                         if d in notes) or ""
    groups = OrderedDict()
    for key in sorted(by_line):
        s, ss = tex.section_of(key[0])
        groups.setdefault((s, ss), []).append(key)
    with open(out, "w", encoding="utf-8") as f:
        f.write("# K3Atoms ↔ arXiv:2608.12191v3: results map\n\n")
        f.write("Line numbers refer to `main.tex` of the arXiv **v3** source of arXiv:2608.12191 "
                "as replaced on 2026-12-27/28, last replacement v3r5 (the \"TeX source\" download of v3; `main.tex` "
                "SHA-256 `ad511b62b562c3e3c7a4341d9312f3fff015d138153072fb994c818007dff80d`; "
                "earlier uploads of v3 have other line numbers or text). Generated from the `v3:` tags in the Lean "
                "docstrings by `scripts/check_v3_refs.py MAIN_TEX --map %s`; do not edit by hand.\n\n"
                % (out if not os.path.isabs(out) else os.path.basename(out)))
        f.write("A label row gives the line of its `\\label`; a row `l. N–M` is an unlabelled span "
                "of text containing the claim. \"Beyond\" lists Lean results with no printed "
                "counterpart in v3, with the passage they relate to. The Caveat column copies the "
                "`v3-note:` of a declaration: how its statement relates to the tagged claim "
                "(inputs taken as hypotheses, weaker forms, what is not modelled). Rows without a "
                "caveat formalize the tagged claim as stated, in the setting described by the module "
                "docstring (an abstract model, or cited classical inputs taken as "
                "hypotheses).\n\n")
        ndecl = len({d for _, d, _ in rows} | {d for _, d, _ in beyond_rows})
        f.write("%d tagged declarations, %d paper references, %d beyond-the-paper tags.\n\n"
                % (ndecl, len(by_line), len(beyond_rows)))
        last_s = None
        for (s, ss), keys in groups.items():
            if s is not None and s != last_s:
                f.write("## %s%s\n\n" % ((s[2] + " ") if s[2] else "", s[3]))
                last_s = s
            elif s is None and last_s != "front":
                f.write("## Front matter\n\n")
                last_s = "front"
            if ss is not None:
                f.write("### %s%s\n\n" % ((ss[2] + " ") if ss[2] else "", ss[3]))
            f.write("| Reference | v3 line | Lean declaration(s) | Module | Caveat |\n"
                    "|---|---|---|---|---|\n")
            for key in keys:
                entries = by_line[key]
                decls = ", ".join("`%s`" % d for d, _ in entries)
                mods = ", ".join(OrderedDict((m, None) for _, m in entries))
                ref = "`%s`" % key[1] if not key[1].startswith("l.") else key[1]
                cav = caveat(OrderedDict((d, None) for d, _ in entries))
                f.write("| %s | %s | %s | %s | %s |\n" % (ref, key[2], md_escape(decls), mods,
                                                         md_escape(cav)))
            f.write("\n")
        if beyond_rows:
            f.write("## Beyond the paper\n\n| Lean declaration | Module | Related v3 passage | "
                    "Caveat |\n|---|---|---|---|\n")
            for cf, decl, mod in sorted(beyond_rows, key=lambda r: (r[2], r[1])):
                f.write("| `%s` | %s | %s | %s |\n" % (decl, mod, md_escape(cf) or "—",
                                                      md_escape(notes.get(decl, ""))))
            f.write("\n")


def module_name(path, roots):
    p = os.path.normpath(path)
    if p.endswith(".lean"):
        p = p[:-5]
    parts = p.split(os.sep)
    for k, part in enumerate(parts):
        if part and part[0].isupper():
            return ".".join(parts[k:])
    return ".".join(parts)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("main_tex")
    ap.add_argument("roots", nargs="*", default=["K3Atoms"])
    ap.add_argument("--map", metavar="OUT.md")
    ap.add_argument("--quiet", action="store_true", help="print errors only")
    args = ap.parse_args(argv)
    tex = Tex(args.main_tex)
    nerr = nwarn = 0
    rows, beyond_rows = [], []
    tagged = set()
    notes = {}

    def err(msg):
        nonlocal nerr
        nerr += 1
        print("error: " + msg)

    def warn(msg):
        nonlocal nwarn
        nwarn += 1
        if not args.quiet:
            print("warning: " + msg)

    files = list(lean_files(args.roots))
    for path in files:
        mod = module_name(path, args.roots)
        for kind, decl, doc, line in parse_lean(path):
            where = "%s:%d%s" % (path, line, (" (%s)" % decl) if decl else "")
            tags, errors, spans = parse_tags(doc)
            for m in NOTE_RE.finditer(doc):
                note = " ".join(m.group(1).split()).rstrip()
                if note.endswith("-/"):
                    note = note[:-2].rstrip()
                if kind != "decl":
                    warn("%s: v3-note outside a declaration docstring" % where)
                elif not note:
                    err("%s: empty v3-note" % where)
                else:
                    notes[decl] = (notes[decl] + " " + note) if decl in notes else note
                spans.append((m.start(), m.end()))
            spans.sort()
            for e in errors:
                err("%s: %s" % (where, e))
            for tag in tags:
                for item in tag["items"]:
                    e = check_item(tex, item)
                    if e:
                        err("%s: %s" % (where, e))
                if kind != "decl":
                    continue
                tagged.add(decl)
                if tag["beyond"]:
                    cf = "; ".join(("`%s`, l. %d" % (it[1], it[2])) if it[0] == "label"
                                   else item_key(it)[1] for it in tag["items"])
                    beyond_rows.append(("cf. " + cf if cf else "", decl, mod))
                else:
                    for item in tag["items"]:
                        rows.append((item_key(item), decl, mod))
                for item in tag["items"]:
                    if item[0] == "span" and item[2] - item[1] + 1 > MAX_SPAN:
                        warn("%s: span l. %d–%d longer than %d lines"
                             % (where, item[1], item[2], MAX_SPAN))
            # text outside tags
            rest, last = [], 0
            for a, b in spans:
                rest.append(doc[last:a])
                last = b
            rest.append(doc[last:])
            rest = "".join(rest)
            for m in BARE_LINE_RE.finditer(rest):
                warn("%s: bare line reference %r outside a v3 tag" % (where, m.group(0)))
            if kind == "decl" and not tags:
                labs = sorted(set(MENTION_RE.findall(rest)))
                labs = [l for l in labs if l in tex.labels]
                if labs:
                    warn("%s: docstring names %s but has no v3 tag" % (where, ", ".join(labs)))
    if args.map:
        write_map(tex, rows, beyond_rows, args.map, notes)
    for d in notes:
        if d not in tagged:
            warn("%s: v3-note on a declaration without a v3 tag" % d)
    print("%d files, %d tagged declarations (%d paper references, %d beyond, %d caveats): "
          "%d errors, %d warnings"
          % (len(files), len(tagged), len(rows), len(beyond_rows), len(notes), nerr, nwarn))
    return 1 if nerr else 0


if __name__ == "__main__":
    sys.exit(main())
