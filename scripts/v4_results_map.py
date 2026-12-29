#!/usr/bin/env python3
"""Write the results map of K3Atoms against arXiv:2608.12191v4.

Usage:
    v4_results_map.py V4_MAIN_TEX [LEAN_ROOT ...] --v3 V3_MAIN_TEX --map OUT.md

V4_MAIN_TEX is the main.tex of the arXiv v4 source of arXiv:2608.12191 (download "TeX source"
from the arXiv abstract page of v4; SHA-256
c72c5951a735a668b86c02cea6dcc38a97d53c8a0e44146d87b007e1ae89c77f).  LEAN_ROOT defaults to
K3Atoms.

The Lean docstrings are anchored to v3 by `v3:` tags (see check_v3_refs.py, which checks them
against the v3 source).  This script reads the same docstrings and lists, under each section of
v4, every v4 label that a declaration is tied to:

* "statement": a label of a `v3:` tag that is also a label of v4 (the declaration formalizes
  the tagged claim, or a part of it, as in the v3 results map);
* "step": a label of v4 that a `v3: beyond (cf. ...)` tag, or the declaration docstring, cites
  (the declaration formalizes a step of the proof, or a related exact statement).

A `v3:` tag that is a span of lines of the v3 source (an unlabelled claim, `l. N–M`) is
carried to v4 by its text: if the same lines (up to surrounding whitespace) occur exactly once in
v4, the row gives the v4 lines; otherwise the claim is listed with its v3 lines at the end.
V3_MAIN_TEX is the v3 main.tex that check_v3_refs.py checks the tags against.

A module none of whose declarations is tied to a v4 label in this way, but whose module
docstring names v4 labels, is listed under those labels as a module row.

The Status column is "hypotheses" when the declaration takes cited results as hypotheses, and
"proved outright" otherwise.  A declaration counts as taking hypotheses when it carries a
`v3-note` caveat; when its docstring says it is conditional or takes hypotheses or inputs; when
its name lies in the namespace of a hypothesis structure (`...Data`, `...Hyp`, `...Input(s)`,
`...Model`, `...Asymp`, `...System`, ...); or when the paper's Formalization paragraph lists its
label among the results proved in an abstract model or conditionally.  Module docstrings give the
details.  Errors (exit status 1): a `v3:` tag that cannot be parsed.
"""

import argparse
import os
import re
import sys
from collections import OrderedDict, defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_v3_refs as C  # noqa: E402

LABEL_RE = re.compile(r"(?<![A-Za-z0-9_:])(%s)" % C.LABEL_RE)
HYP_WORDS = re.compile(r"hypothes|abstract model|taken as|as an? inputs?\b|as inputs\b|"
                       r"[Cc]onditional|enters? as|given as", re.I)
HYP_NS = re.compile(r"(Data|Hyp|Hyps|Input|Inputs|Model|Asymp|System|Setup|Hypotheses|"
                    r"Assumptions|Base|Core)$")


def formalization_kinds(tex):
    """label -> set of kinds ('outright', 'model', 'conditional', 'not') from the paper's
    Formalization paragraph(s) (\\subsection*{Formalization} up to the next \\subsection*)."""
    text = "\n".join(tex.lines)
    m = re.search(r"\\subsection\*\{Formalization\}", text)
    if not m:
        return {}
    end = text.find("\\subsection*", m.end())
    para = text[m.end():end if end > 0 else len(text)]
    markers = [(r"\\emph\{Proved outright:\}", "outright"),
               (r"\\emph\{Proved in an abstract model\}", "model"),
               (r"\\emph\{Conditional", "conditional"),
               (r"Further conditional results:", "conditional"),
               (r"Not\s+formalized in release", "not"),
               (r"The following checks are in modules", None),
               (r"remain unformalized", "not")]
    cuts = []
    for pat, kind in markers:
        for mm in re.finditer(pat, para):
            cuts.append((mm.start(), kind))
    cuts.sort()
    kinds = defaultdict(set)
    for k, (pos, kind) in enumerate(cuts):
        stop = cuts[k + 1][0] if k + 1 < len(cuts) else len(para)
        if kind is None:
            continue
        for lab in re.findall(r"\\(?:eq)?ref\{([^}]*)\}", para[pos:stop]):
            kinds[lab].add(kind)
    return kinds


def clean(title):
    """A LaTeX section title as plain text."""
    t = title
    for tex, uni in ((r"\'e", "é"), (r'\"u', "ü"), (r"\hb", "ħ"), (r"\alpha", "α"),
                     (r"\beta", "β")):
        t = t.replace(tex, uni)
    t = t.replace("---", "—").replace("--", "–").replace("~", " ")
    t = re.sub(r"\$([^$]*)\$", r"\1", t)
    return re.sub(r"\\[A-Za-z]+\s*", "", t).replace("{", "").replace("}", "")


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("main_tex")
    ap.add_argument("roots", nargs="*", default=["K3Atoms"])
    ap.add_argument("--v3", metavar="V3_MAIN_TEX", required=True)
    ap.add_argument("--map", metavar="OUT.md", required=True)
    args = ap.parse_args(argv)
    tex = C.Tex(args.main_tex)
    v4 = {lab: lines[0] for lab, lines in tex.labels.items() if len(lines) == 1}
    paper_kind = formalization_kinds(tex)
    v3lines = [l.strip() for l in C.Tex(args.v3).lines]
    v4lines = [l.strip() for l in tex.lines]
    first = defaultdict(list)
    for i, l in enumerate(v4lines):
        if l:
            first[l].append(i)

    def carry(a, b):
        """v4 (start, end) lines of the v3 lines a..b, or None."""
        seg = v3lines[a - 1:b]
        while seg and not seg[0]:
            seg, a = seg[1:], a + 1
        if not seg:
            return None
        hits = [p for p in first.get(seg[0], []) if v4lines[p:p + len(seg)] == seg]
        return (hits[0] + 1, hits[0] + len(seg)) if len(hits) == 1 else None

    rows = defaultdict(OrderedDict)   # label -> decl -> (relation, module)
    status = {}                       # decl -> 'proved outright' | 'hypotheses'
    notes = {}
    spans = []                        # (v3 span, decl, module): unlabelled claims
    module_labels = OrderedDict()     # module -> labels named in its module docstring
    module_has_rows = set()
    nerr = 0
    files = list(C.lean_files(args.roots))
    for path in files:
        mod = C.module_name(path, args.roots)
        for kind, decl, doc, line in C.parse_lean(path):
            if kind == "module":
                labs = module_labels.setdefault(mod, [])
                labs += [l for l in LABEL_RE.findall(doc) if l in v4 and l not in labs]
                continue
            tags, errors, tspans = C.parse_tags(doc)
            for e in errors:
                print("error: %s:%d (%s): %s" % (path, line, decl, e))
                nerr += 1
            note = " ".join(" ".join(m.group(1).split()) for m in C.NOTE_RE.finditer(doc))
            note = note[:-2].rstrip() if note.endswith("-/") else note
            if note:
                notes[decl] = note
            hyp = bool(note) or bool(HYP_WORDS.search(doc)) or \
                any(HYP_NS.search(part) for part in decl.split(".")[1:-1])
            stmt, step = [], []
            nspans = len(spans)
            for tag in tags:
                for it in tag["items"]:
                    if it[0] == "label" and it[1] in v4:
                        (step if tag["beyond"] else stmt).append(it[1])
                    elif it[0] == "span":
                        c = carry(it[1], it[2])
                        if c:
                            key = "l. %d–%d" % c if c[1] != c[0] else "l. %d" % c[0]
                            v4[key] = c[0]
                            (step if tag["beyond"] else stmt).append(key)
                        elif not tag["beyond"]:
                            spans.append(("l. %d–%d" % (it[1], it[2]) if it[2] != it[1]
                                          else "l. %d" % it[1], decl, mod))
            rest, last = [], 0
            for a, b in sorted(tspans):
                rest.append(doc[last:a])
                last = b
            rest.append(doc[last:])
            step += [l for l in LABEL_RE.findall("".join(rest)) if l in v4]
            for lab in stmt + step:
                if paper_kind.get(lab, set()) & {"model", "conditional"}:
                    hyp = True
            for lab in stmt:
                rows[lab][decl] = ("statement", mod)
            for lab in step:
                rows[lab].setdefault(decl, ("step", mod))
            if stmt or step or len(spans) > nspans:
                module_has_rows.add(mod)
                status[decl] = "hypotheses" if hyp else "proved outright"
    for mod, labs in module_labels.items():
        if mod in module_has_rows:
            continue
        for lab in labs:
            rows[lab]["(module %s)" % mod] = ("module", mod)

    def row_status(decls):
        st = OrderedDict()
        for d in decls:
            key = "see module docstring" if d.startswith("(module") else status[d]
            st.setdefault(key, []).append(d)
        if len(st) == 1:
            return next(iter(st))
        return "; ".join("%s: %s" % (k, ", ".join("`%s`" % C.short(d).split(".")[-1]
                                                  for d in v)) for k, v in st.items())

    groups = OrderedDict()
    for lab in sorted(rows, key=lambda l: v4[l]):
        s, ss = tex.section_of(v4[lab])
        groups.setdefault((s, ss), []).append(lab)
    with open(args.map, "w", encoding="utf-8") as f:
        f.write("# K3Atoms ↔ arXiv:2608.12191v4: results map\n\n")
        f.write("Labels and line numbers refer to `main.tex` of the arXiv **v4** source of "
                "arXiv:2608.12191 (SHA-256 "
                "`c72c5951a735a668b86c02cea6dcc38a97d53c8a0e44146d87b007e1ae89c77f`). Generated "
                "from the Lean docstrings by `scripts/v4_results_map.py MAIN_TEX --map %s`; do "
                "not edit by hand.\n\n" % os.path.basename(args.map))
        f.write("The docstrings are anchored to v3 by their `v3:` tags "
                "([V3-RESULTS-MAP.md](V3-RESULTS-MAP.md), checked by "
                "`scripts/check_v3_refs.py`); v4 keeps the v3 labels of the results it "
                "keeps. A row lists, for a label of v4 or a passage `l. N–M` of v4 (an unlabelled "
                "claim tagged in v3 by its lines, found verbatim in v4), the declarations tied "
                "to it: "
                "*statement* when a `v3:` tag names it (the declaration formalizes the "
                "claim, or the part of it described in its docstring), *step* when the "
                "declaration formalizes a step of the proof or a related exact statement (a "
                "`v3: beyond (cf. …)` tag, or the docstring, names the label), and *module* when "
                "only the module docstring names it.\n\n")
        f.write("**Status.** *proved outright*: from Mathlib and Tau Ceti alone. "
                "*hypotheses*: the declaration takes cited results as hypotheses (fields of a "
                "named hypothesis structure, or hypotheses of the theorem), as described in its "
                "docstring and module docstring. A declaration is listed as *hypotheses* when it "
                "carries a caveat, when its docstring says so, when it lies in the namespace of "
                "a hypothesis structure, or when the paper's Formalization paragraph lists the "
                "label among the results proved in an abstract model or conditionally. The "
                "Caveat column copies the `v3-note:` of the declarations.\n\n")
        nh = sum(1 for v in status.values() if v == "hypotheses")
        f.write("%d declarations (%d proved outright, %d with hypotheses), %d v4 references.\n\n"
                % (len(status), len(status) - nh, nh, len(rows)))
        last_s = None
        for (s, ss), labs in groups.items():
            if s is not None and s != last_s:
                f.write("## %s%s\n\n" % ((s[2] + " ") if s[2] else "", clean(s[3])))
                last_s = s
            elif s is None and last_s != "front":
                f.write("## Front matter\n\n")
                last_s = "front"
            if ss is not None:
                f.write("### %s%s\n\n" % ((ss[2] + " ") if ss[2] else "", clean(ss[3])))
            f.write("| v4 reference | v4 line | Relation | Lean declaration(s) | Module | Status | "
                    "Caveat |\n|---|---|---|---|---|---|---|\n")
            for lab in labs:
                by_rel = OrderedDict()
                for d, (rel, mod) in rows[lab].items():
                    by_rel.setdefault(rel, []).append((d, mod))
                for rel in ("statement", "step", "module"):
                    if rel not in by_rel:
                        continue
                    ents = by_rel[rel]
                    decls = ", ".join(("`%s`" % d) if not d.startswith("(module") else "all"
                                      for d, _ in ents)
                    mods = ", ".join(OrderedDict((m, None) for _, m in ents))
                    cav = "; ".join("`%s`: %s" % (C.short(d).split(".")[-1], notes[d])
                                    for d, _ in ents if d in notes)
                    f.write("| %s | %d | %s | %s | %s | %s | %s |\n"
                            % (lab if lab.startswith("l.") else "`%s`" % lab, v4[lab], rel, C.md_escape(decls), mods,
                               row_status([d for d, _ in ents]), C.md_escape(cav)))
            f.write("\n")
        if spans:
            f.write("## Unlabelled claims of v3 whose text changed in v4\n\n"
                    "Declarations whose `v3:` tag is a span of lines of the v3 source (an "
                    "unlabelled claim) that does not occur verbatim in v4; see "
                    "[V3-RESULTS-MAP.md](V3-RESULTS-MAP.md) for the passage.\n\n| v3 span | Lean declaration | Module | Status | Caveat |\n"
                    "|---|---|---|---|---|\n")
            for sp, d, mod in sorted(spans, key=lambda r: (r[2], r[1], r[0])):
                f.write("| %s | `%s` | %s | %s | %s |\n"
                        % (sp, d, mod, status.get(d, "proved outright"),
                           C.md_escape(notes.get(d, ""))))
            f.write("\n")
    nh = sum(1 for v in status.values() if v == "hypotheses")
    print("%d files: %d declarations tied to %d v4 references (%d proved outright, %d with "
          "hypotheses), %d v3 spans not found in v4, %d errors"
          % (len(files), len(status), len(rows), len(status) - nh, nh, len(spans), nerr))
    return 1 if nerr else 0


if __name__ == "__main__":
    sys.exit(main())
