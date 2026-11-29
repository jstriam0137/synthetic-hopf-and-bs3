"""Inspect the actual sources named by a checked Agda dependency graph."""
import hashlib
import json
from pathlib import Path
import re


def visible_syntax(source):
    """Mask strings and nested comments; retain real compiler pragmas separately."""
    fragments, pragmas = [], []
    index = 0
    depth = 0
    while index < len(source):
        if not depth and source.startswith("{-#", index):
            end = source.index("#-}", index+3)+3
            pragmas.append(source[index:end])
        elif source.startswith("{-", index):
            depth += 1
            end = index+2
        elif depth and source.startswith("-}", index):
            depth -= 1
            end = index+2
        elif depth:
            end = index+1
        elif source.startswith("--", index):
            end = source.find("\n", index)
            if end < 0:
                end = len(source)
        elif source[index] == '"':
            end = index+1
            while end<len(source) and source[end] != '"':
                end += 2 if source[end] == "\\" else 1
            end += 1
        else:
            fragments.append(source[index])
            index += 1
            continue
        fragments.append(re.sub(r"[^\n]", " ", source[index:end]))
        index = end
    if depth:
        raise ValueError("Unterminated source comment")
    return "".join(fragments), pragmas


def audit_sources(run, inventory, primitives, output):
    excluded_options = {"--two-level", "--with-K", "--type-in-type", "--omega-in-omega",
                        "--no-positivity-check", "--no-termination-check", "--no-universe-check",
                        "--allow-unsolved-metas", "--rewriting"}
    excluded_pragmas = {"TERMINATING", "NON_TERMINATING", "NO_POSITIVITY_CHECK",
                        "NO_UNIVERSE_CHECK", "REWRITE"}
    markers = re.compile(r"\b(?:postulate|primitive|primTrustMe|SSet[ω₀-₉]*)\b|"
                         r"(?<![^\s({:;])(?:Agda\.Primitive\.)?Propω?(?=$|[\s(){}:;])|\{!")
    rows, issues = {}, []
    for name, expected in sorted(inventory.items()):
        layer = expected["layer"]
        rel = Path(*name.split(".")).with_suffix(".agda")
        if layer == "compiler":
            path = primitives/rel
        elif (run/"client"/rel).is_file():
            path = run/"client"/rel
        else:
            path = run/expected["source"]
        raw = path.read_bytes()
        digest = hashlib.sha256(raw).hexdigest()
        if digest != expected["sha256"]:
            raise ValueError("Unexpected source digest during transitive audit: "+name)
        code, pragmas = visible_syntax(raw.decode())
        options, builtins, heads = [], [], []
        for pragma in pragmas:
            words = pragma[3:-3].split()
            if not words:
                continue
            heads.append(words[0])
            if words[0] == "OPTIONS":
                options.extend(words[1:])
            elif words[0] == "BUILTIN":
                builtins.append(" ".join(words[1:]))
        occurrences = []
        reviewed = []
        for m in markers.finditer(code):
            line = code.count("\n",0,m.start())+1
            mark = {"line":line,"token":m[0]}
            fragment = code.splitlines()[line-1]
            if m[0]=="Prop" and re.fullmatch(r"\s*open import Cubical\.HITs\.PropositionalTruncation as Prop\s*",fragment):
                reviewed.append(dict(mark, meaning="Local name for the propositional truncation module"))
            elif (name=="Cubical.Core.Primitives" and digest=="504e5d844cc67c23f0ea6702ac94ec124e24c7721b2f00a4d8fef7e6dd16ec6d"
                  and m[0]=="SSet" and line in (30,120)):
                reviewed.append(dict(mark, meaning="Imported builtin sort for the pinned wrapper A [ φ ↦ u ] = Sub A φ u"))
            else:
                occurrences.append(mark)
        row = {"sha256":digest,"layer":layer,"options":options,"builtin_bindings":builtins,
               "markers":occurrences,"reviewed_occurrences":reviewed}
        if layer != "compiler":
            if (set(options)&excluded_options or set(heads)&excluded_pragmas or occurrences or builtins):
                issues.append(name)
        rows[name] = row
    output.write_text(json.dumps({"modules":rows,"unexpected_nonbuiltin_modules":issues,
        "scope":"Source inventory of the transitive compiler graph. The pinned type checker validates the terms."},
        ensure_ascii=False,indent=2)+"\n")
    return issues
