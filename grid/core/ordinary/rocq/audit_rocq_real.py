"""Record project trust-boundary checks and all library axiomatic declarations."""
import argparse
import hashlib
import json
import re
from pathlib import Path


def source_code(text):
    """Mask Rocq nested comments and quoted strings, preserving line numbers."""
    i, depth, string = 0, 0, False
    out = []
    while i < len(text):
        pair = text[i:i+2]
        if not string and pair == '(*':
            depth += 1
            out.append('  ')
            i += 2
        elif depth and pair == '*)':
            depth -= 1
            out.append('  ')
            i += 2
        elif not depth and string and pair == '""':
            out.append('  ')
            i += 2
        elif not depth and text[i] == '"':
            string = not string
            out.append(' ')
            i += 1
        else:
            out.append(text[i] if not (depth or string) or text[i] == '\n' else ' ')
            i += 1
    if depth or string:
        raise ValueError('Malformed source lexical delimiters')
    return ''.join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('package', type=Path)
    parser.add_argument('kernel_log', type=Path)
    parser.add_argument('report', type=Path)
    args = parser.parse_args()
    manifest = json.loads((args.package / 'proofs.json').read_text())
    risk = re.compile(r'\b(?:SProp|Admitted|admit|Axiom[s]?|Conjecture[s]?|Parameter[s]?|Hypotheses|'
                      r'abstract_no_check|exact_no_check|vm_cast_no_check|native_cast_no_check|'
                      r'bypass_check|UIP|proof_irrelevance|eq_rect_eq|ClassicalChoice)\b|'
                      r'\b(?:Set\s+Allow\s+StrictProp|Unset\s+(?:Guard Checking|Positivity Checking|Universe Checking)|'
                      r'Set\s+Typing\s+Flags|Set\s+Universe\s+Checking\s+Off)\b')
    primitive = re.compile(r'\b(?:Axiom[s]?|Parameter[s]?|Conjecture[s]?|Private\s+Inductive|Admitted)\b'
                           r'(?:\s+(?!\.)[^\s.({:]+)?')
    inventory = {}
    for name, expected in manifest.items():
        file = args.package / name
        if hashlib.sha256(file.read_bytes()).hexdigest() != expected:
            raise ValueError('Hash mismatch: ' + name)
        code = source_code(file.read_text())
        lines = code.splitlines()
        def hits(pattern):
            return [{'line': code.count('\n', 0, m.start()) + 1, 'match': m.group(),
                     'declaration_line': lines[code.count('\n', 0, m.start())].strip()}
                    for m in pattern.finditer(code)]
        inventory[name] = {'sha256': expected}
        if name.startswith('hott/'):
            inventory[name]['library_declarations'] = hits(primitive)
        else:
            inventory[name]['project_trust_findings'] = hits(risk)
    kernel = args.kernel_log.read_text()
    if 'Modules were successfully checked' not in kernel:
        raise ValueError('kernel log missing verification outcome')
    context = kernel.split('CONTEXT SUMMARY', 1)[1]
    axioms = re.findall(r'^    (HoTT\.\S+)$', context, re.M)
    result = dict(checked_sources=inventory, recursive_context_axioms=axioms, context=context,
                  caution='Lexical inventory complements type inspection, endpoint assumptions and recursive checking.')
    args.report.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    project = [k for k,v in inventory.items() if v.get('project_trust_findings')]
    print(f'{len(inventory)} hashed sources, {len(axioms)} whole-library context axioms; project findings: {project}')
    if project:
        raise SystemExit(1)


if __name__ == '__main__':
    main()
