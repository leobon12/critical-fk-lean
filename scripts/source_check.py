"""No axiom, no native evaluation and no `sorry` in the Lean files of this repository, and every import of its own files exists. Compiles nothing."""
import collections, re, sys
from pathlib import Path

root = Path(__file__).resolve().parent.parent
own = ['CriticalFK']
token = re.compile(r'''--[^\n]*|/-|"(?:\\.|[^"\\])*"|(?<![\w'])'(?:\\[^\n]+?|[^\\\n])\'''', re.S)
edge = re.compile(r'/-|-/')
bad = re.compile(r"(?<![\w'])(sorry|admit|sorryAx|axiom|native_decide|bv_decide|ofReduceBool|skipKernelTC|implemented_by|unsafe)(?![\w'])|\+\s*native\b")


def code(s):
    """the text without comments"""
    out, i = [], 0
    while m := token.search(s, i):
        out.append(s[i:m.start()])
        i = m.end()
        if m.group() == '/-':
            depth = 1
            while depth:
                n = edge.search(s, i)
                if not n:
                    sys.exit('a comment is not closed')
                depth += 1 if n.group() == '/-' else -1
                i = n.end()
            out.append(' ')
        elif not m.group().startswith('--'):
            out.append(m.group())
    return ''.join(out) + s[i:]


files = [p for p in sorted(root.rglob('*.lean')) if '.lake' not in p.parts and p.name != 'lakefile.lean']
errors = []
for p in files:
    text = code(p.read_text(encoding='utf-8'))
    name = p.relative_to(root)
    if name.name != 'Check.lean':
        found = [m.group() for m in bad.finditer(text)]
        if found:
            errors.append(f'{name}: {collections.Counter(found)}')
    for x in re.findall(r'^\s*import\s+(\S+)', text, re.M):
        if x.split('.')[0] in own and not (root / (x.replace('.', '/') + '.lean')).exists():
            errors.append(f'{name}: no file for {x}')
print(len(files), 'Lean files read,', len(errors), 'errors')
print('\n'.join(errors))
sys.exit(1 if errors or not files else 0)
