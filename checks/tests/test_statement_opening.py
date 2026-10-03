"""Behavioral regression for statement opening geometry and native destinations."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
import fitz

ROOT = Path(__file__).resolve().parents[2]
PREFIX = '''#import "/content/book-style.typ": *
#import "/content/main-defs.typ": *
#import "/content/statements.typ": *
#import "/content/numbering.typ": *
#show: book-style
#set page(width: 260pt, height: 200pt, margin: 20pt, footer: none)
#set text(size: 10pt)
#set par(justify: false)
'''

def command(root, args, source):
    proc = subprocess.run(['typst', *args, '--root', str(root),
        '--font-path', 'assets/fonts', '--ignore-system-fonts'],
        cwd=root, input=source, text=True, capture_output=True)
    if proc.returncode:
        raise RuntimeError(proc.stderr)
    return proc.stdout

def fixture(fill, wide):
    numerator = 'text("FORMULA") + x^2' + (' + a^2 + b^2 + c^2 + d^2 + e^2 + f^2 + g^2 + h^2 + i^2 + j^2' if wide else '')
    return PREFIX + f'''#block(height: {fill}pt)[FILL]
#lemma[Пусть
  $ ({numerator}) / (1 + y^2) = z. $ <eq:opening-regression>
  Хвост утверждения.
] <lem:opening-regression>
#pagebreak()
#link(<lem:opening-regression>)[TARGET-LINK]
#context {{
  let target = query(<lem:opening-regression>).first()
  let formula = query(<eq:opening-regression>).first()
  let records = query(selector(<numbered>).within(<lem:opening-regression>))
  let record = records.filter(it => it.value.family == "lem").first()
  [#metadata((target: target.location().position(),
    record: record.location().position(), formula: formula.location().position(),
    count: records.filter(it => it.value.family == "lem").len(),
    number: record.value.number)) <opening-observation>]
}}
'''

def number(value):
    return float(str(value).removesuffix('pt'))

def verify(root, work, fill, wide):
    source = fixture(fill, wide)
    pdf = work / 'fixture.pdf'
    command(root, ['compile', '-', str(pdf)], source)
    obs = json.loads(command(root, ['query', '-', '<opening-observation>', '--field', 'value'], source))[0]
    with fitz.open(pdf) as doc:
        heads = [(n, r) for n, page in enumerate(doc) for r in page.search_for('Пусть')]
        formulas = [(n, r) for n, page in enumerate(doc) for r in page.search_for('FORMULA')]
        assert len(heads) == len(formulas) == 1, (heads, formulas)
        hp, hb = heads[0]; fp, fb = formulas[0]
        assert hp == fp, f'opening split: fill={fill}, wide={wide}, pages={hp}/{fp}'
        gap = fb.y0 - hb.y1
        assert gap >= 1, f'overlap/gap: fill={fill}, wide={wide}, gap={gap:.3f}pt'
        assert obs['count'] == 1 and obs['number'][-1] == 1, obs
        for key in ('target', 'record', 'formula'):
            assert obs[key]['page'] == hp + 1, (key, obs)
        for key in ('target', 'record'):
            y = number(obs[key]['y'])
            assert abs(y - hb.y0) < 15 and y < fb.y0, (key, y, hb, fb)
        links = [link for page in doc for link in page.get_links()
                 if link.get('kind') == fitz.LINK_GOTO]
        assert len(links) == 1, links
        assert links[0]['page'] == hp and abs(links[0]['to'].y - hb.y0) < 15, links
    return hp, gap

class StatementOpening(unittest.TestCase):
    def test_sticky_opening_geometry_and_native_destination(self):
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            results = [verify(ROOT, work, fill, wide)
                       for wide in (False, True) for fill in range(85, 141, 5)]
            self.assertTrue(any(page == 0 for page, _ in results))
            self.assertTrue(any(page > 0 for page, _ in results))

if __name__ == "__main__":
    unittest.main()
