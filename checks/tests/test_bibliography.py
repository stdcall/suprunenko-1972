"""Bibliographic data must reach the compiled edition without a Typst edit."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

import fitz

ROOT = Path(__file__).resolve().parents[2]


class BibliographySource(unittest.TestCase):
    def test_record_changes_reach_pdf_text_and_doi(self):
        with tempfile.TemporaryDirectory(prefix='suprunenko-bib-') as tmp:
            root = Path(tmp)
            shutil.copytree(ROOT/'content', root/'content')
            shutil.copytree(ROOT/'assets/fonts', root/'assets/fonts')
            shutil.copy(ROOT/'editorial.bib', root/'editorial.bib')
            original = (ROOT/'references.bib').read_text()
            data = root/'references.bib'
            data.write_text(original)
            (root/'sample.typ').write_text(
                '#import "content/book-style.typ": book-style\n'
                '#import "content/bibliography.typ": *\n'
                '#show: book-style\n'
                '#bib-group("Burnside1905")\n'
                '#bib-item[#bib-description("Burnside1905")] '
                '<bib:Burnside1905>\n'
                '#bib-group("Novikov1968")\n'
                '#bib-item[#bib-description("Novikov1968")] '
                '<bib:Novikov1968>\n')

            def compile_pdf(name):
                result = subprocess.run([
                    'typst', 'compile', '--root', str(root),
                    '--ignore-system-fonts', '--font-path',
                    str(root/'assets/fonts'), str(root/'sample.typ'),
                    str(root/name)], text=True, capture_output=True)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stderr, '')
                with fitz.open(root/name) as pdf:
                    text = ' '.join(' '.join(p.get_text().split()) for p in pdf)
                    text = re.sub(r'\s*—\s*', '—', text)
                    links = {l['uri'] for p in pdf for l in p.get_links()
                             if 'uri' in l}
                return text, links

            before, old_links = compile_pdf('before.pdf')
            self.assertIn('On criteria for the finiteness', before)
            self.assertIn('435—440', before)
            self.assertIn('251—524', before)
            self.assertIn('https://doi.org/10.1112/plms/s2-3.1.435', old_links)

            def replace_field(text, key, field, value):
                pattern = r'(@\w+\{'+key+r',\n)(.*?)(\n\})'
                def replace_record(m):
                    body, count = re.subn(
                        r'(^\s*'+field+r'\s*=\s*\{).*?(\},?$)',
                        lambda f: f.group(1)+value+f.group(2),
                        m.group(2), count=1, flags=re.M)
                    self.assertEqual(count, 1)
                    return m.group(1)+body+m.group(3)
                text, count = re.subn(pattern, replace_record, text,
                                      count=1, flags=re.S)
                self.assertEqual(count, 1)
                return text

            changed = original
            for field, value in (
                ('title', 'Bibliography mutation probe'),
                ('author', 'Changedauthor, A.'),
                ('shortjournal', 'Journal mutation probe'),
                ('pages', '9001--9002'),
                ('doi', '10.1234/mutation-probe'),
            ):
                changed = replace_field(changed, 'Burnside1905', field, value)
            changed = replace_field(changed, 'Novikov1968', 'pages',
                                    '212--244, 3000--4000, 709--731')
            data.write_text(changed)
            after, new_links = compile_pdf('after.pdf')
            for value in ('Bibliography mutation probe', 'Changedauthor A.',
                          'Journal mutation probe', '9001—9002', '3000—4000'):
                self.assertIn(value, after)
            for value in ('On criteria for the finiteness', '435—440', '251—524'):
                self.assertNotIn(value, after)
            self.assertIn('https://doi.org/10.1234/mutation-probe', new_links)
            self.assertNotIn('https://doi.org/10.1112/plms/s2-3.1.435', new_links)

    def test_bibliography_contains_only_keys_and_structure(self):
        source = (ROOT/'content/80-bibliography.typ').read_text()
        key = r'[A-Za-z][A-Za-z0-9]*'
        entries, groups = 0, 0
        for line in source.splitlines():
            line = line.strip()
            if not line or line.startswith('#import') or line.startswith('#heading'):
                continue
            if re.fullmatch(r'#source\(\d+, printed: \d+\)', line):
                continue
            if re.fullmatch(r'#bib-group\("'+key+r'"\)', line):
                groups += 1
                continue
            self.assertRegex(line, r'^#bib-item\[#bib-description\("('+key+
                             r')"\)\] <bib:\1>$')
            entries += 1
        self.assertEqual(entries, 131)
        self.assertEqual(groups, 66)
