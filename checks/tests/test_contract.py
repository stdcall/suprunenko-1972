"""Regressions for the book's numbering, native references, and PDFs."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'scripts'))
from project import settings, editor_settings, tool_env
from build import normalize_outline_destinations, check_fonts
from pypdf import PdfReader, PdfWriter
from pypdf.generic import NullObject

PREFIX = '''#import "/content/book-style.typ": *
#import "/content/main-defs.typ": *
#import "/content/statements.typ": *
#import "/content/bibliography.typ": *
#show: book-style
'''


def evaluate(source):
    result = subprocess.run([
        'typst', 'eval', '--root', str(ROOT), '--in', '-',
        'query(metadata).map(it => it.value)', '--format', 'json'],
        input=PREFIX + source, capture_output=True, text=True,
        env=tool_env(ROOT), cwd=ROOT, check=True)
    return json.loads(result.stdout)


class Contract(unittest.TestCase):
    def test_editor_stage_agrees(self):
        self.assertIn('--input=stage=' + settings()['stage'],
                      editor_settings()['tinymist.typstExtraArgs'])

    def test_insertion_and_section_reset(self):
        source = '''= Первая
== Один
#theorem[Первый.] <th:first>
INSERT
#theorem[Второй.] <th:second>
#lemma[Лемма.] <lem:first>
#corollary[Следствие.] <cor:first>
$ x = 1 $ <eq:first>
@th:second, @cor:first, @eq:first
== Два
#theorem[Новый.] <th:third>
@th:second, @cor:first, @eq:first
= Вторая
== Три
=== Пункт
'''
        before = evaluate(source.replace('INSERT', ''))
        after = evaluate(source.replace('INSERT', '#theorem[Вставка.] <th:insert>'))
        refs = lambda rows: [r['printed'] for r in rows
                             if r.get('kind') == 'cross-reference']
        self.assertEqual(refs(before), ['2', '2.1', '1', '1.2', '1.2.1', '1.1'])
        self.assertEqual(refs(after), ['3', '3.1', '1', '1.3', '1.3.1', '1.1'])
        headings = [r['number'] for r in after if r.get('family') == 'heading']
        self.assertEqual(headings, [[1], [1], [2], [2], [3], [3, 1]])
        lemmas = [r['number'] for r in after if r.get('family') == 'lem']
        self.assertEqual(lemmas, [[1, 1]])

    def test_bibliography_author_reset(self):
        rows = evaluate('''#bib-author[Первый]
#bib-item[Один.] <bib:First1900>
#bib-item[Два.] <bib:First1901>
#bib-author[Второй]
#bib-item[Три.] <bib:Second1900>
@bib:First1901, @bib:Second1900
''')
        self.assertEqual([r['number'] for r in rows if r.get('family') == 'bib'],
                         [[1], [2], [1]])
        self.assertEqual([r['printed'] for r in rows
                          if r.get('kind') == 'cross-reference'], ['2', '1'])

    def test_corollary_to_explicit_lemma(self):
        rows = evaluate('''= Глава
== Один
#lemma[Лемма.] <lem:base>
#corollary(of: [@lem:base])[Первое.] <cor:first>
#corollary(of: [@lem:base])[Второе.] <cor:second>
#lemma[Другая.] <lem:next>
#corollary(of: [@lem:next])[Следствие.] <cor:third>
''')
        self.assertEqual([r['number'] for r in rows if r.get('family') == 'cor'],
                         [[1, 1, 1], [1, 1, 2], [1, 2, 1]])

    def test_lettered_parts_follow_their_base(self):
        rows = evaluate('''= Глава
== Один
#lemma(part: "а")[Первое.] <lem:first-a>
#lemma(part: "б", continuation: true)[Второе.] <lem:first-b>
#lemma[Следующее.] <lem:second>
#theorem(title: [Имя])[База.] <th:base>
#theorem[Позднейшее.] <th:next>
#theorem(part: "а", continuation-of: [@th:base])[Дополнение.] <th:base-a>
#theorem[Далее.] <th:last>
@lem:first-a, @lem:first-b, @lem:second, @th:base-a, @th:last
''')
        self.assertEqual([r['number'] for r in rows if r.get('family') == 'lem'],
                         [[1, '1а'], [1, '1б'], [1, 2]])
        self.assertEqual([r['number'] for r in rows if r.get('family') == 'th'],
                         [[1, 1], [1, 2], [1, '1а'], [1, 3]])
        self.assertEqual([r['printed'] for r in rows
                          if r.get('kind') == 'cross-reference'],
                         ['1а', '1б', '2', '1а', '3'])

    def test_index_uses_target_page_and_bibliography_includes_footnotes(self):
        rows = evaluate('''#import "/content/index.typ": subject-index
= Начало <ch:start>
Упоминание в сноске.
#footnote[В сноске @bib:First1900.]
#pagebreak()
#idx("Глава", target: <ch:start>)
Ещё @bib:First1900.
#pagebreak()
#bib-author[Первый]
#bib-item[Запись.] <bib:First1900>
#subject-index()
''')
        pages = [r for r in rows if r.get('kind') == 'page-reference']
        index = [r for r in pages if r['target'].startswith('index:')]
        back = [r for r in pages if r['target'].startswith('bibliography-backlink:')]
        self.assertEqual([r['printed'] for r in index], ['1'])
        self.assertEqual([r['target-position']['page'] for r in index], [1])
        self.assertEqual([r['printed'] for r in back], ['1', '2'])
        self.assertEqual([r['target-position']['page'] for r in back], [1, 2])

    def test_global_sections_in_body_toc_and_bookmarks(self):
        with tempfile.TemporaryDirectory(prefix='suprunenko-numbering-') as tmp:
            pdf = Path(tmp) / 'fixture.pdf'
            source = PREFIX + '''#outline(depth: 2)
= Первый
== Один
== Два
= Второй
== Три
'''
            subprocess.run(['typst', 'compile', '--root', str(ROOT), '-', str(pdf)],
                           input=source, text=True, capture_output=True,
                           env=tool_env(ROOT), check=True)
            reader = PdfReader(pdf)
            titles = [d.title for chapter in reader.outline if isinstance(chapter, list)
                      for d in chapter]
            self.assertEqual(titles, ['§ 1 Один', '§ 2 Два', '§ 3 Три'])
            text = '\n'.join(page.extract_text() for page in reader.pages)
            for title in titles:
                self.assertGreaterEqual(text.count(title), 2)

    def test_pdf_outline_fonts_and_preservation(self):
        with tempfile.TemporaryDirectory(prefix='suprunenko-contract-') as tmp:
            pdf = Path(tmp) / 'fixture.pdf'
            result = subprocess.run([
                'typst', 'compile', '--root', str(ROOT), '-', str(pdf)],
                input=PREFIX + '= Глава\n== Параграф\nРусский текст.\n',
                capture_output=True, text=True, env=tool_env(ROOT), check=True)
            self.assertNotIn('font', result.stderr)
            reader = PdfReader(pdf)
            writer = PdfWriter(pdf, incremental=True)
            normalize_outline_destinations(writer, reader, left=0, chapter_pages={0})
            output = Path(tmp) / 'normalized.pdf'
            writer.write(output)
            checked = PdfReader(output)
            def walk(items):
                for item in items:
                    if isinstance(item, list):
                        walk(item)
                    else:
                        self.assertEqual(str(item.dest_array[1]), '/XYZ')
                        self.assertEqual(float(item.dest_array[2]), 0)
                        self.assertIsInstance(item.dest_array[4], NullObject)
            walk(checked.outline)
            self.assertEqual(float(checked.outline[0].dest_array[3]), float(checked.pages[0].mediabox.top))
            self.assertEqual(float(checked.outline[1][0].dest_array[3]), float(reader.outline[1][0].dest_array[3]))
            self.assertLess(float(checked.outline[1][0].dest_array[3]), float(checked.pages[0].mediabox.top))
            self.assertEqual(reader.pages[0].get_contents().get_data(),
                             checked.pages[0].get_contents().get_data())
            check_fonts(output, 'fixture')

    def test_corrections_schema(self):
        entries = json.loads((ROOT / 'corrections.json').read_text())['entries']
        ids = set()
        for entry in entries:
            self.assertTrue({'id', 'printed_page', 'place', 'section', 'original',
                             'corrected', 'reason', 'verified_by'} <= entry.keys())
            self.assertNotIn(entry['id'], ids)
            ids.add(entry['id'])
