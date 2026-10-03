#import "numbering.typ": *
#import "main-defs.typ": reference-rules
#import "statements.typ": numbered-display
#import "russian-typography.typ": russian-typography
#let book-fonts(body) = {
  set text(font: ("Libertinus Serif", "STIX Two Math"), lang: "ru")
  show math.equation: set text(font: "STIX Two Math")
  show "ⱼ": sub[j]
  body
}
#let formula-rules(body) = {
  show math.equation: it => {
    show ":": math.class("punctuation", ":")
    show "≥": sym.gt.eq.slant
    show "≤": sym.lt.eq.slant
    if it.block {
      layout(size => {
        let natural = measure(it).width
        if natural > size.width {
          scale(100% * (size.width / natural), reflow: true, it)
        } else { it }
      })
    } else { it }
  }
  set math.cases(gap: 0.6em)
  set math.mat(delim: "[")
  show math.mat: math.display
  body
}
#let heading-number(..n) = {
  let n = n.pos()
  if n.len() == 1 { numbering("I", n.first()) } else if n.len() == 2 {
    [§ #n.at(1)]
  } else { str(n.last()) + "." }
}
#let author-footnote-number(n) = context {
  let on-page = query(footnote).filter(it => {
    (
      it.numbering == author-footnote-number
        and it.location().page() == here().page()
    )
  })
  let first = on-page
    .map(it => counter(footnote).at(it.location()).first())
    .sorted()
    .first()
  "*" * (n - first + 1) + ")"
}
#let book-style(body) = {
  set page(
    width: 145mm,
    height: 215mm,
    margin: (x: 17mm, top: 18mm, bottom: 18mm),
    numbering: "1",
    footer: context align(center, counter(page).display()),
  )
  set text(size: 10.5pt)
  set par(
    justify: true,
    leading: 0.6em,
    spacing: 0.75em,
    first-line-indent: 1.25em,
  )
  set heading(numbering: heading-number)
  show link: set text(fill: black)
  show heading: it => {
    if it.level == 1 { pagebreak(weak: true) }
    if it.numbering != none {
      restart-counters(it.level)
      context {
        let key = place-key(here())
        record("heading", level: it.level, number: if it.level == 1 {
          (key.first(),)
        } else if it.level == 2 { (key.at(1),) } else {
          (key.at(1), key.last())
        })
      }
    }
    set par(first-line-indent: 0pt, justify: false)
    block(
      above: if it.level == 1 { 8mm } else { 1.2em },
      below: 0.65em,
      sticky: true,
      text(
        size: if it.level == 1 { 16pt } else { 11pt },
        weight: "bold",
        it,
      ),
    )
  }
  show outline.entry: set block(breakable: false)
  show math.equation.where(block: true): it => {
    if it.has("label") { numbered-display(it) } else { it }
  }
  set footnote(numbering: author-footnote-number)
  set table.cell(breakable: false)
  show: book-fonts
  show: formula-rules
  show: russian-typography
  show: reference-rules
  body
}
