// Chapters, sections, and each statement family use independent counters.
#let section-counter = counter("section")
#let family-counter(family) = counter("numbered:" + family)
#let bibliography-author-counter = counter("bibliography-author")

// Cyrillic item numbering follows the Russian alphabet without ё.
#let cyrillic-item(number) = {
  let alphabet = "абвгдежзийклмнопрстуфхцчшщъыьэюя".clusters()
  assert(number > 0 and number <= alphabet.len())
  alphabet.at(number - 1) + ")"
}

#let place-key(location) = (
  counter(heading).at(location).at(0, default: 0),
  section-counter.at(location).first(),
  counter(heading).at(location).at(2, default: 0),
)
#let restart-counters(level) = {
  if level == 1 {
    context {
      let section = section-counter.get().first()
      counter(heading).update((..n) => (n.pos().first(), section, 0))
    }
  }
  if level == 2 {
    section-counter.step()
    for family in ("th", "lem", "prop", "cor", "eq", "exm", "def") {
      family-counter(family).update(0)
    }
  }
}
#let object-number(family, location) = {
  let key = place-key(location)
  if family == "bib" { return (family-counter(family).at(location).first(),) }
  if family == "cor" {
    return (
      key.at(1),
      family-counter("th").at(location).first(),
      family-counter("cor").at(location).first(),
    )
  }
  (key.at(1), family-counter(family).at(location).first())
}
#let record(family, number: none, level: none) = context [#metadata((
  kind: "numbered",
  family: family,
  level: level,
  group: if family == "bib" { bibliography-author-counter.get().first() },
  number: if number == none { object-number(family, here()) } else { number },
))<numbered>]
#let record-number(record) = record.value.number
#let numbered-record(target) = {
  if query(target).len() != 1 { return none }
  query(selector(<numbered>).within(target)).at(0, default: none)
}
