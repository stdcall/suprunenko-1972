#import "numbering.typ": *
#import "main-defs.typ": page-locator
#import "bibliography-data.typ": bibliography-data

#let bib-author(body) = {
  bibliography-author-counter.step()
  family-counter("bib").update(0)
  block(sticky: true, above: 1em, below: 0.4em, text(weight: "bold", body))
}

#let bib-group(key) = {
  let entry = bibliography-data.at(key)
  let authors = entry
    .author
    .split(" and ")
    .map(author => {
      let parts = author.split(", ")
      assert(parts.len() == 2, message: "Author must be family, initials")
      parts.join(" ")
    })
    .join(", ")
  if "nameaddon" in entry { authors += " (" + entry.nameaddon + ")" }
  bib-author(authors)
}

#let bib-description(key) = {
  let entry = bibliography-data.at(key)
  let template = entry.annotation
  let position = 0
  for token in template.matches(regex("\\{([A-Za-z]+)\\}")) {
    template.slice(position, token.start)
    let field = token.captures.first()
    let value = if field == "journal" {
      entry.at("shortjournal", default: entry.at("journaltitle", default: ""))
    } else { entry.at(field) }
    if field in ("pages", "number") { value = value.replace("--", "—") }
    if field == "location" { value = value.replace(" and ", " — ") }
    if field == "pages" {
      for (i, range) in value.split(",").enumerate() {
        if i > 0 { [, ] }
        box(range.trim())
      }
    } else { value }
    position = token.end
  }
  template.slice(position)
  if "doi" in entry { [ #link("https://doi.org/" + entry.doi)[DOI]] }
}

#let bib-item(body, doi: none) = {
  family-counter("bib").step()
  context {
    record("bib")
    let own-group = bibliography-author-counter.get().first()
    let own-number = family-counter("bib").get().first()
    let entry = block(above: 0.35em, below: 0.35em, {
      set par(first-line-indent: 0pt, hanging-indent: 1.4em)
      [#box[#family-counter("bib").get().first().] #body]
      if doi != none { [ #link("https://doi.org/" + doi)[DOI]] }
      context {
        let entry-refs = query(selector(ref).within(<bibliography-entry>)).map(
          it => it.location(),
        )
        let targets = query(ref).filter(it => {
          let r = numbered-record(it.target)
          (
            r != none
              and r.value.family == "bib"
              and r.value.group == own-group
              and r.value.number.first() == own-number
              and it.location() not in entry-refs
          )
        })
        let pages = targets.map(it => it.location().page()).dedup().sorted()
        if pages.len() > 0 {
          [ — ]
          for (i, p) in pages.enumerate() {
            if i > 0 { [, ] }
            let r = targets.find(it => it.location().page() == p)
            page-locator(r.location(), "bibliography-backlink:" + str(r.target))
          }
        }
      }
    })
    [#entry<bibliography-entry>]
  }
}
