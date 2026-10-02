#import "numbering.typ": *
#import "main-defs.typ": page-locator
#let bib-author(body) = {
  family-counter("bib").update(0)
  block(sticky: true, above: 1em, below: 0.4em, text(weight: "bold", body))
}
#let bib-item(body, doi: none) = {
  family-counter("bib").step()
  context {
    record("bib")
    let own = here()
    block(above: 0.35em, below: 0.35em, {
      set par(first-line-indent: 0pt, hanging-indent: 1.4em)
      [#box[#family-counter("bib").get().first().] #body]
      if doi != none { [ #link("https://doi.org/" + doi)[DOI]] }
      context {
        let targets = query(ref).filter(it => {
          let r = numbered-record(it.target)
          (
            r != none
              and r.value.family == "bib"
              and r.location().position() == own.position()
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
  }
}
