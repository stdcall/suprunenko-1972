#import "numbering.typ": *
#let editorial-notes = sys.inputs.at("editorial-notes", default: "on") != "off"
#let source(n, printed: none) = context [#metadata((
  kind: "source",
  file-page: n,
  printed-page: printed,
  position: here().position(),
))]
#let number-text(body) = text(weight: "semibold", style: "normal", body)
#let reference-body(it) = context {
  let caption = it.supplement not in (auto, none, [])
  let target = str(it.target)
  let prefix = target.split(":").first()
  let record = if it.element != none { numbered-record(it.target) }
  let number = if record != none { record-number(record) }
  let pending = number == none
  let printed = if pending { "?" } else if prefix in ("ch", "sec", "bib") {
    if prefix == "ch" { numbering("I", number.first()) } else {
      str(number.last())
    }
  } else if number.first() == place-key(here()).at(1) {
    if prefix == "cor" { number.slice(1).map(str).join(".") } else {
      str(number.last())
    }
  } else { number.map(str).join(".") }
  let shown = if caption { it.supplement } else if prefix == "eq" {
    [(#number-text(printed))]
  } else { number-text(printed) }
  let destination = if pending { none } else if (
    it.element.func() == math.equation
  ) {
    it.element.location()
  } else { record.location() }
  metadata((
    kind: "cross-reference",
    target: target,
    resolved: not pending,
    printed: printed,
    position: here().position(),
    target-position: if not pending { destination.position() },
  ))
  if pending { shown } else { link(destination, shown) }
}
#let reference-rules(body) = {
  show ref: it => {
    let shown = reference-body(it)
    if it.supplement not in (auto, none, []) { shown } else { box(shown) }
  }
  body
}
#let idx(..path, target: none) = [#metadata((
  kind: "index-mark",
  path: path.pos(),
  target: target,
))<index-mark>]
#let page-locator(location, target, kind: "page-reference") = box(context {
  let printed = str(counter(page).at(location).first())
  metadata((
    kind: kind,
    target: target,
    resolved: true,
    printed: printed,
    description: printed,
    position: here().position(),
    target-position: location.position(),
  ))
  link(location, printed)
})
#let ed-note-counter = counter("editorial-note")
#let ed-note(body) = if editorial-notes {
  ed-note-counter.step()
  context {
    let mark = "*" + str(ed-note-counter.get().first()) + ")"
    footnote(numbering: _ => mark)[#body~— _Прим. ред._]
    counter(footnote).update(n => n - 1)
  }
}
#let group-name(name) = math.class("normal", math.upright(name))
#let GL = group-name("GL")
#let CL = group-name("CL")
#let CSL = group-name("CSL")
#let GF = group-name("GF")
#let SF = group-name("SF")
#let Aff = group-name("Aff")
#let SL = group-name("SL")
#let Sp = group-name("Sp")
#let PGL = group-name("PGL")
#let PSL = group-name("PSL")
#let Aut = math.op("Aut")
#let End = math.op("End")
#let Hom = math.op("Hom")
#let Ker = math.op("Ker")
#let Im = math.op("Im")
#let tr = math.op("tr")
#let diag = math.op("diag")
#let char = math.op("char")
#let rank = math.op("rank")
#let CC = math.bb("C")
#let RR = math.bb("R")
#let QQ = math.bb("Q")
#let ZZ = math.bb("Z")

#let card = math.op("card")

#let Wr = math.op("Wr")
