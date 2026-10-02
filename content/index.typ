#import "main-defs.typ": page-locator

#let index-key(path) = {
  let key = lower(path.join(" ")).replace("ё", "е")
  key = key.replace(regex("\\s*\\([^)]*\\)"), "")
  if key.match(regex("^[a-zα-ω]")) != none { "я~" + key } else { key }
}
#let index-destination(mark) = {
  if mark.value.target == none { return mark.location() }
  let targets = query(mark.value.target)
  assert(targets.len() == 1, message: "Index target must exist exactly once")
  targets.first().location()
}
#let index-caption(path, previous) = {
  let shared = true
  let parts = ()
  for (i, part) in path.enumerate() {
    if (
      shared
        and previous != none
        and i < previous.len()
        and previous.at(i) == part
    ) {
      parts.push("—")
    } else {
      parts.push(part)
      shared = false
    }
  }
  parts.join(", ")
}
#let subject-index() = context {
  let marks = query(<index-mark>)
  let paths = marks.map(it => it.value.path).dedup().sorted(key: index-key)
  columns(2, gutter: 5mm, {
    set par(first-line-indent: 0pt, justify: false)
    let previous = none
    for path in paths {
      let targets = marks
        .filter(it => it.value.path == path)
        .map(index-destination)
        .sorted(key: it => it.position().page)
      let pages = targets.map(it => counter(page).at(it).first()).dedup()
      block(above: 0.2em, below: 0.2em, par(hanging-indent: 1.2em)[
        #index-caption(path, previous), #for (i, p) in pages.enumerate() {
          if i > 0 { [, ] }
          let target = targets.find(it => counter(page).at(it).first() == p)
          page-locator(target, "index:" + path.join(" / "))
        }
      ])
      previous = path
    }
  })
}
