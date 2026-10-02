#import "numbering.typ": *
#let with-qed(body) = {
  if body.func() == [].func() and not body.has("label") {
    let children = body.children
    let end = children.len()
    while (
      end > 0
        and children.at(end - 1).func()
          in (
            [ ].func(),
            parbreak,
            metadata,
          )
    ) { end -= 1 }
    if end > 0 {
      return (
        children.slice(0, end - 1).join()
          + with-qed(children.at(end - 1))
          + children.slice(end).join()
      )
    }
  } else if body.func() == math.equation and body.block {
    let fields = body.fields()
    let inner = fields.remove("body")
    let name = fields.remove("label", default: none)
    let result = math.equation(..fields, [#inner $quad square.filled$])
    return if name == none { result } else { [#result#name] }
  } else if body.func() == block {
    let fields = body.fields()
    let inner = fields.remove("body")
    let name = fields.remove("label", default: none)
    let result = block(..fields, with-qed(inner))
    return if name == none { result } else { [#result#name] }
  } else if body.func() in (enum, list) and body.children.len() > 0 {
    let fields = body.fields()
    let children = fields.remove("children")
    let name = fields.remove("label", default: none)
    let last = children.pop()
    let item = if body.func() == enum {
      if last.has("number") {
        enum.item(last.number, with-qed(last.body))
      } else { enum.item(with-qed(last.body)) }
    } else { list.item(with-qed(last.body)) }
    children.push(item)
    let result = body.func()(..fields, ..children)
    return if name == none { result } else { [#result#name] }
  }
  [#body~#box($square.filled$)]
}


#let cor-base = state("cor-base", none)
#let references-in(it) = {
  if it.func() == ref { (it.target,) } else if it.has("children") {
    it.children.map(references-in).flatten()
  } else if it.has("body") { references-in(it.body) } else { () }
}
#let statement-space = context v(par.spacing + 0.3em, weak: true)
#let statement(
  name,
  family,
  body,
  numbered: true,
  italic: true,
  of: none,
  part: none,
  continuation: false,
  continuation-of: none,
  title: none,
) = {
  statement-space
  if family == "th" {
    family-counter("cor").update(0)
    cor-base.update(none)
  }
  if of != none {
    let refs = references-in(of)
    assert(refs.len() == 1, message: "A corollary needs one base reference")
    context {
      if cor-base.get() != refs.first() { family-counter("cor").update(0) }
      cor-base.update(refs.first())
    }
  }
  assert(
    not continuation or part != none,
    message: "A continuation needs a letter suffix",
  )
  if numbered and not continuation and continuation-of == none {
    family-counter(family).step()
  }
  context {
    let basis = if continuation-of == none { of } else { continuation-of }
    let parent = if basis == none { none } else {
      let refs = references-in(basis)
      assert(refs.len() == 1, message: "A statement needs one base reference")
      numbered-record(refs.first())
    }
    record(family, number: if part != none {
      (
        place-key(here()).at(1),
        str(if parent == none { family-counter(family).get().first() } else {
          parent.value.number.last()
        })
          + part,
      )
    } else if parent == none { none } else {
      (
        place-key(here()).at(1),
        parent.value.number.last(),
        family-counter("cor").get().first(),
      )
    })
    let shown = if continuation-of != none and parent != none {
      parent.value.number.last()
    } else { family-counter(family).get().first() }
    let head = [#name#if numbered [ #shown#if part != none { part }]#if (
        title != none
      ) [ (#title)].]
    set par(first-line-indent: (amount: 1.25em, all: true))
    text(style: if italic { "italic" } else { "normal" })[
      #text(style: "normal", weight: "bold", head) #body
    ]
  }
  parbreak()
  statement-space
}
#let theorem = statement.with([Теорема], "th")
#let lemma = statement.with([Лемма], "lem")
#let proposition = statement.with([Предложение], "prop")
#let corollary = statement.with([Следствие], "cor")
#let definition = statement.with([Определение], "def", italic: false)
#let example = statement.with([Пример], "exm", italic: false)
#let proof(body, title: [Доказательство.]) = {
  statement-space
  [#if title != none { text(style: "normal", title) + [ ] }#with-qed(body)]
  parbreak()
  statement-space
}
#let numbered-display(it) = {
  family-counter("eq").step()
  context {
    record("eq")
    let n = family-counter("eq").get().first()
    math.equation(
      block: true,
      numbering: _ => text(style: "normal")[(#n)],
      number-align: right + horizon,
      it.body,
    )
  }
}
