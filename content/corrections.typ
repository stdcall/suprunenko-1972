#import "book-style.typ": book-fonts, formula-rules
#import "main-defs.typ" as book-defs
#show: book-fonts
#show: formula-rules
#set document(
  title: "Группы матриц. Исправления",
  author: "Д. А. Супруненко",
  date: none,
)
#set page(width: 145mm, height: 215mm, margin: 17mm, numbering: "1")
#set text(size: 10.5pt)
#set par(justify: true)
#heading(level: 1)[Исправления]
Д. А.~Супруненко. _Группы матриц._ Москва: Наука, 1972.
#let scope = dictionary(book-defs)
#for entry in json("../corrections.json").entries {
  block(breakable: false, above: 1em)[
    #metadata((correction: entry.id))
    *С. #entry.printed_page, #entry.place*

    Напечатано: #eval(entry.original, mode: "markup", scope: scope)

    Исправлено: #eval(entry.corrected, mode: "markup", scope: scope)

    #eval(entry.reason, mode: "markup", scope: scope)
  ]
}
