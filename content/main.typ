#import "book-style.typ": *
#import "main-defs.typ": *
#import "statements.typ": *
#import "bibliography.typ": *
#import "index.typ": *
#import "cover.typ": cover-page
#set document(title: "Группы матриц", author: "Д. А. Супруненко", date: none)
#show: book-fonts
#cover-page()
#counter(page).update(1)
#show: book-style
#include "title-page.typ"
#outline(title: [Оглавление], depth: 2)
#pagebreak()
#include "00-preface.typ"

#include "chapters/01.typ"

#include "80-bibliography.typ"
#heading(level: 1, numbering: none)[Предметный указатель]
#subject-index()
