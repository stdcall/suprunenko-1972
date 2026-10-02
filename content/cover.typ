// Typographic reproduction of the cover composition.
#let cover-page() = page(
  width: 145mm,
  height: 215mm,
  margin: 0pt,
  fill: rgb("eee8d3"),
  numbering: none,
  header: none,
  footer: none,
)[
  #place(top + left, dx: 89mm, dy: 7mm)[
    #text(size: 48pt, fill: rgb("c94132"))[С]
  ]
  #place(top + left, dx: 89mm, dy: 27mm)[
    #text(size: 48pt, fill: rgb("c94132"))[А]
  ]
  #place(top + right, dx: -13mm, dy: 18mm)[
    #text(size: 11pt, weight: "bold")[современная]
  ]
  #place(top + right, dx: -22mm, dy: 37mm)[
    #text(size: 11pt, weight: "bold")[алгебра]
  ]
  #place(top + left, dy: 4mm)[
    #line(start: (0mm, 0mm), end: (145mm, 108mm), stroke: 2pt)
  ]
  #place(top + left, dx: 10mm, dy: 99mm)[
    #text(size: 16pt, weight: "semibold")[Д. А. СУПРУНЕНКО]
  ]
  #place(top + right, dx: -10mm, dy: 145mm)[
    #text(size: 27pt, weight: "bold")[ГРУППЫ

      МАТРИЦ]
  ]
]
