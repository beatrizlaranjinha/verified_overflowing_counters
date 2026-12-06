#set page(
  paper: "a4",
  margin: (top: 2.3cm, bottom: 2.1cm, left: 2.5cm, right: 2.5cm),
  numbering: "1",
)

#set text(font: "New Computer Modern", size: 10pt, lang: "en")
#set par(justify: true, leading: 0.54em)
#set heading(numbering: none)

#show heading.where(level: 1): set text(size: 12.4pt, weight: "bold")
#show heading.where(level: 2): set text(size: 11pt, weight: "bold")

#let pink = rgb("#FFF0F6")
#let pink-border = rgb("#E8BDD2")

#show raw: set text(size: 8.2pt)
#show raw.where(block: true): it => block(
  width: 100%,
  fill: pink,
  stroke: pink-border,
  inset: 10pt,
  radius: 4pt,
  breakable: true,
)[#it]

#align(center)[
  #text(size: 17pt, weight: "bold")[Verified Overflowing Counters]
  #v(0.25em)
  Verificação de Software · NOVA FCT
  #v(0.15em)
  #text(size: 9.4pt)[Handout 3 · December 2026]
  #v(0.15em)
  #text(size: 9pt)[Beatriz Morais Laranjinha]
]

#v(0.6em)

= Introduction
<introduction>

= Task 1 — Sequential Counter Sequence

== Exercise 1 — Counter Representation Predicate
<exercise-1>

== Exercise 2 — Counter Operations
<exercise-2>

== Exercise 3 — Counter Sequence Representation Predicate
<exercise-3>

== Exercise 4 — Counter Sequence Operations
<exercise-4>

= Task 2 — Concurrent Counter Sequence

== Exercise 5 — Concurrent Wrapper
<exercise-5>

= Conclusion
<conclusion>
