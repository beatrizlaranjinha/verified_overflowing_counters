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
#show heading.where(level: 3): set text(size: 10pt, weight: "bold")
#show raw: set text(size: 8.2pt)
#show raw.where(block: true): it => block(
  width: 100%,
  fill: rgb("#FFF0F6"),
  stroke: rgb("#E8BDD2"),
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
The objective of this work is to formally specify and verify a Java implementation of a sequence of bounded counters using Separation Logic in VeriFast.

= Sequential Counter Sequence

== Exercise 1
<exercise-1>

```java
predicate CounterInv(Counter p; int val, int limit, boolean of) =
    p.val |-> val &*&
    p.limit |-> limit &*&
    p.overflow |-> of &*&
    limit > 0 &*&
    0 <= val &*&
    val < limit;
```

The `CounterInv` predicate defines what it means for a counter to be valid. The input parameter `p` identifies the counter, while `val`, `limit`, and `of` represent its current state.

The predicate is divided into two parts:

- #strong[Memory ownership.] The first three expressions use the points-to operator (`|->`) to give us ownership of each field and knowledge of its value. The separating conjunction (`&*&`) combines these resources without duplicating them.

- #strong[Logical properties.] The remaining expressions guarantee that the limit is positive and that the counter's value is between zero and its limit.

Unlike the bounded counter presented in class, our counter cannot reach its limit, since reaching it causes an overflow.

There is no additional restriction on `of`, because both `true` and `false` are valid states. We will verify when this flag changes in Exercise 2.


== Exercise 2
<exercise-2>

The objective is to specify each operation of the `Counter` class and verify that it establishes or preserves `CounterInv`.

The `requires` describes what must hold before an operation, while the `ensures` describes what must hold afterwards. We use `open` to access the fields inside the predicate and `close` to re-establish it.

=== Constructor

```java
//@ requires limit > 0 &*& 0 <= val &*& val < limit;
//@ ensures CounterInv(this, val, limit, false);
```

The pre-condition guarantees that the initial value and limit are valid.

After initializing the fields, we close `CounterInv` with the overflow flag set to `false`. No `open` is needed because we are establishing the predicate for the first time.

=== getVal and getLimit

```java
// getVal
//@ requires CounterInv(this, ?v, ?l, ?of);
//@ ensures CounterInv(this, v, l, of) &*& result == v;

// getLimit
//@ requires CounterInv(this, ?v, ?l, ?of);
//@ ensures CounterInv(this, v, l, of) &*& result == l;
```

Both methods require a valid counter. The notation `?v`, `?l`, and `?of` introduces logical variables that represent the current values of the counter's fields.

We open the predicate to read the corresponding field and close it without changing its state.

The variable `result` represents the returned value: `v` for `getVal` and `l` for `getLimit`.

=== Increment

```java
//@ requires CounterInv(this, ?oldVal, ?l, ?of)
//@     &*& v > 0 &*& oldVal + v <= 2147483647;
//@ ensures CounterInv(this, (oldVal + v) % l,
//@     l, of || oldVal + v >= l);
```

The increment must be positive. The additional condition prevents the sum from exceeding the maximum value of a Java `int` ($2^31 - 1$).

#strong[Preservation.] Since the sum is non-negative and the limit is positive, the modulo operation guarantees that the new value remains between zero and the limit (exclusive).

#strong[Overflow flag.] The expression `of || oldVal + v >= l` guarantees that the flag becomes true when the sum reaches or exceeds the limit, and remains true if an overflow has already occurred.

The limit remains unchanged, and the predicate can be closed with the new value and overflow flag.

=== Decrement

```java
//@ requires CounterInv(this, ?oldVal, ?l, ?of) &*& v > 0;
//@ ensures CounterInv(this, oldVal - v < 0 ? 0 : oldVal - v, l, of);
```

The decrement must be positive. The conditional expression describes two possible cases:

- #strong[Case 1.] If `oldVal - v < 0`, the counter is set to zero. This is valid because the limit is positive.

- #strong[Case 2.] Otherwise, the counter receives `oldVal - v`. The new value is non-negative and smaller than the original value, so it remains below the limit.

Neither the limit nor the overflow flag changes. Therefore, the representation invariant is preserved in both cases.
