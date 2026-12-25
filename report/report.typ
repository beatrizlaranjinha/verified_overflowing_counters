#import "@preview/realhats:0.1.0": hat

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

  inset: (x: 12pt, y: 9pt),
  radius: (right: 4pt),
  above: 1em,
  below: 1em,
  breakable: true,
)[#it]

#align(center)[
  #text(size: 17pt, weight: "bold")[$hat("V", hat: "santa")$erified Overflowing Counters]
  #v(0.25em)
  Verificação de Software · NOVA FCT
  #v(0.15em)
  #text(size: 9.4pt)[Handout 3 · December 2026]
  #v(0.15em)
  #text(size: 9pt)[Beatriz Morais Laranjinha]
]
#v(0.6em)

// Estilo do corpo (depois do cabeçalho, para não o afetar)
#set par(spacing: 0.85em)
#set list(indent: 0.6em, body-indent: 0.5em, spacing: 0.7em)
#set enum(indent: 0.6em, body-indent: 0.5em, spacing: 0.7em)

#show heading.where(level: 1): set block(above: 1.8em, below: 1em)
#show heading.where(level: 2): set block(above: 1.5em, below: 0.8em)
#show heading.where(level: 3): set block(above: 1.2em, below: 0.7em)

= Introduction
<introduction>
The objective of this work is to formally specify and verify a Java implementation of a sequence of bounded counters using Separation Logic in VeriFast.

= Sequential Counter Sequence

== Exercise $hat(1, hat: "santa")$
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

- #strong[Logical properties.] The remaining expressions guarantee that the limit is positive and that the counter's value is between zero (inclusive) and its limit (exclusive).

Unlike the bounded counter presented in class, our counter cannot reach its limit, since reaching it causes an overflow.

There is no additional restriction on `of`, because both `true` and `false` are valid states. We will verify when this flag changes in Exercise 2.


== Exercise $hat(2, hat: "santa")$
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
//@ requires CounterInv(this, ?oldVal, ?l, ?of) &*& v > 0;
//@ ensures CounterInv(this, (oldVal + v) % l,
//@     l, of || oldVal + v >= l);
```

The increment must be positive. Following the instructions given by the professor, the arithmetic overflow checker is disabled during verification.

#strong[Preservation.] Since the sum is non-negative and the limit is positive, the modulo operation keeps the new value within the valid interval.

#strong[Overflow flag.] The flag becomes true when the sum reaches or exceeds the limit. If an overflow has already occurred, the flag remains true.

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


== Exercise $hat(3, hat: "santa")$
<exercise-3>


== Exercise $hat(4, hat: "santa")$
<exercise-4>




= Concurrent Counter Sequence

== Exercise $hat(5, hat: "santa")$

The objective is to allow multiple threads to safely access the same counter sequence using monitors and conditions.

=== The Guard Analogy

As explained in class, the monitor acts as a guard that controls access to the shared state.

Multiple threads can access the guard, but only one can own the shared state at a time.

When a thread acquires the lock, the guard temporarily gives it ownership of the shared state. When the thread releases the lock, ownership returns to the guard.

The resources are transferred, never duplicated.

#let guard-box(body, active: false) = block(
  width: 100%,
  fill: if active { rgb("#FFF0F6") } else { rgb("#F5F5F5") },
  stroke: 0.7pt + (if active { rgb("#E8BDD2") } else { rgb("#BFC3CA") }),
  radius: 4pt,
  inset: (x: 6pt, y: 8pt),
)[#align(center)[#body]]

#block(width: 100%, breakable: false, above: 1.8em)[
  #grid(
    columns: (1fr, 34pt, 1fr, 34pt, 1fr),
    align: center + horizon,

    stack(
      spacing: 6pt,
      guard-box([Thread A]),
      guard-box([Thread B]),
      guard-box([Thread C]),
    ),

    [→],

    guard-box(active: true)[
      *Guard* \
      `ReentrantLock`
    ],

    [→],

    guard-box(active: true)[
      *Shared State* \
      `CounterSeqInv`
    ],
  )

  #v(1.6em)

  #grid(
    columns: (1fr, 70pt, 1fr),
    align: center + horizon,

    guard-box[
      *Guard* \
      #text(size: 8pt)[Without shared state ownership]
    ],

    stack(
      spacing: 6pt,
      text(size: 8pt)[`lock()` →],
      text(size: 8pt)[← `unlock()`],
    ),

    guard-box(active: true)[
      *Thread A* \
      #text(size: 8pt)[Owns the shared state]
    ],
  )

  #v(0.4em)

  #align(center)[
    #text(size: 8pt)[Ownership transfer between the guard and a thread.]
  ]
]

=== Shared State

```java
predicate_ctor CCSeq_shared_state(CCSeq c)() =
    c.seq |-> ?s &*& s != null &*&
    CounterSeqInv(s, ?n, ?cap);
```

We reuse `CounterSeqInv` from Exercise 3 to represent the shared sequence.

The shared state does not contain the guard itself. Keeping them separate avoids circular dependencies between predicates.

=== Conditions

```java
predicate_ctor CCSeq_not_empty(CCSeq c)() =
    c.seq |-> ?s &*& s != null &*&
    CounterSeqInv(s, ?n, ?cap) &*& n > 0;

predicate_ctor CCSeq_not_full(CCSeq c)() =
    c.seq |-> ?s &*& s != null &*&
    CounterSeqInv(s, ?n, ?cap) &*& n < cap;
```

These predicates extend the shared state with two conditions:

- `notEmpty`: there is at least one counter to remove.
- `notFull`: there is space to add another counter.

=== Concurrent Representation Invariant

```java
predicate CCSeqInv(CCSeq c) =
    c.mon |-> ?m &*& m != null &*&
    lck(m, 1, CCSeq_shared_state(c)) &*&
    c.notEmpty |-> ?ne &*& ne != null &*&
    cond(ne, CCSeq_shared_state(c), CCSeq_not_empty(c)) &*&
    c.notFull |-> ?nf &*& nf != null &*&
    cond(nf, CCSeq_shared_state(c), CCSeq_not_full(c));
```

The `CCSeqInv` predicate represents the guard and its two conditions.

The `lck` predicate associates the guard with the shared state, while `cond` associates each condition with its corresponding state.

The number of counters can only be accessed after acquiring the lock.

=== Constructor

The constructor creates an empty sequence and assigns its ownership to the guard using `enter_lck`.

The two conditions are created using `set_cond` and `newCondition`. Finally, we close `CCSeqInv`.

=== Accessing the Shared State

For example, the contract of `getCounter` is:

```java
//@ requires [?f]CCSeqInv(this);
//@ ensures [f]CCSeqInv(this) &*& result >= -1;
```

Fractional permissions allow multiple threads to access the guard without duplicating ownership of the shared state.

Each of the basic operations follows the same steps:

+ Open `CCSeqInv`.
+ Acquire the lock.
+ Open the shared state predicate.
+ Execute the sequential operation.
+ Close the shared state predicate.
+ Release the lock.
+ Close `CCSeqInv`.

The `getCounter`, `incr` and `decr` methods check the index after acquiring the lock.

If the index is invalid, `getCounter` returns `-1`, while `incr` and `decr` do not modify the sequence.

=== Adding and Removing Counters

These operations use `await` to wait for a condition and `signal` to notify a waiting thread.

- #strong[addCounter.] Waits on `notFull` if the sequence is full. After adding a counter, it signals `notEmpty`.

- #strong[remCounter.] Waits on `notEmpty` if the sequence is empty. After removing a valid counter, it signals `notFull`.

When a thread calls `await`, it temporarily returns ownership of the shared state to the guard, allowing other threads to access it.

Following Lecture 11, we use a `while` loop to check the condition again when the thread wakes up. The loop invariant preserves the resources needed during this process.
