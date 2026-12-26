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
  #text(size: 9pt)[Beatriz Morais Laranjinha · 79262]

  #text(size: 9pt)[Guilherme Neto · 76803]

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
This exercise concerns the creation of predicates that help verify a `CounterSequence`. We started by following the handout's suggestion and implementing a helper predicate: 
<single-counter-inv>
```java
/*@ predicate SingleCounterInv(unit a, Counter c; unit n) =
    n == unit &*& c != null &*& CounterInv(c, ?v, ?l, ?o);
@*/
```
This is useful for the next predicate, as this represents the fact that the caller possesses a valid `Counter` with its appropriate fields; namely, the counter that is held is not `null`, and it matches all aspects of `CounterInv` (the latter represented by a direct call to the predicate).

\
Furthermore, we define a predicate for an entire sequence of counters, which makes use of the predicate above:
```java
/*@ predicate CounterSeqInv(CounterSequence seq, int n, int cap;) =
    seq.numCounters |-> n &*& seq.capacity |-> cap &*& seq.counters |-> ?c
    &*& c != null &*& cap > 0 &*& n >= 0 &*& n <= cap &*& cap == c.length
    &*& array_slice_deep(c, 0, n, SingleCounterInv, unit, _, _)
    &*& array_slice(c, n, c.length, ?rest) &*& all_eq(rest, null) == true;

@*/
```

This predicate is the basis for verifying all operations of the `CounterSequence` class, being present in most of their pre-condition and all of their post-conditions, and it states the following:
- the sequence's `numCounters` field points to a valid value, which is greater or equal to 0 (a sequence can have 0 or more counters);
- the sequence's `counters` array points to a valid value, which is not `null`;
- the sequence's `capacity` field points to a valid value, which is greater than zero (this sequence can hold at least one counter);
- the caller possesses every counter from positions 0 to `numCounters - 1` , and all counters in said positions respect the `SingleCounterInv` predicate (so, each counter in those positions is a valid counter), represented by the `array_slice_deep`;
- the caller possesses every counter from positions `numCounters` to `capacity`, and all those values are `null` (represented by the `array_slice`).

Together, these conditions ensure that this is a sequence with capacity for at least one counter, storing valid counters in adjacent positions, and a position either holds a valid counter or `null`.

== Exercise $hat(4, hat: "santa")$
<exercise-4>
This exercise covers the verification of all previously implemented `CounterSequence` operations. For each of them, the pre-conditions, post-conditions and necessary `open` and `close` statements are specified.

We start by defining a helper predicate:
<greater-than-zero-pred>
```java
//@ predicate GreaterThanZero(unit a, int n; unit b) = b == unit &*& n > 0;
```
This simply states that every element in an array is strictly greater than 0. It is useful for one constructor of `CounterSequence`, and has `unit` in its signature because it is going to be passed to `array_slice_deep`, much like #link(<single-counter-inv>)[our `SingleCounterInv` predicate], defined in #link(<exercise-3>)[Exercise 3].

== The Constructors
Both constructors initialize an instance of `CounterSequence`, and have the same bases, but some particular aspects differ:

The first constructor takes an integer representing the capacity of the sequence to be built. Its contract specification in Verifast is as follows: #link(<diamond-filled-meaning>)[$hat(#sym.diamond.filled, hat: "santa")$]
```java
public CounterSequence(int cap)
    //@ requires cap > 0;
    //@ ensures CounterSeqInv(this, 0, cap);
    {
        //constructor logic
    }
```

The pre-condition states that this sequence must have a capacity of at least one element, and, as guaranteed by the post-condition, the caller holds a valid `CounterSequence` instance with no counters and the specified capacity.

\

The second constructor takes an array representing the values of each Counter in the sequence; for example, a `CounterSequence` built via this method with the array `[3, 5, 6]` would have three counters, with values 3, 5 and 6 respectively (it would also have capacity for three counters). #link(<diamond-filled-meaning>)[$hat(#sym.diamond.filled, hat: "santa")$]

```java
public CounterSequence(int[] arr)
    //@ requires arr.length > 0 &*& array_slice_deep(arr, 0, arr.length, GreaterThanZero, unit, _, _);
    //@ ensures CounterSeqInv(this, arr.length, arr.length);
    {
        //constructor logic
    }
```

As such, the pre-condition states that the array's length has got to be at least 1, and all values in the array must be greater than zero, because a counter cannot hold a value less than or equal to zero. Here is where #link(<greater-than-zero-pred>)[our `GreaterThanZero` predicate] comes into play.

Moreover, this method's body contains a loop, for which Verifast requires an invariant. Our loop invariant for this method is defined as such:
```java
/*@ invariant this.counters |-> ?c
        &*& c != null
        &*& arr.length == c.length
        &*& array_slice_deep(c, 0, i, SingleCounterInv, unit, _, _)
        &*& array_slice(c, i, c.length, ?rest) &*& all_eq(rest, null) == true
        &*& array_slice_deep(arr, 0, arr.length, GreaterThanZero, unit, _, _);@*/

```
This simply means:
- the caller still holds the possession of the sequence's `counters` field (and it points to a non-`null` value);
- the input array's length is the same as that of the `counters` array;
- on each iteration, all the counters from the `counters` array from positions 0 to `i-1` are valid counters (represented by the first `array_slice_deep`);
- likewise, all counters from positions `i` to `counters.length-1` are `null` (represented by the `array_slice`);
- all the elements in the input array are still greater than zero (represented by the second `array_slice_deep`).

== The Length Operation <the-length-operation>
The contract for the `CounterSequence`'s `length()` method is as follows:
```java
public int length()
    //@ requires CounterSeqInv(this, ?n, ?c);
    //@ ensures CounterSeqInv(this, n, c) &*& result == n;
    {
        return this.numCounters;
    }
```
It is as simple as stating that the caller possesses the heap chunk for that `CounterSequence`, which is valid by definition of the predicate, and that, upon returning, the caller still holds that heap chunk, with the exact same values (given that none of its fields has changed) and that the result is equal to the number of counters in the sequence.

== The Capacity Operation
Similar to #link(<the-length-operation>)[the `length()` method], the contract for the `CounterSequence`'s `capacity()` is as follows:
```java
public int capacity()
    //@ requires CounterSeqInv(this, ?n, ?c);
    //@ ensures CounterSeqInv(this, n, c) &*& result == c;
    {
        return this.capacity;
    }
```
These conditions state that the caller possesses the heap chunk for that `CounterSequence`, which is valid by definition of the predicate, and that, upon returning, the caller still holds that heap chunk, with the exact same values (given that none of its fields has changed) and that the result is equal to the capacity of the sequence.

== The Get Counter Operation
The specification for the `CounterSequence`'s `getCounter()` method is as follows:
```java
public int getCounter(int i)
    //@ requires CounterSeqInv(this, ?n, ?cap) &*& i >= 0 &*& i < n;
    //@ ensures CounterSeqInv(this, n, cap) &*& result >= 0;
    {
        int res = counters[i].getVal();
        //@open CounterInv(?p, res, ?l, ?o);
        return res;
    }
```
Very much like the two operations above, the pre-condition states that the caller holds a valid heap chunk for the sequence, and the post-condition states that the caller still maintains the chunk, with the exact same values for its fields. The post-condition also states that the result is greater or equal than zero, which makes sense because of the counter specification: according to the handout, its value can never be greater than zero.

What is worth mentioning about this implementation is the `open` statement inside of the body. It is needed because it states that some counter `p` with value `res`, limit `l` and overflow `o` is valid and held by the caller. Without it, Verifast cannot prove the condition `res >= 0`. With this `open` statement, Verifast is sure that `res` is indeed greater or equal than zero, because it is a valid limit for `p`. 

== Adding and Removing Counters
The following operations involve adding or removing counters, and their specification is mostly the same, with some important distinctions.

Below is our contract for verifying the addition of a counter #link(<diamond-filled-meaning>)[$hat(#sym.diamond.filled, hat: "santa")$]
:
```java
public int addCounter(int limit)
    //@ requires CounterSeqInv(this, ?n, ?c) &*& limit > 0 &*& n < c;
    //@ ensures CounterSeqInv(this, n + 1, c) &*& result == n;
    {
        //logic to adding a counter
    }
```
The pre-condition states that the caller holds a valid counter sequence, the limit of the counter to add is greater than zero (so as to fit the specification of a counter) and that the sequence is not full (via the condition `n < c`). The post-condition states that the caller still holds a valid heap chunk for the sequence, but with `n + 1` instead of `n`, because the number of counters has increased by one after this operation. It also states that the result is equal to `n`, the number of counters before the addition.

Interestingly, the newly added counter is also guaranteed to be valid, by definition of `CounterSeqInv` (included in the post-condition).

Having this specification in mind, the simple removal of a counter (that is, the non order-preserving version) is very straightforward: #link(<diamond-filled-meaning>)[$hat(#sym.diamond.filled, hat: "santa")$]

```java
public void remCounter(int pos)
    //@ requires CounterSeqInv(this, ?n, ?c) &*& n > 0 &*& pos >= 0 &*& pos < n;
    //@ ensures CounterSeqInv(this, n - 1, c);
    {
        //logic for removing a counter
    }
```

It takes a very similar approach to the pre and post-conditions of adding a counter, but nothing needs to be said about the result in the post-conditions (since this is a `void` method), and the post-condition has `n-1` instead of `n+1` because the number of counters has decreased by one after the removal.

The exact same can be said for the order-preserving version of a removal, which is defined as follows: #link(<diamond-stroked-meaning>)[$hat(#sym.diamond.stroked, hat: "santa")$]


```java
public void remCounterOP(int pos)
    //@ requires CounterSeqInv(this, ?n, ?c) &*& n > 0 &*& pos >= 0 &*& pos < n;
    //@ ensures CounterSeqInv(this, n - 1, c);
    {
        int i = pos;

        this.counters[pos] = null;
        while (i < this.numCounters - 1)
        /*@ invariant this.numCounters |-> n
        &*& this.counters |-> ?co &*& co != null
        &*& co.length == c
        &*& array_slice_deep(co, 0, i, SingleCounterInv, unit, _, _)
        &*& co[i] |-> ?ci &*& ci == null
        &*& array_slice_deep(co, i + 1, n, SingleCounterInv, unit, _, _)
        &*& array_slice(co, n, co.length, ?rest) &*& all_eq(rest, null) == true;
        @*/
        {
            this.counters[i] = this.counters[i+1];
            this.counters[i+1] = null;
            i++;
        }

        this.numCounters--;
    }
```

However, what is worth noting here, and what made this, in our opinion, one of the hardest operations in this project to verify, is the loop used in order to preserve the order; more specifically, defining the loop invariant required by Verifast.

Our invariant states that, across every iteration, these conditions hold:
- the caller holds the fields for the number of counters and the array of counters itself, the latter of which is not `null`;
- the length of the array of counters is equal to the capacity of the sequence established in the pre-condition;
- all counters from positions 0 to `i-1` of the array hold valid, non-`null` counters;
- the counter at position `i` is null (which also gives us permission to write to position `i`);
- all counters from positions `i+1` to `numCounters-1` are valid, non-`null` counters (which also gives us access to read position `i+1`);
- all counters from `numCounters` to the capacity of the sequence are null.

This ensures the heap chunks are still valid, even with the position switching of all the counters involved in the loop, for each iteration. It helped us to look at this visually:

#[
  #show raw: set text(size: 6pt)
  #let cell(body) = rect(
    width: 100%,
    height: 100%,
    inset: 4pt,
    fill: rgb("#FFF0F6"),
    stroke: rgb("#E8BDD2"),
    align(center + horizon, body),
  )

  #text(size: 6.6pt)[
    #grid(
      columns:(1fr,) * 9,
      rows: (42pt),
      cell[0 (not `null`)],
      cell[... (not `null`)],
      cell[i-1 (not `null`)],
      cell[i (`null`)],
      cell[i+1 (not `null`)],
      cell[... (not `null`)],
      cell[`numCounters - 1` (not `null`)],
      cell[... (`null`)],
      cell[`capacity-1` (`null`)]
    )
  ]
]

Note that ... represents every position in the array between its predecessor and its successor in the figure, in an array of arbitrary length.

== Incrementing and Decrementing a specific Counter

To wrap up #link(<exercise-4>)[Exercise 4], we specify the verification for incrementing and decrementing counters. Their contracts are as shown below:
```java
public void increment(int i, int val)
    //@ requires CounterSeqInv(this, ?n, ?c) &*& i >= 0 &*& i < n &*& val > 0;
    //@ ensures CounterSeqInv(this, n, c);
    {
        this.counters[i].incr(val);
    }


    public void decrement(int i, int val)
    //@ requires CounterSeqInv(this, ?n, ?c) &*& i >= 0 &*& i < n &*& val > 0;
    //@ ensures CounterSeqInv(this, n, c);
    {
        this.counters[i].decr(val);
    }
```

These contracts are the exact same, stating that:
- before calling, the caller holds a valid heap chunk to a sequence of counters, the index of the counter to affect is within the bounds of the valid counters of the sequence (positions 0 to `numCounters-1`) and, just like every other counter, its value is greater than zero;
- after the operation, the caller still holds the heap chunk for that sequence, with the exact same values; although one single counter had its value changed, the fields of the sequence remain the same.

It is worth noting that the post-condition states that, even after the operation, the counter is valid (i.e. its value is greater than zero), by definition of `CounterSeqInv`, which checks all elements in the array of counters.
  
#text(size: 7pt)[
$hat(#sym.diamond.stroked, hat: "santa")$
Some comments have been omitted to make this report less cluttered; however, they are present in the submitted Java file. The remainder of the code is the same in the file and in this report.
<diamond-stroked-meaning>


$hat(#sym.diamond.filled, hat: "santa")$ The logic of this method has been commented out to make this report less cluttered; however, it is present in the submitted Java file. 
<diamond-filled-meaning>

]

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
