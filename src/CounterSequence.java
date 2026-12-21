//exercise 1
/*@ predicate CounterInv(Counter p; int val, int limit, boolean of) =
//ownership dos campos
    p.val |-> val &*&
    p.limit |-> limit &*&
    p.overflow |-> of &*&
//o contador encontra sempre um estado válido
    limit > 0 &*&
    0 <= val &*&
    val < limit;
    @*/

class Counter {
    private int val;
    private int limit;
    private boolean overflow;

    //exercise 2
    public Counter(int val, int limit)
    //@ requires limit > 0 &*& 0 <= val &*& val < limit;
    //@ ensures CounterInv(this, val, limit, false);
    {
        this.val = val;
        this.limit = limit;
        this.overflow = false;
        //@ close CounterInv(this, val, limit, false);
    }

    public int getVal()
    //@ requires CounterInv(this, ?v, ?l, ?of);
    //@ ensures CounterInv(this, v, l, of) &*& result == v;
    {
        //@ open CounterInv(this, v, l, of);
        return this.val;
        //@ close CounterInv(this, v, l, of);
    }

    public void incr(int v)
    //@ requires CounterInv(this, ?oldVal, ?l, ?of) &*& v > 0 &*& oldVal + v <= 2147483647;
    //@ ensures CounterInv(this, (oldVal + v) % l, l, of || oldVal + v >= l);
    {
        //@ open CounterInv(this, oldVal, l, of);

        int newVal = this.val + v;
        if (newVal >= this.limit)
            this.overflow = true;
        this.val = newVal % limit;

        //@ close CounterInv(this, (oldVal + v) % l, l, of || oldVal + v >= l);
    }

    public int getLimit()
    //@ requires CounterInv(this, ?v, ?l, ?of);
    //@ ensures CounterInv(this, v, l, of) &*& result == l;
    {
        //@ open CounterInv(this, v, l, of);
        return this.limit;
        //@ close CounterInv(this, v, l, of);
    }

    public void decr(int v)
    //@ requires CounterInv(this, ?oldVal, ?l, ?of) &*& v > 0;
    //@ ensures CounterInv(this, oldVal - v < 0 ? 0 : oldVal - v, l, of);
    {
        //@ open CounterInv(this, oldVal, l, of);

        int newVal = this.val - v;
        if (newVal < 0)
            this.val = 0;
        else
            this.val = newVal;

        //@ close CounterInv(this, oldVal - v < 0 ? 0 : oldVal - v, l, of);
    }
}

//Exercise 3:
// Helper Predicate:
/*@ predicate SingleCounterInv(unit a, Counter c; unit n) =
    n == unit &*& c != null &*& CounterInv(c, ?v, ?l, ?o);
@*/

/*
 all counters from 0 to n - 1 are valid,
 all counters from n to cap are null
 */
/*@ predicate CounterSeqInv(CounterSequence seq, int n, int cap;) =
    seq.numCounters |-> n &*& seq.capacity |-> cap &*& seq.counters |-> ?c 
    &*& c != null &*& cap > 0 &*& n >= 0 &*& n <= cap &*& cap == c.length
    &*& array_slice_deep(c, 0, n, SingleCounterInv, unit, _, _)
    //to bea: lecture 10, slide 71 VVVVVVVVVVVVVVVVVVVVVVVVVVVVVV
    &*& array_slice(c, n, c.length, ?rest) &*& all_eq(rest, null) == true;

@*/

/* 
Helper predicate for exercise 4
(the array_slice in the constructor 
that takes arr as input)
*/

//@ predicate GreaterThanZero(unit a, int n; unit b) = b == unit &*& n > 0;
 
public class CounterSequence {
    private Counter[] counters;
    private int numCounters;
    private int capacity;

    
//All specifications below constitute Exercise 4:
    
    public CounterSequence(int cap)
    //@ requires cap > 0;
    //@ ensures CounterSeqInv(this, 0, cap);
    {
        this.numCounters = 0;
        this.capacity = cap;
        this.counters = new Counter[cap];
    }

    public CounterSequence(int[] arr)
    //@ requires arr.length > 0 &*& array_slice_deep(arr, 0, arr.length, GreaterThanZero, unit, _, _);
    //@ ensures CounterSeqInv(this, arr.length, arr.length);
    {
        this.counters = new Counter[arr.length];
        this.numCounters = arr.length;
        this.capacity = arr.length;

        int i = 0;
        while (i < counters.length)
        /*@ invariant this.counters |-> ?c         
        &*& c != null
        &*& arr.length == c.length
        //every counter we have already initialied is valid
        &*& array_slice_deep(c, 0, i, SingleCounterInv, unit, _, _)
        //every counter we have not yet initialized is null
        //to bea: lecture 10, slide 71 VVVVVVVVVVVVVVVVVVVVVVVVVVVVVV
        &*& array_slice(c, i, c.length, ?rest) &*& all_eq(rest, null) == true
        //all elements in arr are greater than zero (because they are limits)
        &*& array_slice_deep(arr, 0, arr.length, GreaterThanZero, unit, _, _);
        @*/
        {
            Counter p = new Counter(0, arr[i]);
            counters[i] = p;

            i++;
        }
    }

    public int length()
    //@ requires CounterSeqInv(this, ?n, ?c);
    //@ ensures CounterSeqInv(this, n, c);
    {
        return this.numCounters;
    }

    public int capacity()
    //@ requires CounterSeqInv(this, ?n, ?c);
    //@ ensures CounterSeqInv(this, n, c);
    {
        return this.capacity;
    }

    
    public int getCounter(int i)
    //@ requires CounterSeqInv(this, ?n, ?cap) &*& i >= 0 &*& i < n; 
    //@ ensures CounterSeqInv(this, n, cap) &*& result >= 0;
    {
        int res = counters[i].getVal();
        //@open CounterInv(?p, res, ?l, ?o);
        return res;
    }

    public int addCounter(int limit)
    //@ requires CounterSeqInv(this, ?n, ?c) &*& limit > 0 &*& n < c;
    //@ ensures CounterSeqInv(this, n + 1, c);

    {
        Counter p = new Counter(0, limit);
        this.counters[numCounters++] = p;
        return this.numCounters - 1;
    }

    public void remCounter(int pos)
    //@ requires CounterSeqInv(this, ?n, ?c) &*& n > 0 &*& pos >= 0 &*& pos < n;
    //@ ensures CounterSeqInv(this, n - 1, c);
    {
        if (pos < this.numCounters - 1) {
            this.counters[pos] =
                this.counters[this.numCounters - 1];
        }

        this.numCounters--;
        this.counters[this.numCounters] = null;
    }

    public void remCounterOP(int pos)
    //@ requires CounterSeqInv(this, ?n, ?c) &*& n > 0 &*& pos >= 0 &*& pos < n;
    //@ ensures CounterSeqInv(this, n - 1, c);
    {
        int i = pos;

        this.counters[pos] = null;
        /*
         all the counters up to i are valid,
         the counter at position i is null,
         all the counters from i + 1 to n are valid
         and all the counters from n to the end are null
         (and some other checks to ensure CounterSeqInv still holds)
         */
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

    
    public void increment(int i, int val)
    /*
     this requires the usual CounterSeqInv, and that the
     counter on position i meets the requirement in incr() that states
     that oldVal + v <= 2147483647
     */
    /*@ 
     requires CounterSeqInv(this, ?n, ?c) 
     &*& i >= 0 &*& i < n 
     &*& val > 0
     &*& this.counters |-> ?co &*& co != null
     &*& co[i] |-> ?coi &*& coi != null
     &*& CounterInv(coi, ?oldVal, ?l, ?of)
     &*& oldVal + val <= 2147483647;
    @*/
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
}
