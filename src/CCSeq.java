import java.util.concurrent.locks.*;

/*@
predicate_ctor CCSeq_shared_state(CCSeq c)() =
    c.seq |-> ?s &*& s != null &*&
    CounterSeqInv(s, ?n, ?cap);

predicate_ctor CCSeq_not_empty(CCSeq c)() =
    c.seq |-> ?s &*& s != null &*&
    CounterSeqInv(s, ?n, ?cap) &*& n > 0;

predicate_ctor CCSeq_not_full(CCSeq c)() =
    c.seq |-> ?s &*& s != null &*&
    CounterSeqInv(s, ?n, ?cap) &*& n < cap;

predicate CCSeqInv(CCSeq c) =
    c.mon |-> ?m &*& m != null &*&
    lck(m, 1, CCSeq_shared_state(c)) &*&
    c.notEmpty |-> ?ne &*& ne != null &*&
    cond(ne, CCSeq_shared_state(c), CCSeq_not_empty(c)) &*&
    c.notFull |-> ?nf &*& nf != null &*&
    cond(nf, CCSeq_shared_state(c), CCSeq_not_full(c));
@*/

class CCSeq {
    CounterSequence seq;
    ReentrantLock mon;
    Condition notEmpty;
    Condition notFull;

    public CCSeq(int cap)
    //@ requires cap > 0;
    //@ ensures CCSeqInv(this);
    {
        seq = new CounterSequence(cap);

        //@ close CCSeq_shared_state(this)();
        //@ close enter_lck(1, CCSeq_shared_state(this));

        mon = new ReentrantLock();

        //@ close set_cond(CCSeq_shared_state(this), CCSeq_not_empty(this));
        notEmpty = mon.newCondition();

        //@ close set_cond(CCSeq_shared_state(this), CCSeq_not_full(this));
        notFull = mon.newCondition();

        //@ close CCSeqInv(this);
    }

    public int getCounter(int i)
    //@ requires [?f]CCSeqInv(this);
    //@ ensures [f]CCSeqInv(this) &*& result >= -1;
    {
        //@ open [f]CCSeqInv(this);

        mon.lock();
        //@ open CCSeq_shared_state(this)();

        int res = -1;

        if (i >= 0 && i < seq.length()) {
            res = seq.getCounter(i);
        }

        //@ close CCSeq_shared_state(this)();
        mon.unlock();

        //@ close [f]CCSeqInv(this);

        return res;
    }

    public void incr(int i, int val)
    //@ requires [?f]CCSeqInv(this) &*& val > 0;
    //@ ensures [f]CCSeqInv(this);
    {
        //@ open [f]CCSeqInv(this);

        mon.lock();
        //@ open CCSeq_shared_state(this)();

        if (i >= 0 && i < seq.length()) {
            seq.increment(i, val);
        }

        //@ close CCSeq_shared_state(this)();
        mon.unlock();

        //@ close [f]CCSeqInv(this);
    }
    public void decr(int i, int val)
    //@ requires [?f]CCSeqInv(this) &*& val > 0;
    //@ ensures [f]CCSeqInv(this);
    {
        //@ open [f]CCSeqInv(this);

        mon.lock();
        //@ open CCSeq_shared_state(this)();

        if (i >= 0 && i < seq.length()) {
            seq.decrement(i, val);
        }

        //@ close CCSeq_shared_state(this)();
        mon.unlock();

        //@ close [f]CCSeqInv(this);
    }
    public int addCounter(int limit)
    //@ requires [?f]CCSeqInv(this) &*& limit > 0;
    //@ ensures [f]CCSeqInv(this) &*& result >= 0;
    {
        //@ open [f]CCSeqInv(this);

        mon.lock();
        //@ open CCSeq_shared_state(this)();

        while (seq.length() == seq.capacity())
        /*@ invariant
            this.seq |-> ?s &*& s != null &*&
            CounterSeqInv(s, ?n, ?cap) &*&
            [f]this.notFull |-> ?nf &*& nf != null &*&
            [f]cond(nf, CCSeq_shared_state(this), CCSeq_not_full(this));
        @*/
        {
            //@ close CCSeq_shared_state(this)();

            try {
                notFull.await();
            } catch (InterruptedException e) {}

            //@ open CCSeq_not_full(this)();
        }

        //@ assert CounterSeqInv(s, n, cap);
        //@ open CounterSeqInv(s, n, cap);
        //@ close CounterSeqInv(s, n, cap);

        int res = seq.addCounter(limit);

        //@ close CCSeq_not_empty(this)();
        notEmpty.signal();

        mon.unlock();
        //@ close [f]CCSeqInv(this);

        return res;
    }

    public void remCounter(int pos)
    //@ requires [?f]CCSeqInv(this);
    //@ ensures [f]CCSeqInv(this);
    {
        //@ open [f]CCSeqInv(this);

        mon.lock();
        //@ open CCSeq_shared_state(this)();

        while (seq.length() == 0)
        /*@ invariant
            this.seq |-> ?s &*& s != null &*&
            CounterSeqInv(s, ?n, ?cap) &*&
            [f]this.notEmpty |-> ?ne &*& ne != null &*&
            [f]cond(ne, CCSeq_shared_state(this), CCSeq_not_empty(this));
        @*/
        {
            //@ close CCSeq_shared_state(this)();

            try {
                notEmpty.await();
            } catch (InterruptedException e) {}

            //@ open CCSeq_not_empty(this)();
        }

        //@ open CounterSeqInv(s, n, cap);
        //@ close CounterSeqInv(s, n, cap);

        if (pos >= 0 && pos < seq.length()) {
            seq.remCounter(pos);

            //@ close CCSeq_not_full(this)();
            notFull.signal();
        } else {
            //@ close CCSeq_shared_state(this)();
        }

        mon.unlock();
        //@ close [f]CCSeqInv(this);
    }
}
