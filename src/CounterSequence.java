class Counter {
    private int val;
    private int limit;
    private boolean overflow;

    public Counter(int val, int limit)
    {
        this.val = val;
        this.limit = limit;
        this.overflow = false;
    }

    public int getVal()
    {
        return this.val;
    }

    public void incr(int v)
    {
        int newVal = this.val + v;
        if (newVal >= this.limit)
            this.overflow = true;
        this.val = newVal % limit;
    }

    public int getLimit()
    {
        return this.limit;
    }

    public void decr(int v)
    {
        int newVal = this.val - v;
        if (newVal < 0)
            this.val = 0;
        else
            this.val = newVal;
    }
}

public class CounterSequence {
    private Counter[] counters;
    private int numCounters;
    private int capacity;

    public CounterSequence(int cap)
    {
        this.numCounters = 0;
        this.capacity = cap;
        this.counters = new Counter[cap];
    }

    public CounterSequence(int[] arr)
    {
        this.counters = new Counter[arr.length];
        this.numCounters = arr.length;
        this.capacity = arr.length;

        int i = 0;
        while (i < counters.length)
        {
            Counter p = new Counter(0, arr[i]);
            counters[i] = p;

            i++;
        }
    }

    public int length()
    {
        return this.numCounters;
    }

    public int capacity()
    {
        return this.capacity;
    }

    public int getCounter(int i)
    {
        int res = counters[i].getVal();

        return res;
    }

    public int addCounter(int limit)
    {
        Counter p = new Counter(0, limit);
        this.counters[numCounters++] = p;
        return this.numCounters - 1;
    }

    public void remCounter(int pos)
    {
        if (pos < this.numCounters - 1) {
            this.counters[pos] =
                this.counters[this.numCounters - 1];
        }

        this.numCounters--;
        this.counters[this.numCounters] = null;
    }

    public void remCounterOP(int pos)
    {
        int i = pos;

        this.counters[pos] = null;
        while (i < this.numCounters - 1)
        {
            this.counters[i] = this.counters[i+1];
            this.counters[i+1] = null;
            i++;
        }

        this.numCounters--;
    }

    public void increment(int i, int val)
    {
        this.counters[i].incr(val);
    }

    public void decrement(int i, int val)
    {
        this.counters[i].decr(val);
    }
}
