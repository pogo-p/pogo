// The model of cache.go, for one key. What the code does while it holds the mutex is one step of the machine Cache.
// Left out: a load that fails, as its error isn't kept, and a Get whose ctx ends, as it returns no value.
event eGet: Get;                                  // Get's first look at values and loading
event eHit: int;                                  // its answer: the value
event eJoin;                                      // or: a load is under way, wait for it
event eLoad: int;                                 // or: load it yourself, this is the load's number
event eLoaded: (get: Get, load: int, value: int); // the load has returned
event eDone: int;                                 // done is closed: the value of the load
event eInvalidate: Writer;
event eInvalidated;

event eRead: Get; // what load asks the database
event eRow: int;
event eChange: Writer; // the row gets its next version
event eChanged;

// for the rule
event eGetStarts: Get;
event eGetReturns: (get: Get, value: int);
event eInvalidateReturns: int; // the version that every later Get must see

machine Cache {
  var has: bool;
  var value: int;
  var loading: int; // the load in the map loading, 0 if there is none
  var loads: int;
  var waiting: map[int, set[Get]]; // who waits for which load

  start state Ready {
    on eGet do (get: Get) {
      if (has) { send get, eHit, value; return; }
      if (loading != 0) {
        waiting[loading] += (get);
        send get, eJoin;
        return;
      }
      loads = loads + 1;
      loading = loads;
      waiting[loading] = default(set[Get]);
      send get, eLoad, loading;
    }
    on eLoaded do (l: (get: Get, load: int, value: int)) {
      var get: Get;
      if (loading == l.load) {
        loading = 0;
        has = true;
        value = l.value;
      }
      foreach (get in waiting[l.load]) { send get, eDone, l.value; }
      send l.get, eDone, l.value;
    }
    on eInvalidate do (writer: Writer) {
      has = false;
      loading = 0;
      send writer, eInvalidated;
    }
  }
}

machine Database {
  var version: int;
  start state Serving {
    on eRead do (get: Get) { send get, eRow, version; }
    on eChange do (writer: Writer) { version = version + 1; send writer, eChanged; }
  }
}

// One call of Get
machine Get {
  var cache: Cache;
  var db: Database;
  var load: int;
  start state Looking {
    entry (c: (cache: Cache, db: Database)) {
      cache = c.cache;
      db = c.db;
      announce eGetStarts, this;
      send cache, eGet, this;
    }
    on eHit do (value: int) { announce eGetReturns, (get = this, value = value); }
    on eJoin goto Waiting;
    on eLoad do (number: int) { load = number; goto Loading; }
  }
  state Loading {
    entry { send db, eRead, this; }
    on eRow do (row: int) {
      send cache, eLoaded, (get = this, load = load, value = row);
      goto Waiting;
    }
  }
  state Waiting {
    on eDone do (value: int) { announce eGetReturns, (get = this, value = value); }
  }
}

// Changes the row and invalidates the key
machine Writer {
  var cache: Cache;
  start state Changing {
    entry (c: (cache: Cache, db: Database)) {
      cache = c.cache;
      send c.db, eChange, this;
    }
    on eChanged do { send cache, eInvalidate, this; }
    on eInvalidated do { announce eInvalidateReturns, 1; }
  }
}

// The rule: a Get that starts after Invalidate has returned sees the change
spec NeverStale observes eGetStarts, eGetReturns, eInvalidateReturns {
  var invalidated: int;
  var atLeast: map[Get, int];
  start state Watching {
    on eInvalidateReturns do (version: int) { invalidated = version; }
    on eGetStarts do (get: Get) { atLeast[get] = invalidated; }
    on eGetReturns do (r: (get: Get, value: int)) {
      assert r.value >= atLeast[r.get], "a Get after Invalidate returned the old value";
    }
  }
}

// Calls of Get at any time, before, during and after a change
machine ThreeGets {
  start state Start {
    entry {
      var at: (cache: Cache, db: Database);
      at = (cache = new Cache(), db = new Database());
      new Writer(at);
      new Get(at);
      new Get(at);
      new Get(at);
    }
  }
}

test threeGets [main=ThreeGets]: assert NeverStale in { ThreeGets, Cache, Database, Get, Writer };
