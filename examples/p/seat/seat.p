// The model of Book in docs/workflow.md: read a seat's owner, and if it has none, save the new one.
event eGetOwner: machine;  // SELECT owner
event eOwner: machine;     // its answer: null if the seat is free
event eSetOwner: machine;  // UPDATE owner
event eSaved;              // its answer
event eBooked;             // Book returned without an error

machine Database {
  var owner: machine; // of the one seat
  start state Serving {
    on eGetOwner do (request: machine) { send request, eOwner, owner; }
    on eSetOwner do (request: machine) {
      owner = request;
      send request, eSaved;
    }
  }
}

// One call of Book
machine Request {
  var db: Database;
  start state Reading {
    entry (database: Database) {
      db = database;
      send db, eGetOwner, this;
    }
    on eOwner do (owner: machine) {
      if (owner != null) { goto Taken; }
      goto Saving;
    }
  }
  state Saving {
    entry { send db, eSetOwner, this; }
    on eSaved goto Booked;
  }
  state Booked { entry { announce eBooked; } }
  state Taken { }
}

// The rule
spec OneBooking observes eBooked {
  var booked: bool;
  start state Watching {
    on eBooked do {
      assert !booked, "two users booked the same seat";
      booked = true;
    }
  }
}

// Two users book the seat at the same time
machine TwoUsers {
  start state Start {
    entry {
      var db: Database;
      db = new Database();
      new Request(db);
      new Request(db);
    }
  }
}

test twoUsers [main=TwoUsers]: assert OneBooking in { TwoUsers, Database, Request };
