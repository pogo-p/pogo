// A writer sends a file a write and then tells two probes, which each take a turn of their own before they read: the file takes the write first.
event eWrite: (n: int); event eTell: (file: File); event eTurn; event eRead;

machine Writer {
  var file: File; var probes: set[Probe];
  start state Writing {
    entry {
      var p: Probe;
      file = new File();
      probes += (new Probe());
      probes += (new Probe());
      send file, eWrite, (n = 7,);
      foreach (p in probes)
        invariant forall (t: eTell) :: inflight t && t.file.n != 7 ==> exists (w: eWrite) :: w targets t.file && w before t;
        invariant file.n != 7 ==> exists (w: eWrite) :: w targets file && w before this;
        invariant forall (t: eTell) :: inflight t ==> t.file != default(File) && exists (x: Probe) :: t targets x;
        invariant forall (w: eWrite) :: inflight w ==> w.n == 7 && exists (f: File) :: w targets f;
        invariant forall (t: eTurn) :: inflight t ==> exists (x: Probe) :: t targets x && x is Told;
        invariant forall (t: eTurn, u: eTurn, x: Probe) :: inflight t && inflight u && t targets x && u targets x ==> t == u;
        invariant forall (r: eRead) :: inflight r ==> exists (f: File) :: r targets f;
        invariant forall (r: eRead, f: File) :: inflight r && r targets f && f.n != 7 ==> exists (w: eWrite) :: w targets f && w before r;
      {
        send p, eTell, (file = file,);
      }
      goto Written;
    }
  }
  state Written { }
}

machine Probe {
  var file: File;
  start state Idle {
    on eTell do (t: (file: File)) {
      file = t.file;
      send this, eTurn;
      goto Told;
    }
  }
  state Told {
    defer eTell;
    on eTurn do {
      send file, eRead;
      goto Idle;
    }
  }
}

machine File {
  var n: int;
  start state Ready {
    on eWrite do (w: (n: int)) { n = w.n; }
    on eRead do { assert n == 7; }
  }
}

init-condition forall (w: Writer) :: w.probes == default(set[Probe]);
invariant named: forall (w: Writer) :: !(default(Probe) in w.probes);
invariant writes: forall (w: eWrite) :: inflight w ==> w.n == 7 && exists (f: File) :: w targets f;
invariant tells: forall (t: eTell) :: inflight t ==> t.file != default(File) && exists (p: Probe) :: t targets p;
invariant turns: forall (t: eTurn) :: inflight t ==> exists (p: Probe) :: t targets p && p is Told;
invariant turn_once: forall (t: eTurn, u: eTurn, p: Probe) :: inflight t && inflight u && t targets p && u targets p ==> t == u;
invariant knows: forall (p: Probe) :: p is Told ==> p.file != default(File);
invariant reads: forall (r: eRead) :: inflight r ==> exists (f: File) :: r targets f;
invariant first: forall (t: eTell) :: inflight t && t.file.n != 7 ==> exists (w: eWrite) :: w targets t.file && w before t;
invariant then: forall (p: Probe) :: p is Told && p.file.n != 7 ==> exists (w: eWrite) :: w targets p.file && w before p;
invariant last: forall (r: eRead, f: File) :: inflight r && r targets f && f.n != 7 ==> exists (w: eWrite) :: w targets f && w before r;

test run [main=Writer]: { Writer, Probe, File };
