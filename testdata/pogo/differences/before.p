// A sidecar writes its token, then binds its port. The app reads the token once a probe of the port got through. Nothing but the order
// of messages says that the token is there by then: the write was sent before all that led to the read, so the file takes it first.
event eWrite;
event eRead;
event eBind;
event eProbe;
event eProbeOk;
event eGo;

pure file(): File;
pure port(): Port;
pure kubelet(): Kubelet;
pure app(): App;
axiom file() != default(File) && port() != default(Port) && kubelet() != default(Kubelet) && app() != default(App);

machine Sidecar {
  start state Starting {
    entry {
      send file(), eWrite;
      send port(), eBind;
    }
  }
}

machine File {
  var written: bool;
  start state Present {
    on eWrite do { written = true; }
    on eRead do { assert written, "the app read an empty token file"; }
  }
}

machine Port {
  start state Unbound {
    defer eProbe;
    on eBind goto Bound;
  }
  state Bound {
    ignore eBind;
    on eProbe do { send kubelet(), eProbeOk; }
  }
}

machine Kubelet {
  start state Waiting {
    entry { send port(), eProbe; }
    on eProbeOk do { send app(), eGo; }
  }
}

machine App {
  start state Asking {
    on eGo do { send file(), eRead; }
  }
}

init-condition forall (f: File) :: !f.written;

// The write is done, or is on its way and was sent before e, or before all that m sends
pure writtenBefore(e: event): bool = file().written || (exists (w: eWrite) :: w targets file() && w before e);
pure writtenBy(m: machine): bool = file().written || (exists (w: eWrite) :: w targets file() && w before m);

invariant bind: forall (e: eBind) :: inflight e ==> writtenBefore(e);
invariant bound: port() is Bound ==> writtenBy(port());
invariant probed: forall (e: eProbeOk) :: inflight e ==> writtenBefore(e);
invariant go: forall (e: eGo) :: inflight e ==> writtenBefore(e);
invariant read: forall (e: eRead) :: inflight e ==> writtenBefore(e);

invariant toFile: forall (e: event, m: machine) :: inflight e && e targets m && (e is eWrite || e is eRead) ==> m == file();
invariant toPort: forall (e: event, m: machine) :: inflight e && e targets m && (e is eBind || e is eProbe) ==> m == port();
invariant toKubelet: forall (e: eProbeOk, m: machine) :: inflight e && e targets m ==> m == kubelet();
invariant toApp: forall (e: eGo, m: machine) :: inflight e && e targets m ==> m == app();
