package p

import "sync"

// Declarations and expressions of P's proof language: pure functions, init conditions, axioms, invariants (alone or
// in Lemma/Theorem groups) and Proof blocks. pogo verify proves them; pogo check ignores the declarations.

// Proofs is everything a program declares for verification.
type Proofs struct {
	Pures      map[string]*PureDecl
	Invariants []*Invariant // every invariant, grouped ones as group_name, in declaration order
	InvByName  map[string]*Invariant
	Groups     map[string]*InvGroup
	Axioms     []Expr
	Inits      []Expr // init-condition: what holds before anything runs
	Blocks     []*ProofBlock
}

// PureDecl is `pure f(params): T [= body];`: a side-effect-free function, uninterpreted without a body.
type PureDecl struct {
	Pos
	Name   string
	Params []Param
	Ret    Type
	Body   Expr

	compile sync.Once
	value   valueOf // Body compiled, by valued

	verifyOnly Expr // set by typecheck: what in its body, or a body it calls, pogo check can't evaluate; nil if none
}

type Invariant struct {
	Pos
	Name    string
	Body    Expr
	Measure *Measure // declared as a measure, which asks more of each step; typecheck makes its Body
}

// InvGroup is `Lemma name { invariant ... }` or `Theorem name { ... }`.
type InvGroup struct {
	Pos
	Name string
	Invs []*Invariant
}

type ProofBlock struct {
	Pos
	End    Pos    // after its }
	Name   string // "" for none
	NameAt Pos
	Cmds   []*ProveCmd
}

// ProveCmd is `prove goals [using premises] [except excluded];`: each goal is proved inductively assuming the
// premises. Default is `prove default`: P's built-in obligations (every event handled, label bookkeeping).
type ProveCmd struct {
	Pos
	Targets, Using, Except []Expr
	AllGoals, AllUsing     bool
	Default                bool

	// Filled in by resolve.
	Goals, Premises []*Invariant
}

// QuantExpr is `forall (x: T, ...) :: body` or `exists ...`; New limits an event variable to the events sent in
// the current handler so far.
type QuantExpr struct {
	Pos
	Exists, New bool
	Bound       []Param
	Body        Expr
}

// TestExpr is `x is K`: K names a machine, an event or a state, filled in by typecheck.
type TestExpr struct {
	Pos
	X       Expr
	Name    string
	NameAt  Pos
	Machine *MachineDecl // x is a machine of this kind
	State   *StateDecl   // x is in this state (of StateOf)
	StateOf *MachineDecl
	Event   string // x is an event of this kind
}

// TargetsExpr is `e targets m`.
type TargetsExpr struct {
	Pos
	X, Target Expr
}

// FlyingExpr is `inflight e` (sent, not yet received) or, with Sent, `sent e`.
type FlyingExpr struct {
	Pos
	X    Expr
	Sent bool
}

// StartedExpr is `started m`: no goto into the start state of m's machine is in flight to m.
type StartedExpr struct {
	Pos
	X Expr
}

// WaitingExpr is `waiting m`: m is in a receive; with Event, `waiting m for eX`, in one that takes eX.
type WaitingExpr struct {
	Pos
	X       Expr
	Event   string
	EventAt Pos
}

// BeforeExpr is `e before x`: e is in flight, and was sent before x, an event in flight, or before all that x, a machine, sends from now on.
type BeforeExpr struct {
	Pos
	X, Y  Expr
	Event bool // Y is an event; set by typecheck
}

// AssumeStmt is `assume cond[, msg];`: verification takes cond as given from here on.
type AssumeStmt struct {
	Pos
	Cond, Msg Expr
}

func (*QuantExpr) expr()   {}
func (*TestExpr) expr()    {}
func (*TargetsExpr) expr() {}
func (*FlyingExpr) expr()  {}
func (*StartedExpr) expr() {}
func (*WaitingExpr) expr() {}
func (*BeforeExpr) expr()  {}
func (*AssumeStmt) stmt()  {}
