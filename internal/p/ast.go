package p

import (
	"cmp"
	"maps"
	"slices"
	"sync"
)

// Every node embeds Pos, which also gives it pos() for error messages.
func (p Pos) pos() Pos { return p }

type Node interface{ pos() Pos }

// ---- Types ----

type Type interface {
	Node
	typ()
}

// NamedType is a primitive (int bool float string event machine any data) or a declared name; resolve fills in
// Enum or Alias for declared enums and type aliases. Machine names stay as they are (machine references).
type NamedType struct {
	Pos
	Name  string
	Enum  *EnumDecl
	Alias Type
	Iface *InterfaceDecl // an interface name: any machine bound to it
}
type SeqType struct {
	Pos
	Elem Type
}
type SetType struct {
	Pos
	Elem Type
}
type MapType struct {
	Pos
	Key, Val Type
}
type TupleType struct {
	Pos
	Names []string // nil for an unnamed tuple
	At    []Pos    // where each name is
	Elems []Type
}

// ForeignType is `type T;`: values come from foreign functions implemented in Go.
type ForeignType struct {
	Pos
	Name string
}

func (*ForeignType) typ() {}
func (*NamedType) typ()   {}
func (*SeqType) typ()     {}
func (*SetType) typ()     {}
func (*MapType) typ()     {}
func (*TupleType) typ()   {}

// ---- Declarations ----

// Program is every declaration of the loaded files. The maps are for lookup; Machines keeps declaration order so
// resolve errors and spec notification never depend on map order.
type Program struct {
	Types       map[string]Type
	Enums       map[string]*EnumDecl
	EnumElem    map[string]*EnumDecl // element name -> its enum
	typeAt      map[string]Pos       // where each type's name is
	Events      map[string]*EventDecl
	Funs        map[string]*FunDecl
	MachineByID map[string]*MachineDecl
	Machines    []*MachineDecl // machines and specs, in declaration order
	Modules     map[string]*ModuleDecl
	Interfaces  map[string]*InterfaceDecl
	foreign     map[string]ForeignFunc // Go implementations of foreign functions
	clashes     []error                // keywords used as names, gathered across files so one run lists them all
	Params      map[string]*ParamDecl  // global test parameters
	Tests       []*TestDecl            // tests and implementations as declared; Checks expands parameterised ones
	dflt        *TestDecl              // what runs when there are no tests
	Proofs      Proofs                 // what pogo verify proves
	Warnings    []Warning              // lint findings from parsing; the program still loads
	srcs        []Source               // the files parsed, for a probe to parse again with a fact added
	tys         map[Expr]*ty           // every checked expression's type, for the verifier
	specOnly    map[string]bool        // events that are announced and sent to no machine
	nparts      int                    // machines, states, handlers and receive cases, numbered for activity coverage
	globalRecvs []recvCase             // receive cases in global functions
	codePures   map[*PureDecl]bool     // the pure functions code (not a proof) calls
	tol         *tolerance             // set while analysing; nil: the first error ends the work
	started     bool                   // a proof uses started, so the bookkeeping counts start gotos
	ordered     bool                   // a rule uses before, so proofs and replays keep which messages were sent before which
	unprovable  error                  // a proof calls a function that does more than compute: Verify's to report

	choosesFairly bool            // some choose names the values a fair run takes
	unordered     map[string]bool // files marked unorderedMark
	reduced       map[string]bool // files marked ReducedMark
	mirrors       map[string]bool // machines marked mirrorsMark
	tellsApart    bool            // code may tell machines of a kind apart: see alike.go
	tablesName    bool            // so does a pure function without a body, by its table of values
	deadMarked    sync.Once       // markDead has run: only exhaustive searches need it
	compileOnce   [modes]sync.Once
}

// Warning is a finding that doesn't stop the program from loading.
type Warning struct {
	Pos
	Msg  string
	Hint string // the edit that fixes it, if one is known
}

func (w Warning) String() string {
	s := w.Pos.String() + ": warning: " + w.Msg
	if w.Hint != "" {
		s += "; " + w.Hint
	}
	return s
}

// InterfaceDecl is `interface I(T) receives e, ...;`: a name `new` creates through the test's module bindings.
type InterfaceDecl struct {
	Pos
	Name       string
	Payload    Type     // nil for ()
	Receives   []string // nil: every event (no receives clause)
	ReceivesAt []Pos
}

// ParamDecl is a global `param name: T;`, set per expanded test.
type ParamDecl struct {
	Pos
	Name  string
	Type  Type
	Index int // into TestDecl.Params, in declaration order
}

type EnumDecl struct {
	Pos
	Name   string
	Elems  []string
	At     []Pos // where each element is
	Values []int64
}

// Default is the index of the enum's default element, its lowest value, as P has it.
func (d *EnumDecl) Default() int { return slices.Index(d.Values, slices.Min(d.Values)) }

type EventDecl struct {
	Pos
	Name    string
	Payload Type // nil: no payload
}

type Param struct {
	At   Pos
	Name string
	Type Type
	Slot int // filled by resolve: index into the call's frame
	as   string
}

// local is the name that tells a frame's local apart from its others: as, which resolve gives a receive case's
// variable with the name of one around it, or else its own.
func (p Param) local() string { return cmp.Or(p.as, p.Name) }

// FunDecl is a function, or a handler body (entry, exit, do, goto's with, a receive case): those are anonymous
// with at most one parameter, the event payload. A handler naming a function (`entry Init;`) is parsed as a FunDecl
// with only Name set, and resolve swaps in the declared one.
type FunDecl struct {
	Pos
	End    Pos // after the body, or the parameters if there is none
	Name   string
	Params []Param
	Ret    Type // nil: no result
	Body   *Block
	Locals int          // frame slots for params and vars, its receive cases' included (they share the frame)
	code   [modes]*code // it compiled; nil until compiled has run
	part   int          // a receive case's function: its index in a run's activity hits
	news   []*NewExpr   // in its body
	calls  []*FunDecl

	// Foreign is a foreign function's registry name (F, or Machine.F inside a machine); it has no body.
	Foreign string

	// A foreign function's contract, for the verifier: `return (x: T);` names the result, which ensures may use.
	RetName           string
	RetAt             Pos
	Requires, Ensures []Expr
}

type MachineDecl struct {
	Pos
	End         Pos // after its }
	Name        string
	Spec        bool
	Scenario    bool // a coverage monitor: attached to every test, never a liveness bug
	Observes    []string
	ObservesAt  []Pos
	Receives    []string // nil: every event (no receives clause)
	ReceivesAt  []Pos
	Vars        []*VarStmt
	Funs        map[string]*FunDecl
	States      []*StateDecl // declaration order
	StateByName map[string]*StateDecl
	Start       *StateDecl
	quiet       bool       // starting it sends, creates and announces nothing
	reentered   bool       // a goto leads into Start, so `started` can't tell its start entry ran
	part        int        // index in a run's activity hits
	recvs       []recvCase // receive cases in its own code, for activity coverage
	fields      []string   // Vars' names as declared: a variable's slot is its index
	defaults    []Value    // what each starts as, shared by every machine
}

type StateDecl struct {
	Pos
	End         Pos // after its }
	Name        string
	Hot, Cold   bool
	Entry, Exit *FunDecl
	loops       bool                   // a spec's: hot, or a run may come back to it after a hot one
	back        []*StateDecl           // the states its entry's gotos close a loop of gotos into
	rings       bool                   // it is on a loop of gotos that needs no event
	reads       slotSet                // its machine's variables, by slot, that code may read before writing them once it waits
	readsIn     slotSet                // and from its entry on
	readings    map[readingOf]*reading // what its code reads, by function: see dead.go
	On          map[string]*Trans      // event -> what this state does with it
	OnAt        map[string]Pos         // where each event is named
	Null        *Trans                 // `on null`: runs when no queued event can be taken
	part        int
}

// on is what the state does with ev, which may be the null event; nil if it says nothing of it.
func (s *StateDecl) on(ev string) *Trans {
	if ev == nullEvent {
		return s.Null
	}
	return s.On[ev]
}

// transitions is the state's handlers, each once (on e1, e2 shares one), by event with null last.
func (s *StateDecl) transitions() []*Trans {
	var out []*Trans
	for _, e := range slices.Sorted(maps.Keys(s.On)) {
		if !slices.Contains(out, s.On[e]) {
			out = append(out, s.On[e])
		}
	}
	if s.Null != nil {
		out = append(out, s.Null)
	}
	return out
}

type TransKind int

const (
	Do TransKind = iota
	Goto
	Defer
	Ignore
)

type Trans struct {
	Pos
	Kind   TransKind
	Goto   string // Goto: the target state's name
	GotoAt Pos
	Target *StateDecl // Goto: filled in by resolve
	Fun    *FunDecl   // Do: the handler; Goto: its with body, or nil
	part   int
	quiet  bool // its code sends, creates and announces nothing
}

type ModuleDecl struct {
	Pos
	Name    string
	Binds   []Bind
	Asserts []string // specs asserted inside the module expression
}

// Bind is one module-expression entry: a machine inside {...} (optionally `Machine -> Interface`, where the
// interface may be a machine's name), or a bare name elsewhere, which may name a module.
type Bind struct {
	Name, Iface string
	Bare        bool
}

type TestDecl struct {
	Pos
	Name    string
	Short   string // Name without the parameters that have only one value; "" if the test has none
	Main    string
	Asserts []string
	Binds   []Bind
	Param   *ParamTest // a parameterised test, which Checks expands; nil in each test it yields

	// Filled in by resolve.
	Params    []Value                 // every global param's value, by ParamDecl.Index
	Bindings  map[string]*MachineDecl // interface or machine name -> the machine `new` of it creates
	Specs     []*MachineDecl          // asserted specs, checked for safety and liveness
	Scenarios []*MachineDecl          // every scenario, in declaration order: coverage only
}

// creates is the machine e creates in t, which may bind another to its name; nil: an interface t binds none to.
func (t *TestDecl) creates(e *NewExpr) *MachineDecl { return cmp.Or(t.Bindings[e.Machine], e.M) }

// ParamTest is the `param (...) assume e (N wise)` part of a test.
type ParamTest struct {
	Domain []ParamDomain
	Assume Expr // nil: every assignment
	Twise  int  // 0: every assignment; else the t-wise covering subset
}

// ParamDomain is `name in [v, ...]` in a parameterised test.
type ParamDomain struct {
	Name   string
	Values []Value
}

// ---- Statements ----

type Stmt interface {
	Node
	stmt()
}

type Block struct {
	Pos
	Stmts []Stmt
}
type VarStmt struct {
	Pos
	Names []string
	At    []Pos // where each name is
	Type  Type
	Slots []int // filled by resolve: each name's frame slot
	as    []string
}

func (s *VarStmt) local(i int) string { return cmp.Or(s.as[i], s.Names[i]) }

type AssignStmt struct {
	Pos
	LHS, RHS Expr
}

// InsertStmt is `c += (k, v)` (seq insert at k, map put) or `c += (x)` (set add, Val nil).
type InsertStmt struct {
	Pos
	Coll, Key, Val Expr
}

// RemoveStmt is `c -= k`: seq index, set element or map key.
type RemoveStmt struct {
	Pos
	Coll, Key Expr
}
type IfStmt struct {
	Pos
	Cond Expr
	Then Stmt
	Else Stmt
}
type WhileStmt struct {
	Pos
	Cond Expr
	Body Stmt
}
type ForeachStmt struct {
	Pos
	Item       *IdentExpr // a declared local or machine var, assigned each element
	Coll       Expr
	Body       Stmt
	Invariants []Expr // loop invariants, for the verifier
	UsesOld    bool   // its invariants read old(x): the state it began in is kept
}
type BreakStmt struct{ Pos }
type ContinueStmt struct{ Pos }
type ReturnStmt struct {
	Pos
	X Expr
}
type AssertStmt struct {
	Pos
	Cond, Msg Expr
}
type PrintStmt struct {
	Pos
	X Expr
}

// Payload is nil for none; the parser packs several arguments into one TupleExpr, as P does.
type SendStmt struct {
	Pos
	Target, Event, Payload Expr
}
type AnnounceStmt struct {
	Pos
	Event, Payload Expr
}
type RaiseStmt struct {
	Pos
	Event, Payload Expr
}
type GotoStmt struct {
	Pos
	State   string
	StateAt Pos
	Target  *StateDecl // filled in by resolve
	Payload Expr
}
type ExprStmt struct {
	Pos
	X Expr
}
type RecvCase struct {
	Events []string
	At     []Pos
	Fun    *FunDecl
}
type ReceiveStmt struct {
	Pos
	Cases []RecvCase
}

func (*Block) stmt()        {}
func (*VarStmt) stmt()      {}
func (*AssignStmt) stmt()   {}
func (*InsertStmt) stmt()   {}
func (*RemoveStmt) stmt()   {}
func (*IfStmt) stmt()       {}
func (*WhileStmt) stmt()    {}
func (*ForeachStmt) stmt()  {}
func (*BreakStmt) stmt()    {}
func (*ContinueStmt) stmt() {}
func (*ReturnStmt) stmt()   {}
func (*AssertStmt) stmt()   {}
func (*PrintStmt) stmt()    {}
func (*SendStmt) stmt()     {}
func (*AnnounceStmt) stmt() {}
func (*RaiseStmt) stmt()    {}
func (*GotoStmt) stmt()     {}
func (*ExprStmt) stmt()     {}
func (*ReceiveStmt) stmt()  {}

// ---- Expressions ----

type Expr interface {
	Node
	expr()
}

type LitExpr struct {
	Pos
	V Value
}

// IdentExpr is a local, a machine variable, an enum element or an event; resolve sets Kind (and Const for the last
// two) so the interpreter never searches scopes.
type IdentExpr struct {
	Pos
	Name  string
	Kind  IdentKind
	Const Value
	Param int // GlobalParam: index into TestDecl.Params
	Slot  int // Local: index into the frame; MachineVar: into MachineDecl.fields
	as    string
}

func (e *IdentExpr) local() string { return cmp.Or(e.as, e.Name) }

type IdentKind int

const (
	Unresolved IdentKind = iota // resolve never left one: the interpreter fails loudly on it
	Local
	MachineVar
	Constant    // enum element or event
	GlobalParam // a test parameter
	Bound       // a quantified variable
	SpecRef     // a spec named in a proof: its variables are Spec.var
)

type ThisExpr struct{ Pos }
type NondetExpr struct {
	Pos
	Fair bool
}
type TupleExpr struct {
	Pos
	Names  []string // nil for an unnamed tuple
	At     []Pos    // where each name is
	Elems  []Expr
	Packed bool       // several payload arguments packed by the parser, not a written tuple
	As     *TupleType // filled in by typecheck: the type of what it is given to, where that is written
}
type FieldExpr struct {
	Pos
	X    Expr
	Name string

	// Proof expressions only, filled in by typecheck: a machine's variable, a spec's, or an event's payload field.
	Machine, Spec *MachineDecl
	Slot          int // of that variable
	Event         string
}
type TupleIdxExpr struct {
	Pos
	X   Expr
	Idx int
}
type IndexExpr struct {
	Pos
	X, Idx Expr
}
type UnaryExpr struct {
	Pos
	Op string
	X  Expr
}
type BinaryExpr struct {
	Pos
	Op   string
	X, Y Expr
}

// CallExpr is a user function (Fun, filled in by resolve) or a builtin: sizeof keys values choose format.
type CallExpr struct {
	Pos
	Name string
	Fun  *FunDecl
	Pure *PureDecl // a pure function, which only proofs can use
	Args []Expr
	Old  bool // old(x) in a foreach invariant: x as the loop began
}
type NewExpr struct {
	Pos
	Machine string
	NameAt  Pos
	M       *MachineDecl   // filled in by resolve: the machine named...
	Iface   *InterfaceDecl // ...or the interface, bound per test
	Payload Expr
}
type DefaultExpr struct {
	Pos
	T Type
}
type CastExpr struct {
	Pos
	X  Expr
	T  Type
	To bool // `to` converts numbers and enums; `as` only checks the value's type
}

func (*LitExpr) expr()      {}
func (*IdentExpr) expr()    {}
func (*ThisExpr) expr()     {}
func (*NondetExpr) expr()   {}
func (*TupleExpr) expr()    {}
func (*FieldExpr) expr()    {}
func (*TupleIdxExpr) expr() {}
func (*IndexExpr) expr()    {}
func (*UnaryExpr) expr()    {}
func (*BinaryExpr) expr()   {}
func (*CallExpr) expr()     {}
func (*NewExpr) expr()      {}
func (*DefaultExpr) expr()  {}
func (*CastExpr) expr()     {}
