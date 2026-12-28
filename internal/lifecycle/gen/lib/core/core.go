// Package core is what the model builds in, besides go, channels, select and panics. A goroutine runs alone from one of the
// waits here (or a channel operation) to the next. The library in Go around it names what it is about to touch in a
// Yield first: what lies between two waits, no other goroutine sees half done.
package core

func Await(p *int)             {}               // blocks until *p is 0
func Yield(p any)              {}               // others may come first; p is what they could change
func Ending(c <-chan struct{}) {}               // before a Cancel
func Count(p *int)             {}               // others may come first if *p is 0; else what they do comes to the same later
func Signal()                  {}               // blocks until the stop signal, which may come any time
func Other()                   {}               // blocks until something else comes, which it may until the stop signal does
func Answer(c <-chan struct{}) {}               // a call outside that hangs until c is closed
func Work(c <-chan struct{})   {}               // a call outside that is lost when main returns before it is over, unless c is closed: see work.go
func Goexit()                  {}               // the goroutine ends, once it ran what it deferred
func Maybe() bool              { return false } // either, and in the end both
func Comes() bool              { return false } // Maybe, of an answer from outside: yes where the program says that the call returns
func Exit()                    {}               // the process ends
func Requests() int            { return 0 }     // how many requests there are at once
func Raised() bool             { return false } // this search has more than few of what may come any number of times
func Meets() bool              { return false } // the program listens and dials: the other side may be its own
func Guess()                   {}               // from here on it may be a way that there isn't
func Few()                     {}               // and here there might have been more
func Returns()                 {}               // a call outside that may hang, but is taken to return

// A context's channel: closed when it or one it is under is.

func Under(c <-chan struct{}) chan struct{} { return nil }
func Cancel(c <-chan struct{}) bool         { return false } // ends it; whether some under it may not know yet
func Settled(c <-chan struct{})             {}               // now all know
func Came(p any)                            {}               // what p says was waited for
func Ended(c <-chan struct{}) int           { return 0 }     // 0: not yet, 1: cancelled, 2: its time was up

// A clock sends on c, or ends the context c.

const (
	Off = iota
	Once
	Again
	Deadline
	Stop // the stop signal ends it
	May  // what is outside ends it some time, which is taken for granted
)

func Arm(c any, how int) {}
func Armed(c any) bool   { return false }

func Some[T any]() (v T)    { return } // a value from outside
func Fill(v any, sure bool) {}         // writes what v points to or lists: from outside if sure, or nobody knows what

// Of a list in x:

func Len(x any) int        { return 0 }
func Swap(x any, i, j int) {}

func Wraps(format string, i int) bool { return false } // argument i has a %w in it

// What is known of a value: its type, or not even that it is from outside.

func Known(v any) bool        { return true }
func Owned(p any) bool        { return true } // p points to what the program or lib made
func Forgotten(v any) bool    { return false }
func Like[T any](v any) (t T) { return } // something made of v: as little known

// Fatal is what a panic with it ends the process for: nothing recovers from it.
type Fatal string
