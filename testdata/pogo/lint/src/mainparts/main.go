package main

import (
	"context"
	"log"
	"os"
	"os/signal"
)

func use(context.Context) {}

func main() {
	start := run
	if len(os.Args) > 5 { // a ctx here is none that run could be given
		use(context.Background())
		start = other
	}
	if err := start(); err != nil {
		log.Fatal(err)
	}
	go loose()
}

// only main uses it, so it is a part of main; but os.Exit would skip its defers
func run() error {
	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt)
	defer stop()
	defer use(context.Background())
	has(ctx)
	hasNot()
	if len(os.Args) > 6 {
		os.Exit(1) // want `os.Exit outside func main`
	}
	return nil
}

func other() error { return deeper() }

func deeper() error {
	use(context.Background())
	signal.Notify(nil)
	return nil
}

// its caller has a ctx
func has(ctx context.Context) {
	use(context.Background()) // want `context.Background outside func main`
}

func hasNot() {
	use(context.Background()) // want `context.Background outside func main`
}

// runs beside main, so main's stop doesn't reach it
func loose() {
	use(context.Background()) // want `context.Background outside func main`
	signal.Notify(nil)        // want `signal handling outside func main`
}

// not only main uses it
func shared() {
	use(context.Background()) // want `context.Background outside func main`
	signal.Notify(nil)        // want `signal handling outside func main`
}

type server struct{}

func (server) serve() {
	shared()
	signal.Notify(nil) // want `signal handling outside func main`
}

var _ = func() int { early(); return 0 }()

func early() {
	use(context.TODO()) // want `context.TODO outside func main`
}
