package main

import (
	"context"
	"log"
	"os"
	"os/signal"
)

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt)
	defer stop()
	_ = ctx
	if len(os.Args) > 5 {
		log.Fatal("x")
	}
	os.Exit(0)
}
