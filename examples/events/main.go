// Command events sends the changes of a few accounts to a receiver that fails now and then, with a queue and four workers.
package main

import (
	"context"
	"errors"
	"fmt"
	"math/rand/v2"
	"time"
)

func main() {
	q := NewQueue(func(_ context.Context, e Event) error {
		time.Sleep(time.Duration(rand.IntN(20)) * time.Millisecond) //nolint:gosec // not a secret
		if rand.IntN(10) == 0 {                                     //nolint:gosec // not a secret
			return errors.New("the receiver is busy")
		}
		fmt.Println(e.Account, e.ID)
		return nil
	})
	go func() {
		for id := range 20 {
			for _, account := range []string{"alice", "bob", "carol"} {
				_ = q.Publish(Event{Account: account, ID: id})
			}
		}
		q.Close()
	}()
	q.Run(context.Background(), 4)
}
