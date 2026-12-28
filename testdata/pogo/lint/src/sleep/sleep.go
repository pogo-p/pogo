package sleep

import "time"

func f() {
	time.Sleep(time.Second) // want `time.Sleep ignores ctx`
	_ = time.NewTimer(time.Second)
}
