package ctxroot

import "context"

func use(context.Context) {}

func f() {
	use(context.Background()) // want `context.Background outside func main`
	use(context.TODO())       // want `context.TODO outside func main`
}

func main() {
	use(context.Background()) // want `context.Background outside func main`
}
