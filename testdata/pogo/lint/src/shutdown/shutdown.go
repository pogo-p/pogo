package shutdown

import (
	"log"
	"os"
	"os/signal"
)

func f() {
	signal.Notify(nil) // want `signal handling outside func main`
	os.Exit(1)         // want `os.Exit outside func main`
	log.Fatal("x")     // want `log.Fatal outside func main`
	log.Fatalf("x")    // want `log.Fatalf outside func main`
	log.Default().Fatalln("x") // want `log.Fatalln outside func main`
	log.Print("fine")
}
