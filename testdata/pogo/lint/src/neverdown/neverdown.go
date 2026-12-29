package neverdown

import "net/http"

func serve(srv *http.Server) {
	go srv.ListenAndServe() // want `goroutine without a context.Context`
}
