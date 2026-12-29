package servers

import (
	"context"
	"net/http"
	"time"
)

func serve(ctx context.Context, srv *http.Server) error {
	errc := make(chan error, 1)
	go func() { errc <- srv.ListenAndServe() }()
	go srv.Serve(nil)
	go http.ListenAndServe(":0", nil) // want `goroutine without a context.Context`
	select {
	case err := <-errc:
		return err
	case <-ctx.Done():
	}
	sctx, cancel := context.WithTimeout(context.Background(), time.Second)
	defer cancel()
	return srv.Shutdown(sctx)
}
