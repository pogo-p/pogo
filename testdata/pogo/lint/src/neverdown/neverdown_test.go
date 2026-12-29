package neverdown

import (
	"net/http"
	"testing"
)

func TestServe(*testing.T) { _ = new(http.Server).Close() }
