package goctx

import "testing"

func TestF(*testing.T) { go func() {}() }
