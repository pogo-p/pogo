// Package log is those of the library's functions that don't come back, short.
package log

func Panic(...any)          { panic("") }
func Panicf(string, ...any) { panic("") }
func Panicln(...any)        { panic("") }

func Logger_Panic(any, ...any)          { panic("") }
func Logger_Panicf(any, string, ...any) { panic("") }
func Logger_Panicln(any, ...any)        { panic("") }
