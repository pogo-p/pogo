// Package net is what waits for the other side: it may come or not, till the program closes its own.
package net

import (
	"context"
	real2 "io"
	real "net"
	"net/netip"
	"time"

	"github.com/pogo-p/pogo/internal/lifecycle/gen/lib/core"
	"github.com/pogo-p/pogo/internal/lifecycle/gen/lib/io"
)

// An end is the program's side: closed for good, or late from a deadline on.
type end struct {
	done, late chan struct{}
	over, due  bool
}

func open() end { return end{done: make(chan struct{}), late: make(chan struct{})} }

func (e *end) Close() error {
	core.Yield(e)
	if e.over {
		return real.ErrClosed
	}
	e.over = true
	close(e.done)
	return nil
}

func (e *end) SetReadDeadline(t time.Time) error {
	core.Yield(e)
	if core.Known(t) { // time.Time{}
		if e.due {
			e.due, e.late = false, make(chan struct{})
		}
	} else if !e.due {
		e.due = true
		close(e.late)
	}
	return nil
}
func (e *end) SetDeadline(t time.Time) error    { return e.SetReadDeadline(t) }
func (e *end) SetWriteDeadline(time.Time) error { return nil }

// wait is for the other side; not nil if it didn't come.
func (e *end) wait() error {
	core.Yield(e)
	if !e.over && !e.due && core.Comes() {
		return nil
	}
	if core.Meets() {
		core.Guess()
	}
	select {
	case <-e.done:
	case <-e.late:
	}
	return real.ErrClosed
}

// both are the two ends of what is only in the program.
type both struct {
	r *io.PipeReader
	w *io.PipeWriter
}

func (b *both) Read(p []byte) (int, error)       { return b.r.Read(p) }
func (b *both) Write(p []byte) (int, error)      { return b.w.Write(p) }
func (b *both) Close() error                     { b.r.Close(); return b.w.Close() }
func (b *both) LocalAddr() real.Addr             { return core.Some[real.Addr]() }
func (b *both) RemoteAddr() real.Addr            { return core.Some[real.Addr]() }
func (b *both) SetDeadline(time.Time) error      { core.Guess(); return nil }
func (b *both) SetReadDeadline(time.Time) error  { core.Guess(); return nil }
func (b *both) SetWriteDeadline(time.Time) error { core.Guess(); return nil }

func Pipe() (real.Conn, real.Conn) {
	r1, w1 := io.Pipe()
	r2, w2 := io.Pipe()
	return &both{r1, w2}, &both{r2, w1}
}

type conn struct{ end }

func (c *conn) Read(b []byte) (int, error) {
	if err := c.wait(); err != nil {
		return 0, err
	}
	core.Fill(b, true)
	return core.Some[int](), core.Some[error]()
}
func (c *conn) Write([]byte) (int, error) {
	core.Returns()
	return core.Some[int](), core.Some[error]()
}
func (c *conn) LocalAddr() real.Addr  { return core.Some[real.Addr]() }
func (c *conn) RemoteAddr() real.Addr { return core.Some[real.Addr]() }

type (
	TCPConn  struct{ conn }
	UnixConn struct{ conn }
	UDPConn  struct{ conn }
	IPConn   struct{ conn }
)

func (c *UDPConn) ReadFrom(b []byte) (int, real.Addr, error) {
	n, err := c.Read(b)
	return n, core.Some[real.Addr](), err
}
func (c *UDPConn) ReadFromUDP(b []byte) (int, *real.UDPAddr, error) {
	n, err := c.Read(b)
	return n, core.Some[*real.UDPAddr](), err
}
func (c *TCPConn) ReadFrom(r real2.Reader) (int64, error) { return io.Copy(c, r) }
func (c *TCPConn) WriteTo(w real2.Writer) (int64, error)  { return io.Copy(w, c) }
func (c *TCPConn) CloseRead() error                       { return c.Close() }

func (c *UDPConn) ReadFromUDPAddrPort(b []byte) (int, netip.AddrPort, error) {
	n, err := c.Read(b)
	return n, core.Some[netip.AddrPort](), err
}
func (c *UDPConn) ReadMsgUDP(b, _ []byte) (int, int, int, *real.UDPAddr, error) {
	n, err := c.Read(b)
	return n, core.Some[int](), core.Some[int](), core.Some[*real.UDPAddr](), err
}
func (c *UDPConn) ReadMsgUDPAddrPort(b, _ []byte) (int, int, int, netip.AddrPort, error) {
	n, err := c.Read(b)
	return n, core.Some[int](), core.Some[int](), core.Some[netip.AddrPort](), err
}
func (c *UnixConn) ReadFrom(b []byte) (int, real.Addr, error) {
	n, err := c.Read(b)
	return n, core.Some[real.Addr](), err
}
func (c *UnixConn) ReadFromUnix(b []byte) (int, *real.UnixAddr, error) {
	n, err := c.Read(b)
	return n, core.Some[*real.UnixAddr](), err
}
func (c *UnixConn) ReadMsgUnix(b, _ []byte) (int, int, int, *real.UnixAddr, error) {
	n, err := c.Read(b)
	return n, core.Some[int](), core.Some[int](), core.Some[*real.UnixAddr](), err
}
func (c *UnixConn) CloseRead() error { return c.Close() }

func (c *IPConn) ReadFrom(b []byte) (int, real.Addr, error) {
	n, err := c.Read(b)
	return n, core.Some[real.Addr](), err
}
func (c *IPConn) ReadFromIP(b []byte) (int, *real.IPAddr, error) {
	n, err := c.Read(b)
	return n, core.Some[*real.IPAddr](), err
}
func (c *IPConn) ReadMsgIP(b, _ []byte) (int, int, int, *real.IPAddr, error) {
	n, err := c.Read(b)
	return n, core.Some[int](), core.Some[int](), core.Some[*real.IPAddr](), err
}

func (c *UDPConn) WriteTo([]byte, real.Addr) (int, error) {
	core.Returns()
	return core.Some[int](), core.Some[error]()
}

type listener struct{ end }

func (l *listener) Addr() real.Addr { return core.Some[real.Addr]() }

type (
	TCPListener  struct{ listener }
	UnixListener struct{ listener }
)

func (l *TCPListener) AcceptTCP() (*TCPConn, error) {
	if err := l.wait(); err != nil {
		return nil, err
	}
	return &TCPConn{conn{open()}}, nil
}
func (l *TCPListener) Accept() (real.Conn, error) { return either(l.AcceptTCP()) }
func (l *UnixListener) AcceptUnix() (*UnixConn, error) {
	if err := l.wait(); err != nil {
		return nil, err
	}
	return &UnixConn{conn{open()}}, nil
}
func (l *UnixListener) Accept() (real.Conn, error) { return either(l.AcceptUnix()) }

func either(c any, err error) (real.Conn, error) {
	if err != nil {
		return nil, err
	}
	return c.(real.Conn), nil
}

type failed struct{ _ int }

func (*failed) Error() string { return "" }

func Listen(network, _ string) (real.Listener, error) {
	if core.Maybe() {
		return core.Some[real.Listener](), &failed{}
	}
	var l any = &TCPListener{listener{open()}}
	if network == "unix" {
		l = &UnixListener{listener{open()}}
	}
	return l.(real.Listener), nil
}
func ListenTCP(string, *real.TCPAddr) (*TCPListener, error) {
	if core.Maybe() {
		return core.Some[*TCPListener](), &failed{}
	}
	return &TCPListener{listener{open()}}, nil
}
func ListenUnix(string, *real.UnixAddr) (*UnixListener, error) {
	if core.Maybe() {
		return core.Some[*UnixListener](), &failed{}
	}
	return &UnixListener{listener{open()}}, nil
}
func ListenUDP(string, *real.UDPAddr) (*UDPConn, error) {
	if core.Maybe() {
		return core.Some[*UDPConn](), &failed{}
	}
	return &UDPConn{conn{open()}}, nil
}
func ListenPacket(string, string) (real.PacketConn, error) {
	if core.Maybe() {
		return core.Some[real.PacketConn](), &failed{}
	}
	var c any = &UDPConn{conn{open()}}
	return c.(real.PacketConn), nil
}

func ListenConfig_Listen(_ *real.ListenConfig, _ context.Context, network, a string) (real.Listener, error) {
	return Listen(network, a)
}
func ListenConfig_ListenPacket(_ *real.ListenConfig, _ context.Context, network, a string) (real.PacketConn, error) {
	return ListenPacket(network, a)
}

func Dial(network, _ string) (real.Conn, error) {
	if core.Maybe() {
		return core.Some[real.Conn](), &failed{}
	}
	var c any = &TCPConn{conn{open()}}
	switch network {
	case "udp":
		c = &UDPConn{conn{open()}}
	case "unix":
		c = &UnixConn{conn{open()}}
	}
	return c.(real.Conn), nil
}
func DialTimeout(network, a string, _ time.Duration) (real.Conn, error) { return Dial(network, a) }
func DialTCP(string, *real.TCPAddr, *real.TCPAddr) (*TCPConn, error) {
	if core.Maybe() {
		return core.Some[*TCPConn](), &failed{}
	}
	return &TCPConn{conn{open()}}, nil
}
func DialUnix(string, *real.UnixAddr, *real.UnixAddr) (*UnixConn, error) {
	if core.Maybe() {
		return core.Some[*UnixConn](), &failed{}
	}
	return &UnixConn{conn{open()}}, nil
}
func ListenIP(string, *real.IPAddr) (*IPConn, error) {
	if core.Maybe() {
		return core.Some[*IPConn](), &failed{}
	}
	return &IPConn{conn{open()}}, nil
}
func DialIP(string, *real.IPAddr, *real.IPAddr) (*IPConn, error) { return ListenIP("", nil) }
func ListenMulticastUDP(string, *real.Interface, *real.UDPAddr) (*UDPConn, error) {
	return ListenUDP("", nil)
}
func ListenUnixgram(string, *real.UnixAddr) (*UnixConn, error)         { return DialUnix("", nil, nil) }
func DialUDP(string, *real.UDPAddr, *real.UDPAddr) (*UDPConn, error)   { return ListenUDP("", nil) }
func Dialer_Dial(_ *real.Dialer, network, a string) (real.Conn, error) { return Dial(network, a) }
func reach(ctx context.Context) error {
	_, err := real.DefaultResolver.LookupHost(ctx, "") // a call outside with ctx
	return err
}
func Dialer_DialContext(_ *real.Dialer, ctx context.Context, network, a string) (real.Conn, error) {
	if err := reach(ctx); err != nil {
		return core.Some[real.Conn](), err
	}
	return Dial(network, a)
}
func Dialer_DialTCP(_ *real.Dialer, ctx context.Context, _ string, _, _ netip.AddrPort) (*TCPConn, error) {
	if err := reach(ctx); err != nil {
		return core.Some[*TCPConn](), err
	}
	return DialTCP("", nil, nil)
}
func Dialer_DialUDP(_ *real.Dialer, ctx context.Context, _ string, _, _ netip.AddrPort) (*UDPConn, error) {
	if err := reach(ctx); err != nil {
		return core.Some[*UDPConn](), err
	}
	return DialUDP("", nil, nil)
}
func Dialer_DialIP(_ *real.Dialer, ctx context.Context, _ string, _, _ netip.Addr) (*IPConn, error) {
	if err := reach(ctx); err != nil {
		return core.Some[*IPConn](), err
	}
	return DialIP("", nil, nil)
}
func Dialer_DialUnix(_ *real.Dialer, ctx context.Context, _ string, _, _ *real.UnixAddr) (*UnixConn, error) {
	if err := reach(ctx); err != nil {
		return core.Some[*UnixConn](), err
	}
	return DialUnix("", nil, nil)
}
