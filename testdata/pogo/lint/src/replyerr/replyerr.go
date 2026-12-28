package replyerr

import "encoding/json"

type listing struct {
	RetCode int    `json:"retCode"` // want `RetCode is decoded but never read`
	RetMsg  string `json:"retMsg"`
	Result  struct {
		List []string `json:"list"`
	} `json:"result"`
}

type envelope[T any] struct {
	Code string `json:"code"` // want `Code is decoded but never read`
	Msg  string `json:"msg"`
	Data []T    `json:"data"`
}

type flagged struct {
	OK   bool     `json:"ok"` // want `OK is decoded but never read`
	Data []string `json:"data"`
}

type read struct {
	Err_msg string   `json:"error_message"`
	Code    int      `json:"error_code"`
	Data    []string `json:"data"`
}

// a currency's code
type currency struct {
	Code string `json:"code"`
	Rate string `json:"rate"`
}

// a reply this code writes
type answer struct {
	Error string `json:"error"`
	Data  string `json:"data"`
}

type line struct {
	Error string `json:"error"`
	Text  string `json:"text"`
}

func lines() string { return []*line{{Text: "x"}}[0].Text }

// another package may read it
type Reply struct {
	Error string   `json:"error"`
	Data  []string `json:"data"`
}

// nothing reads its data either
type ignored struct {
	Error string `json:"error"`
	Data  string `json:"data"`
}

func decode[T any](b []byte) (v T) {
	_ = json.Unmarshal(b, &v)
	return v
}

func use(b []byte) ([]string, string) {
	l, e, f, r := decode[listing](b), decode[envelope[string]](b), decode[flagged](b), decode[read](b)
	if r.Code != 0 {
		return nil, ""
	}
	_ = decode[ignored](b)
	a := answer{Data: "x"}
	return append(append(append(append(l.Result.List, e.Data...), f.Data...), r.Data...), decode[Reply](b).Data...), decode[currency](b).Rate + a.Data
}
