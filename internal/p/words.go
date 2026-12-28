package p

// Word is a name, keyword or sign in a P file. Comments, strings and numbers aren't.
type Word struct {
	Text string
	Pos  Pos
}

// Words are the words of src, which needn't compile.
func Words(src Source) (out []Word, err error) {
	defer catch(&err)
	for _, t := range lex(src.Name, src.Text, func(e *Error) { panic(e) }) {
		if t.kind == tIdent || t.kind == tPunct {
			out = append(out, Word{t.text, t.pos})
		}
	}
	return out, nil
}
