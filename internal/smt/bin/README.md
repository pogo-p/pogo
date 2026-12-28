`go generate ./internal/smt` puts the pinned cvc5 release for the target platform here (checked against its GitHub
digest), and the build embeds it. The files are not committed; without them pogo looks for cvc5 on PATH.
