# Installing pogo

On Linux and macOS:

```sh
curl -fsSL https://raw.githubusercontent.com/pogo-p/pogo/main/install.sh | sh
```

On Windows, in PowerShell:

```powershell
irm https://raw.githubusercontent.com/pogo-p/pogo/main/install.ps1 | iex
```

`pogo version` shows that it works. Or download a binary from the [releases](https://github.com/pogo-p/pogo/releases), or run
[the image](#the-image). All of these include cvc5, [the solver](#the-solver) that `pogo verify` uses. `go install` doesn't.

## The install scripts

[install.sh](../install.sh) and [install.ps1](../install.ps1) download the latest release, check it against the
release's `checksums.txt` and copy pogo to `~/.local/bin`, or `%LOCALAPPDATA%\Programs\pogo` on Windows.
`POGO_VERSION` picks another release and `POGO_BIN` another directory. Run them again to upgrade.

The macOS and Windows binaries aren't signed with an Apple or Microsoft certificate. The scripts aren't affected, but if
you download a release in a browser, the system may warn or refuse to run it. On macOS, run
`xattr -d com.apple.quarantine pogo`; on Windows, `Unblock-File pogo.exe`.

## Verifying a release

Binaries and images are signed keylessly by the release workflow, so checking them needs no key:

```sh
gh attestation verify pogo_0.3.1_linux_amd64.tar.gz --repo pogo-p/pogo
gh attestation verify oci://ghcr.io/pogo-p/pogo:0.3.1 --repo pogo-p/pogo
cosign verify ghcr.io/pogo-p/pogo:0.3.1 \
  --certificate-identity-regexp '^https://github.com/pogo-p/pogo/\.github/workflows/release\.yml@refs/tags/v' \
  --certificate-oidc-issuer https://token.actions.githubusercontent.com
```

## The image

To run pogo with Docker, from your P project's directory:

```sh
docker run --rm --user "$(id -u):$(id -g)" -v "$PWD:/work" ghcr.io/pogo-p/pogo:0.3.1 check
```

It runs as any user, with cvc5 at `/usr/local/bin/cvc5`. `-v "$PWD:/work"` gives it the working directory's files, and
`--user` lets it write traces there as you; rootless podman needs `--userns keep-id` too.

Build it from a checkout with `podman build -t pogo .` or
`docker build -f Containerfile -t pogo .`; `--platform linux/arm64` cross-compiles without emulation.

## The solver

Release builds and the image include cvc5, the solver `pogo verify` uses. A build without it, such as
`go install`, uses the `cvc5` on your PATH: put [cvc5](https://github.com/cvc5/cvc5/releases) 1.5.0 there yourself. `pogo version`
shows which one runs.

## Licences

pogo is under the [MIT license](../LICENSE). `pogo version --licenses` prints the licences of what a release contains
besides: Go, the Go modules pogo uses, and cvc5. The release archives have them as `THIRD_PARTY_LICENSES.txt`, the image
under `/usr/share/doc/pogo`.
