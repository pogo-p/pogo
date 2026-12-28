# pogo with cvc5 beside it: podman build -t pogo . (docker build -f Containerfile -t pogo .); --platform linux/arm64 cross-compiles.
# The base images are pinned by digest, so a moved tag can't change a build: update the tag and its digest together.
FROM --platform=$BUILDPLATFORM docker.io/library/golang:1.27.5@sha256:3e9fdd830830e9c6005d172aefd8a14aa1fd193c9975c6cb244b7810173f6d1a AS build
ARG TARGETOS TARGETARCH VERSION=dev
WORKDIR /src
COPY go.mod go.sum ./
RUN go mod download
COPY . .
# fetch runs on the build host and fetches the target's cvc5 (go generate would build it for the target).
# The image runs cvc5 from /usr/local/bin, not unpacked into a per-user cache, so any --user works.
RUN go build -o /fetch internal/smt/fetch.go && rm -f internal/smt/bin/cvc5-* \
    && (cd internal/smt && GOOS=$TARGETOS GOARCH=$TARGETARCH /fetch) \
    && gzip -dc internal/smt/bin/cvc5-$TARGETOS-$TARGETARCH.gz >/cvc5 && chmod 0755 /cvc5 \
    && rm internal/smt/bin/cvc5-$TARGETOS-$TARGETARCH.* \
    && cat cmd/pogo/licenses.txt internal/smt/bin/cvc5-licenses.txt >/THIRD_PARTY_LICENSES.txt \
    && CGO_ENABLED=0 GOOS=$TARGETOS GOARCH=$TARGETARCH \
       go build -trimpath -ldflags "-s -w -X main.version=$VERSION" -o /pogo ./cmd/pogo

FROM gcr.io/distroless/static-debian12:nonroot@sha256:afa5c872c891853ca7fcf1f12c3edb23f7eeef36189728842dd51042ff57f7ab
COPY --from=build /cvc5 /usr/local/bin/cvc5
COPY --from=build /pogo /usr/local/bin/pogo
COPY LICENSE /usr/share/doc/pogo/LICENSE
COPY --from=build /THIRD_PARTY_LICENSES.txt /usr/share/doc/pogo/
ENV HOME=/tmp
WORKDIR /work
ENTRYPOINT ["/usr/local/bin/pogo"]
CMD ["--help"]
