#!/bin/sh
# Installs a pogo release, cvc5 bundled, for Linux or macOS:
#   curl -fsSL https://raw.githubusercontent.com/pogo-p/pogo/main/install.sh | sh
# POGO_VERSION picks a release (default: the latest), POGO_BIN where pogo goes (default: ~/.local/bin).
set -eu

die() {
	echo "install.sh: $*" >&2
	exit 1
}

# In a function, so a download cut short runs nothing.
main() {
	repo=https://github.com/pogo-p/pogo
	bin=${POGO_BIN:-$HOME/.local/bin}

	case $(uname -s) in
	Linux) os=linux ;;
	Darwin) os=darwin ;;
	*) die "no installer for $(uname -s): see $repo/releases" ;;
	esac
	case $(uname -m) in
	x86_64 | amd64) arch=amd64 ;;
	aarch64 | arm64) arch=arm64 ;;
	*) die "no pogo binary for $(uname -m)" ;;
	esac

	version=${POGO_VERSION:-}
	if [ -z "$version" ]; then
		latest=$(curl -fsSL -o /dev/null -w '%{url_effective}' "$repo/releases/latest") || die "can't reach $repo"
		case $latest in
		*/tag/v*) version=${latest##*/tag/v} ;;
		*) die "$repo has no release yet" ;;
		esac
	fi
	version=${version#v}

	name=pogo_${version}_${os}_${arch}
	tmp=$(mktemp -d)
	trap 'rm -rf "$tmp"' EXIT
	trap 'exit 1' HUP INT TERM
	echo "downloading pogo $version for $os/$arch"
	for f in "$name.tar.gz" checksums.txt; do
		curl -fsSL -o "$tmp/$f" "$repo/releases/download/v$version/$f" || die "can't download $f of v$version"
	done

	want=$(awk -v f="$name.tar.gz" '$2 == f { print $1 }' "$tmp/checksums.txt")
	if command -v sha256sum >/dev/null; then
		got=$(sha256sum <"$tmp/$name.tar.gz")
	else
		got=$(shasum -a 256 <"$tmp/$name.tar.gz")
	fi
	[ -n "$want" ] && [ "$want" = "${got%% *}" ] || die "$name.tar.gz doesn't match its checksum"

	tar -xzf "$tmp/$name.tar.gz" -C "$tmp"
	mkdir -p "$bin"
	install -m 755 "$tmp/$name/pogo" "$bin/pogo"
	echo "installed $bin/pogo"
	case :$PATH: in
	*:"$bin":*) ;;
	*) echo "add $bin to your PATH to run it as pogo" ;;
	esac
}

main
