# Releasing pogo

Nothing here starts by itself: every workflow is run by hand. `publish.sh` and `changelog.sh` are in the maintainer's own repository, from
which each merged pull request comes here as one commit. [UNRELEASED.md](UNRELEASED.md) lists what changed since the last release. A
release is three steps, X.Y.Z being its version:

1. `scripts/publish.sh origin/main X.Y.Z --push` puts the commits that GitHub lacks there, one for one, and the tag `vX.Y.Z` on the last.
   Nothing is released yet. Without X.Y.Z it puts them there between releases.
   GitHub then scans the code for about three minutes: read any [new alert](https://github.com/pogo-p/pogo/security/code-scanning)
   before step 3.
2. `gh workflow run release.yml -R pogo-p/pogo --ref vX.Y.Z` runs the tests and builds everything. The tag matters: on `main` it is a
   rehearsal, which publishes nothing.
3. On GitHub, under Actions > release, choose "Review deployments" and approve `release`. It asks once `test` has ended, green or red,
   and only if `smoke` and `image-smoke` are green. If `test` is red, read why first: a time limit that GitHub's machine was too slow
   for is fine, a wrong answer isn't. It then signs and publishes the binaries, the image and, last, the release page.

## Before

- [ ] What goes in is on `main`, and `git status` is clean
- [ ] `mise run test` and `mise run lint` pass. After changes to the core, `mise run compare-verify -r vLAST` shows no other verdict, and
      no rise in memory without a reason
- [ ] `mise run test-functional -- -long` passes: every case of pogo-testcases, about half an hour on 8 cores. No workflow runs them
- [ ] `scripts/changelog.sh X.Y.Z` moves the lines of UNRELEASED.md into `CHANGELOG.md`, under `## X.Y.Z`. Read that section through: it
      becomes the release notes
- [ ] `docs/install.md` names the new version, in its `docker run` line too
- [ ] The actions in `.github/workflows` are at their latest releases, each pinned by its SHA with the version beside it
- [ ] The image works: `podman build -t pogo .`, then in it `pogo version`, `check` on `testdata/pogo/tutorial/1_ClientServer` and
      `verify` on `testdata/pogo/tutorial/2_TwoPhaseCommitVerification/Single`
- [ ] A dry run: `POGO_PUBLISH_DIR=/tmp/pogo-publish-dry scripts/publish.sh origin/main X.Y.Z`. In that folder,
      `go generate ./internal/smt && go test -timeout 60m ./...` passes, and no file or commit message names a private path, host or service
- [ ] After a change to the workflows, a rehearsal: `gh workflow run release.yml -R pogo-p/pogo`

## After

- [ ] The release page has 6 archives (linux, darwin and windows, each amd64 and arm64) and `checksums.txt`, and its notes are the
      changelog's
- [ ] The commands in [docs/install.md](../docs/install.md) that check a download and the image pass
- [ ] `docker run --rm ghcr.io/pogo-p/pogo:X.Y.Z version` works on amd64 and on arm64
- [ ] The README's install lines work on Linux, on a Mac and in Windows PowerShell, and `pogo version` says that cvc5 is `bundled`
- [ ] The source has the tag too: `git tag -a vX.Y.Z <commit> -m "pogo X.Y.Z" && git push origin vX.Y.Z`

## When something goes wrong

- **A version that was pushed is never used again**, as Go's module proxy keeps `vX.Y.Z` for ever. Fix it in the next one.
- **GitHub has no machine for a job**, a Mac most often ("The job was not acquired by Runner"): run only the failed jobs again, with
  `gh run rerun RUN -R pogo-p/pogo --failed`.
- **The workflow fails before anything is published, and pogo is at fault:** fix it and release the next version. The tag stays, without a
  release.
- **It fails once there is a draft:** run the failed jobs again, or delete the draft first.
- **A bad release:** mark it as a pre-release or say so in its notes, then release the fix.
