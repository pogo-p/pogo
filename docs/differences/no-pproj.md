# No `.pproj` project files

P builds a program from a `.pproj` file that lists sources, tests and the target. pogo has no project file: pass `.p`
files or directories on the command line, or set `run.paths` and `run.exclude` in `.pogo.yml`. A directory loads every
`.p` file under it.

```sh
pogo check path/to/p
```

**Why:** a `.pproj` drives P's .NET build, and pogo has no build step. Test selection, schedules and output settings
that P takes as flags or project settings go in `.pogo.yml` too.
