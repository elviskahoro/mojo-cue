# Agent context bootstrap

CI and agents need the same starting facts without scraping issue threads. Use **`scripts/agent-context.sh`** or **`.rwx/agent-context.yml`**.

## Local

```bash
pixi install
./scripts/agent-context.sh
cat .context/agent-bootstrap/brief.md
```

Options:

| Flag / env | Meaning |
|------------|---------|
| `--out-dir DIR` | Output directory (default `.context/agent-bootstrap`) |
| `--target PATH` | Txtar under `tests/testdata/upstream/` (default: first ratchet line) |
| `--skip-case` | Metadata only, no `upstream-case.sh` |
| `TARGET=…` | Same as `--target` |
| `SKIP_GO=1` | Do not clone/update `third_party/cue` |

Outputs:

- `brief.md` — human-readable handoff
- `context.json` — machine-readable manifest (sorted keys)
- `head-case.log` — `scripts/upstream-case.sh` on the target case
- `ratchet-by-category.txt` — stable category counts

## RWX

```bash
rwx run .rwx/agent-context.yml --wait
```

Download artifact `agent-context` from the run (contains the same files).

Optional: `TARGET=comprehensions/fields.txtar` in the run environment.

Task `agent-context-dagger` runs `dagger/dagger.sh` when Docker/Podman exists; otherwise records `skipped`.

## Dagger (optional)

See `dagger/README.md`. Requires a container runtime for the Dagger engine.

## Batch ratchet (no full `pixi run test`)

```bash
pixi run mojo build -I . tests/test_upstream.mojo -o /tmp/test_upstream_bin
PARALLEL=6 UPSTREAM_TIMEOUT=45 scripts/ratchet-harvest.sh > /tmp/still.txt
# stderr: PASS / TIMEOUT / CRASH per case; stdout: paths still failing
```

Replace `tests/testdata/upstream-failures.txt` with verified `still.txt` after a harvest (raise timeout if many TIMEOUT lines).