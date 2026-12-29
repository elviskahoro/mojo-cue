# Dagger (optional) agent context

The **canonical** bootstrap is `scripts/agent-context.sh`, usually run via RWX:

```bash
rwx run .rwx/agent-context.yml --wait
```

`dagger/dagger.sh` mirrors the same script inside an Ubuntu container when you have a Dagger engine and container runtime locally. RWX task `agent-context-dagger` attempts the same and **skips gracefully** when no runtime is present.

```bash
./dagger/dagger.sh agent-context .context/agent-bootstrap-dagger
```

Artifacts: `brief.md`, `context.json`, `head-case.log`, `ratchet-by-category.txt`.