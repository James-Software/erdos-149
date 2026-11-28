# Search Checkpoints

`exhaustive_search` automatically creates and resumes from per-`(n, n3)` checkpoint files (`exhaustive_n<N>_n3_<N3>.ckpt`) inside this directory when invoked with `--checkpoint-dir checkpoints`.

Each checkpoint file records:
- `HEADER <n> <n3> <num_units>`
- `UNIT <uid> <raw_leaves> <connected> <deg3_ok> <ess5ec> <dsatur_gt20> <sat_esc> <non20> <max_dsat>`
- `KEY_PRE <hex_canon>` / `KEY_ELIG <hex_canon>` (deduplicated canonical certificates)
- `HARD <serialized_graph>` (any graph with DSATUR >= 19 or SAT-escalated)

Large `.ckpt` files are excluded from git via `.gitignore` to keep the repository lightweight; running `make exhaustive` regenerates and checkpoints them cleanly.
