# Comparator Verification for All 24 Mapped Declarations

This directory holds `Challenge.lean` (all 24 mapped theorem statements of `PremetStrade.Paper.Statements` with their proofs left open as `sorry`), `comparator.json`, and `lakefile.toml` for whole-library verification against `PremetStrade` using `lake comparator`.

To run standard or paranoid comparator verification on a fresh tree (copying `comparator/Challenge.lean`, `comparator/comparator.json`, and `comparator/lakefile.toml` alongside `lean/PremetStrade/` and `lean/lean-toolchain` and `lean/lake-manifest.json`):

```sh
lake comparator
lake comparator --paranoid
```

To run with an external `nanoda` binary (such as `nanoda 0.4.32`), replace `"enable_nanoda"` with:

```json
"external_kernels": {
  "nanoda": ["/path/to/nanoda_bin"]
}
```

For the self-contained Mathlib-only 4-theorem flagship unconditional challenge (`RegistryChallenge.lean` vs `RegistrySolution.lean`), run `lake comparator` directly inside `lean/`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
