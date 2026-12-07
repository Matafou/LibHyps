# LibHyps

LibHyps is a Rocq tactic library for manipulating proof hypotheses:
applying a tactic to newly created hypotheses, automatically renaming
hypotheses, trying substitutions, reordering the context, and progressively
specializing complex hypotheses.

The usual entry point is:

```rocq
Require Import LibHyps.LibHyps.
```

This module exports the main tactics:

- hypothesis iteration: `tac ; { ... }`, `tac ; {< ... }`,
  `onAllHyps`, `onAllHypsRev`;
- cleanup shortcuts: `/s`, `/n`, `/g`, `/r` and their combinations;
- automatic naming: `autorename`, `autorename_strict`;
- forward reasoning: `especialize ...`;
- premise construction: `assert premise ...`;
- utilities: `substHyp`, `move_up_types`, `decomp_logicals`.

## Installation

With opam:

```bash
opam repo add rocq-released https://rocq.inria.fr/opam/released
opam install rocq-libhyps
```

From source:

```bash
git clone https://github.com/Matafou/LibHyps
cd LibHyps
./configure.sh
make
make install
```

## Build And Tests

In this repository:

```bash
make
make tests
```

After `make install` (or `opam install .`), `make test-installed` checks
that the installed library loads with the documented `Require` commands.

The main examples are in `tests/demo.v`. That file contains `Undo`
commands; it works well as an interactive demo, but may need small edits
before being replayed linearly in an IDE.

## Module Map

| Module | Purpose |
| --- | --- |
| `LibHyps.LibHyps` | Recommended entry point; exports the useful modules and common notations. |
| `LibHyps.TacNewHyps` | Tactics for iterating over all hypotheses or only newly created hypotheses. |
| `LibHyps.LibHypsNaming` | Automatic naming and Ltac2 customization. |
| `LibHyps.LibHypsTactics` | Utility tactics: `substHyp`, `move_up_types`, `decomp_logicals`. |
| `LibHyps.Especialize` | The `especialize` tactic for specializing a hypothesis by creating subgoals, and the `assert premise` tactic for building a goal from one or more premises without modifying the source hypothesis. |
| `LibHyps.AssertPremise` | Kept for compatibility, same as `LibHyps.Especialize`. |

## Suggested Reading

1. [Quick Start](quickstart.md)
2. [Tactic Reference](tactics.md)
3. [`especialize` and `assert premise`](especialize.md)
4. [Automatic Naming](naming.md)
5. [Maintenance And Compatibility](maintenance.md)
6. [Testing And Releasing](releasing.md) (for maintainers)

