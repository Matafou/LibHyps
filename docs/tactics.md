# Tactic Reference

## Hypothesis Iteration

### `onAllHyps tac`

Applies `tac H` to every hypothesis in the current context.

```rocq
onAllHyps (fun h => idtac h).
```

### `onAllHypsRev tac`

Like `onAllHyps`, but in reverse order.

```rocq
onAllHypsRev (fun h => revert h).
```

### `tac1 ; { tac2 }`

Runs `tac1`, detects hypotheses whose names were not present before `tac1`,
then applies `tac2 H` to each of these new hypotheses.

```rocq
intros ; { autorename }.
destruct H ; { fun h => idtac h }.
```

### `tac1 ; {< tac2 }`

Same principle, but traverses new hypotheses in reverse order. This is the
preferred form for tactics that significantly change the context, such as
`revert`.

```rocq
induction n ; {< fun h => revert h }.
```

## Postfix Shortcuts

These notations apply to a tactic `Tac`:

| Notation | Effect |
| --- | --- |
| `Tac /s` | Runs `Tac`, then tries `substHyp` on each new hypothesis. |
| `Tac /n` | Runs `Tac`, then applies `autorename` to each new hypothesis. |
| `Tac /n!` | Like `/n`, but fails if no automatic name is found for a propositional hypothesis. |
| `Tac /n?` | Renames when possible, otherwise tries to generalize the hypothesis. |
| `Tac /g` | Applies `move_up_types` to each new hypothesis. |
| `Tac /r` | Reverts the new hypotheses. |
| `Tac //` | Abbreviation for `Tac /s/n/g`. |
| `Tac /sng` | Abbreviation for `Tac /s/n/g`. |
| `Tac /sn`, `/sr`, `/sg`, `/ng`, `/gn` | Common combinations. |

Forms without an explicit tactic act on the current context:

```rocq
/s.
/n.
/sn.
/ng.
```

## Utility Tactics

### `substHyp H`

Tries a substitution using exactly the hypothesis `H`, when `H` is an
equality. Unlike a global `subst`, the goal is to avoid selecting another
equality from the context.

```rocq
intros ; { substHyp }.
```

### `subst_or_idtac H`

Tries `substHyp H` and does nothing when it is not applicable.

```rocq
intros ; { subst_or_idtac }.
```

### `revertHyp H`

Wraps `revert H` as a tactic usable by the iterators.

```rocq
intros /r.
```

### `move_up_types H`

Reorders non-propositional hypotheses to group objects of the same type and
make the context display more compact.

```rocq
intros /g.
```

### `decomp_logicals H`

Recursively decomposes logical connectives present in a hypothesis:

- existentials: `ex`, `sig`, `sig2`, `sigT`, `sigT2`;
- conjunctions and equivalences: `/\`, `<->`;
- disjunctions: `\/`, creating the corresponding branches.

```rocq
intros ; { decomp_logicals }.
```

## Legacy Notations

The historical notations `!tac`, `!!tac`, `!!!tac`, `!!!!tac`, `??tac`,
and `?!tac` are not imported by default. To enable them:

```rocq
Import LibHyps.LegacyNotations.
```

