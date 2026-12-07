# Automatic Naming

## Available Tactics

### `autorename H`

Tries to rename hypothesis `H` from its type. If no useful name is found, the
tactic does not fail.

```rocq
intros ; { autorename }.
intros /n.
```

### `autorename_strict H`

Same principle, but fails when `H` is a proposition and no name can be
computed.

```rocq
intros /n!.
```

### `rename_or_revert H`

Tries strict renaming; if that fails, it generalizes the hypothesis.

```rocq
intros /n?.
```

## Default Heuristic

Names are built from hypothesis types. By default, generated names have the
prefix `h` and the suffix `_`, for example `h_eq_x_y_` depending on the type
shape and the detected name fragments.

Some built-in special cases:

- `x <> y` adds a `neq` fragment;
- `Some x` is named from `x`;
- `None` adds a `None` fragment;
- implications, quantifications, and existentials add fragments such as
  `impl`, `all`, or `ex`.

## Ltac2 Options

Customization is written in Ltac2.

```rocq
Require Import Ltac2.Ltac2.
Require Import LibHyps.LibHyps.
Local Set Default Proof Mode "Classic".
```

Mutable global parameters:

```rocq
Ltac2 Set rename_depth := 3.
Ltac2 Set numerical_sufx := false.
Ltac2 Set add_prefix := true.
Ltac2 Set add_suffix := true.
```

These names are available after `Require Import LibHyps.LibHyps`, which
exports `LibHypsNaming`.

## Add Custom Rules

The customizable function is `rename_hyp`. It must fail when it cannot name
the type, so that later rules or the fallback heuristic can take over.

```rocq
Require Import Ltac2.Ltac2.
Require Import LibHyps.LibHyps.
Local Set Default Proof Mode "Classic".

Ltac2 my_rename_hyp n th :=
  match! th with
  | true <> false => [ String "tNEQf" ]
  | true = false => [ String "tEQf" ]
  | Nat.eqb ?x ?y = true => [ String "Neqb"; Rename x; Rename y ]
  | _ => Control.zero (Tactic_failure None)
  end.

Ltac2 Set rename_hyp := my_rename_hyp.
```

Main directives:

| Directive | Effect |
| --- | --- |
| `String "part"` | Adds a literal name fragment. |
| `Rename c` | Adds the recursively computed name for term `c`. |
| `RenameN n c` | Same as `Rename`, with a specific search depth. |

## Advice

- Keep names short: a depth of 2 or 3 is often enough.
- Ending names with `_` prevents Rocq from changing a final digit when there
  is a name conflict.
- Reserve `autorename_strict` for scripts where a naming failure should
  signal a real problem.

