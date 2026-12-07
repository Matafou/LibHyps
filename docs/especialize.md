# `especialize` And `assert premise`

## Overview

Suppose a hypothesis has the following type:

```rocq
H : forall x y z,
      P x -> Q y -> R x y -> C x y z
```

`especialize H at 2` asks for a proof of the second non-dependent premise,
here `Q y`, then replaces `H` with its specialized version:

```rocq
H : forall x y z, P x -> R x y -> C x y z
```

Variables not listed with `with` remain quantified in the generated
subgoals. Variables listed with `with` become existential variables.

## Main Syntax

### Specialize A Premise By Number

```rocq
especialize H at 2.
especialize H at 1,2.
```

Numbers count non-dependent premises, that is, products of the form
`A -> B`. Dependent products `forall x : T, ...` are used for typing and are
not counted as premises.

### Specialize All Premises

```rocq
especialize H at *.
```

### Specialize Up To A Premise

```rocq
especialize H until 2.
```

This form creates subgoals for all non-dependent premises up to and
including the second one.

### Turn Selected Variables Into Evars

```rocq
especialize H at 2 with y.
especialize H at 1,2 with x,y.
especialize H with x,y at *.
especialize H until 2 with x,y.
```

Names after `with` can be given in any order. If several quantifiers have the
same name, each occurrence of the name after `with` targets the next one.
Variables not listed remain quantified in the subgoals and in the
specialized hypothesis.

### Instantiate Variables Directly

```rocq
especialize H (x:=7).
especialize H (x:=7) (y:=f 3) at 2,3 with z,t.
especialize H (x:=7) until 2 as H2.
assert premise 2 of H (x:=7) with z as h.
```

Up to 5 instantiations `(name:=term)` can be given right after the
hypothesis. They are applied first, as by `specialize H with (x:=7) (y:=f 3)`,
so they follow the same rules:

- the terms are typed in the current context, without knowing the type of
  the variable: write `(y:=3%Z)` if `y : Z`;
- they cannot mention the other quantified variables of `H`;
- `(x:=_)` is not accepted: use `with x` instead.

Premise numbers (`at`, `until`, `assert premise`) always refer to `H` as it
is written. If a named premise is instantiated directly, e.g.
`(hyp:=proof)`, it can no longer be used with `at`, and the following
premises keep their numbers.

### Work On A Copy

```rocq
especialize H at 2 as H2.
especialize H at 2 with y as H2.
especialize H at * as H_all.
especialize H until 2 as H_until.
```

With `as`, `H` is kept unchanged and the specialized version is placed in a
new hypothesis. `as ?` asks LibHyps to choose a fresh name.

Without `as`, if `H` is a hypothesis from the context, it is replaced by its
specialized version.

## Complete Example

```rocq
Require Import Arith.
Require Import LibHyps.LibHyps.

Lemma example_especialize :
  forall x : nat,
    (forall u v : nat, v = 0 -> u = v -> x = x) -> True.
Proof.
  intros x H.
  especialize H at 2 with u,v.
  - exact (eq_refl 0). (* instantiates ?u and ?v *)
  - exact I.
Qed.
```

After `especialize H at 2 with u,v`, the generated subgoal corresponds to
`?u = ?v`. Once this subgoal is solved, `H` no longer contains that premise.

## `assert premise`

`assert premise` asserts a new goal built from one or more premises of a
hypothesis or lemma, without modifying it.

```rocq
assert premise 2 of H.
assert premise 2 of H as h.
assert premise 2 of H as ?.
assert premise 2 of H with u,v as h.
assert premise 1 -> 2 of H with u,v as h.
assert premise 2 of H (x:=7) with u as h.
```

With `assert premise i -> j -> n of H`, the new goal has the `n`-th premise
of `H` as conclusion, and the `i`-th and `j`-th ones as premises (the
numbers must be increasing). The other premises are dropped.

The variables of `H` occurring in the new goal are handled as follows:

- by default, the variables listed after `with` stay quantified and the
  other ones become existential variables;
- after `Ltac2 Set on_cited_vars := Evarize.`, it is the opposite: the
  variables listed after `with` become existential variables and the other
  ones stay quantified, like with `especialize`. Variables that occur
  nowhere are then dropped, unless `Ltac2 Set dont_quantif_unused := false.`

Variables not occurring in the new goal are dropped (unless they are listed
after `with` in the default mode). Direct instantiations `(x:=v)` work as
for `especialize`. `as ?` names the new hypothesis `H_prem_`.

Example (default mode):

```rocq
Lemma example_assert_premise :
  forall x : nat,
    (forall u v : nat, v = 0 -> u = v -> x = x) -> True.
Proof.
  intros x H.
  assert premise 1 -> 2 of H with v as h.
  (* goal: forall v : nat, v = 0 -> ?u = v *)
  - intros v h_v0.
    rewrite h_v0.
    reflexivity.
  - exact I.
Qed.
```

## Caveats

- `especialize` is intended for forward reasoning on heavily quantified
  hypotheses or lemmas.
- Numeric lists and variables passed with `with` can be given in any order.
- If a variable is not listed with `with`, it remains quantified; this avoids
  many unexpected failures, but can produce a subgoal that is too general.
- If the target is not a hypothesis from the context, use an `as name`
  variant to keep the result.

