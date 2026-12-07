(** # Quick Start

## Clean Up Introduced Hypotheses

The most common use case is to run a tactic, then process only the
hypotheses created by that tactic. *)
Require Import Arith.
Require Import LibHyps.LibHyps.

Lemma demo_intro :
  forall x y z : nat,
    x = y -> z = x -> forall a b : nat, a = b -> True.
Proof.
  intros /s/n/g.
  exact I.
Qed.

(** Here:

- `/s` tries to substitute newly introduced equalities;
- `/n` automatically renames propositional hypotheses;
- `/g` moves non-propositional objects upward to make the context easier to read.
*)

(** Suffixes compose: *)

intros /s.
intros /n.
intros /s/n/g.
intros /sng.

(** ## Apply Your Own Tactic To New Hypotheses *)

(** The general notation is:*)

tac ; { fun h => ... }

(** The tactic inside braces receives each new hypothesis as an argument. *)

Goal forall x y : nat, x = y -> True.
Proof.
  intros ; { fun h => idtac h }.
  exact I.
Qed.

(** The `{< ... }` variant traverses the new hypotheses in reverse order, which
    is useful for `revert` or `generalize dependent`: *)

induction n ; {< fun h => revert h }.

(** ## Specialize A Hypothesis *)

(** `especialize` creates the subgoals needed to prove selected premises of a
    hypothesis, then specializes that hypothesis with the resulting proofs. *)

Lemma demo_especialize :
  forall x : nat,
    (forall u v : nat, v = 0 -> u = v -> x = x) -> True.
Proof.
  intros x H.
  especialize H at 2 with u,v.
  - exact (eq_refl 0). (* instantiates ?u and ?v *)
  - exact I.
Qed.

(** `at 2` refers to the second non-dependent premise of `H`. Variables listed
  after `with` become existential variables instead of remaining quantified. *)

(** ## Build A Premise Without Specializing *)

(** `assert premise` creates a goal corresponding to a premise of a hypothesis,
    but leaves the hypothesis unchanged. *)

Lemma demo_assert_premise :
  forall x : nat,
    (forall u v : nat, v = 0 -> u = v -> x = x) -> True.
Proof.
  intros x H.
  assert premise 2 of H with u,v as h_uv. (* goal: ?u = ?v *)
  - exact (eq_refl 0). (* instantiates ?u and ?v *)
  - exact I.
Qed.

