(* This file must be compiled against the *installed* library only: no
   _CoqProject, no -R/-Q option. See tests/installed/test_installed.sh.

   An installed library is found only by its full logical name (unlike
   with -R where suffixes are accepted, but like -Q), so this checks that the
   logical paths users write in their files are the right ones. *)

(* Main entry point, in all usual syntaxes. *)
Require LibHyps.LibHyps.
Require Import LibHyps.LibHyps.
From LibHyps Require Import LibHyps.

(* Each installed module, by full name. *)
Require LibHyps.TacNewHyps.
Require LibHyps.LibHypsNaming.
Require LibHyps.Especialize.
Require LibHyps.AssertPremise.
Require LibHyps.LibHypsTactics.
From LibHyps Require TacNewHyps LibHypsNaming Especialize AssertPremise LibHypsTactics.

(* Regression: the library used to be installed as LibHyps.LibHyps.*. *)
Fail Require LibHyps.LibHyps.LibHyps.

(* Debug code must not be installed. *)
Fail Require LibHyps.LibHypsDebug.

(* Smoke test: the tactic notations are actually available. *)
Lemma smoke_test : forall x y z : nat, x = y -> z = x -> forall a b : nat, a = b -> True.
Proof.
  intros /s/n/g.
  exact I.
Qed.
