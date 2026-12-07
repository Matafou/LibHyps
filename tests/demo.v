(* Copyright 2021 Pierre Courtieu
  This file is part of LibHyps. It is distributed under the MIT
  "expat license". You should have recieved a LICENSE file with it. *)

(* DEMO FILE FOR THE LIBHYPS LIBRARY FEATURES. *)

(* This acts as a documentation for LibHyps. *)

(* This file contains no "Undo": each variant is played in its own
   small goal, ended by "Abort". Long statements are written once, as
   (only parsing) notations, so that the goals display them in full. *)

(* You can install LibHyps with opam with:

opam install coq_libhyps *)

(*** Proof maintenance ***)
Require Import Arith ZArith  List.
Require Import LibHyps.LibHyps.

(* Quick demo of especialize. *)
Section DemoEspecialize.
  Variables x y z t : nat.
  Hypothesis H : forall u v, v+t = 1 -> u+1 = 1 -> u = v -> v+x = z+y.

  Goal True.
    especialize H at 2.
  Abort.

  Goal True.
    especialize H at 2 with u. (* Creates one subgoal and on evar and specialize H *)
    Show 2. (* u and 2nd hypothesis of H disappeard. *)
  Abort.

  Goal True.
    especialize H at 1,2 with u,v. (* Creates two subgoals specializes H *)
    Show 2. (* u,v and 1st and 2nd hypothesis of H disappeard. *)
    Show 3. (* u,v and 1st and 2nd hypothesis of H disappeard. *)
  Abort.

  Goal True.
    especialize H at * with u,v. (* Creates subgoals for all hyps and specialize *)
    Show 4. (* u,v and all hypothesis of H disappeard. *)
  Abort.

  Goal True.
    especialize H (u:=0) at 2. (* Instantiates u first, as "specialize H with (u:=0)" *)
  Abort.

  Goal True.
    (* All together: v is instantiated with 1, u becomes an evar, and
       premise 2 (?u+1 = 1) becomes a subgoal. *)
    especialize H (v:=1) at 2 with u.
    Show 2. (* H : 1+t = 1 -> ?u = 1 -> 1+x = z+y *)
  Abort.

  Goal True.
    especialize H until 2 with u,v. (* Creates subgoals for the 2 first hyps and specialize *)
    Show 3.
  Abort.

  (* Quick demo of "assert premise". Same idea as especialize but:
     - only creates (one) subgoal without specializing the hypothesis
     - variables not occurring in the subgoal are dropped. *)
  Goal True.
    assert premise 2 of H. (* Creates one subgoal. Variables appearing in
                              the subgoal are quantified. *)
  Abort.

  Goal True.
    assert premise 2 of H with u. (* u becomes an evar, as with especialize. *)
  Abort.

  Goal True.
    assert premise 1 -> 2 of H with u,v. (* the subgoal has a premise *)
  Abort.

  Goal True.
    assert premise 3 of H (v:=1) as h. (* Instantiates v first, names the result h *)
  Abort.
End DemoEspecialize.


Local Notation foo_stmt :=
  (forall x y z:nat,
    x = y -> forall  a b t : nat, a+1 = t+2 -> b + 5 = t - 7 ->  (forall u v, v+1 = 1 -> u+1 = 1 -> a+1 = z+2)  -> z = b + x-> True)
  (only parsing).

Goal foo_stmt.
  intros.
  (* ugly names *)
Abort.

Goal foo_stmt.
  (* Example of using the iterator on new hyps: this prints each new hyp name. *)
  intros; {fun h => idtac h}.
Abort.

Goal foo_stmt.
  (* This gives sensible names to each new hyp. *)
  intros ; { autorename }.
Abort.

Goal foo_stmt.
  (* short syntax: *)
  intros /n.
Abort.

Goal foo_stmt.
  (* same thing but use subst if possible, and group non prop hyps to the top. *)
  intros ; { substHyp }; { autorename}; {move_up_types}.
Abort.

Goal foo_stmt.
  (* short syntax: *)
  intros /s/n/g.
Abort.

Goal foo_stmt.
  (* Even shorter: *)
  intros /sng.
  (* Let us instantiate the 2nd premis of h_all_eq_add_add without
     copying its type. And instantiating u with an evar. *)
  especialize h_all_eq_add_add_ with u at 2.
  { apply Nat.add_0_l. }
Abort.

Lemma foo: foo_stmt.
Proof.
  intros until 1.
  (** The taticals apply after any tactic. Notice how H:x=y is not new
    and hence not substituted, whereas z = b + x is. *)
  destruct x eqn:heq;intros /sng.
  - apply I.
  - apply I.
Qed.


Local Notation demo_stmt :=
  (forall x y z:nat,
    x = y -> x+y = y+ z -> forall  a b t : nat, a+1 = t+2 -> b + 5 = t - 7 ->  (forall u v, v+1 = 1 -> u+1 = 1 -> a+1 = z+2)  -> z = b + x-> True)
  (only parsing).

Goal demo_stmt.
  intros.
  (* ugly names *)
Abort.

Goal demo_stmt.
  (* Example of using the iterator on new hyps: this prints each new hyp name. *)
  intros; {fun h => idtac h}.
Abort.

Goal demo_stmt.
  (* This gives sensible names to each new hyp. *)
  intros ; { autorename }.
Abort.

Goal demo_stmt.
  (* short syntax: *)
  intros /n.
Abort.

Goal demo_stmt.
  (* same thing but use subst if possible, and group non prop hyps to the top. *)
  intros ; { substHyp }; { autorename}; {move_up_types}.
Abort.

Goal demo_stmt.
  (* short syntax: *)
  intros /s/n/g.
Abort.

Goal demo_stmt.
  (* Even shorter: *)
  intros /sng.
  (* Let us instantiate the 2nd premis of h_all_eq_add_add without
     copying its type. Having variable u evarized (and then instantitated): *)
  especialize h_all_eq_add_add_ with u at 2.
  { apply Nat.add_0_l. }
  (* See how both u and (u + 1) have been removed from the hypothesis. *)
Abort.

Goal demo_stmt.
  intros /sng.
  (* We can do it for several hyps at a time: *)
  especialize h_all_eq_add_add_ with u,v until 2.
  { apply Nat.add_0_l. }
  { apply Nat.add_0_l. }
Abort.

Goal demo_stmt.
  intros /sng.
  (* We can do it for several hyps at a time: *)
  especialize h_all_eq_add_add_ with u,v at *.
  { apply Nat.add_0_l. }
  { apply Nat.add_0_l. }
Abort.

Goal demo_stmt.
  intros /sng.
  (* We can do it for several hyps at a time: *)
  especialize h_all_eq_add_add_ with u,v at 1,2.
  { apply Nat.add_0_l. }
  { apply Nat.add_0_l. }
Abort.

Lemma demo: demo_stmt.
Proof.
  intros until 1.
  (** The taticals apply after any tactic. Notice how H:x=y is not new
    and hence not substituted (and becomes 0=y), whereas z = b + x is. *)
  destruct x eqn:heq;intros /sng.
  - apply I.
  - apply I.
Qed.

Unset Printing Compact Contexts.

Local Notation foo'_stmt :=
  (forall (x:nat) (b1:bool) (y:nat) (b2:bool),
    x = y
    -> orb b2 b1 = false
    -> forall  a b:nat, forall b3:bool, forall t : nat,
        a+1 = t+2
        -> b + 5 = t - 7
        -> forall z, forall b4:bool, forall z',
            orb b3 b4 = b2
            -> (forall u v, v+1 = 1 -> u+1 = 1 -> a = z+2)
            -> z = b + 5-> z' + 1 = b + x-> x < y + b)
  (only parsing).

Goal foo'_stmt.
  (* tactical "; { }" to apply a tactic to each "new" hyp. *)
  intros ; { fun h => idtac h }.
Abort.

Goal foo'_stmt.
  (* tactical "; {< }": same but newer hyps first. *)
  intros ; {< fun h => idtac h }.
Abort.

Goal foo'_stmt.
  intros x b1.
  (* Only the *new* hyps are iterated *)
  intros ; { fun h => idtac h }.
Abort.

Goal foo'_stmt.
  (* Simply based on new *names* *)
  intros x b1.
  (* this tactic renames x into aaa, which is a new name. *)
  rename x into aaa ; { fun h => idtac h }.
Abort.

Goal foo'_stmt.
  (* Here x is reused by induction and thus not new. *)
  intros x.
  induction x ; {< (fun h => idtac h) }.
Abort.

Goal foo'_stmt.
  (* tactical "onAllhyps": same thing but on all hyps. *)
  intros.
  onAllHyps (fun h => idtac h).
Abort.

(*** Use Cases  ***)

Goal foo'_stmt.
  (* Revert any new hyp. Must be older fist. *)
  intros.
  revert x H H6.
  induction x ; {< (fun h => generalize dependent h) }.
Abort.

Goal foo'_stmt.
  intros.
  revert x H H6.
  (* Shortcut *)
  induction x /r.
Abort.

Goal foo'_stmt.
  (* Try subst on each new hyp. *)
  intros ; { fun h => try match type of h with
                        (?x = ?y) => (subst x+subst y)
                      end }.
Abort.

Goal foo'_stmt.
  (* predefined tactic. *)
  intros ;{ subst_or_idtac }.
Abort.

Goal foo'_stmt.
  (* and a shortcut. *)
  intros /s.
Abort.

Goal foo'_stmt.
  (* combination: try subst and revert remaining hyps. *)
  intros x b1.
  intros ; { subst_or_idtac } ; {< (fun h => generalize dependent h) }.
Abort.

Goal foo'_stmt.
  intros x b1.
  intros /s/r.
Abort.

Goal foo'_stmt.
  (* It really applies only on new hyps: *)
  intros until 1.
  intros /s/r.
Abort.


(*** Large Goals - Foraward reasoning and reordering and autorenaming of hypothesis. ***)
Unset Silent.
Local Notation big_stmt :=
  (forall (x:nat) (b1:bool) (y:nat) (b2:bool),
    x = y ->
    orb b2 b1 = false ->
    forall  a b:nat, forall b3:bool, forall t : nat,
      a+1 = t+2 ->
      b + 5 = t - 7 ->
      (forall n m p : nat,
          0 <= p ->
          Nat.divide n p ->
          Nat.divide m p ->
          (forall q : nat, Nat.divide n q -> Nat.divide m q
                    -> Nat.divide p q) ->
          Nat.lcm n m = p) ->
      (exists w:nat , ~(true=(andb false true)) /\ le w w /\ w = x) ->
      forall z, forall b4:bool, forall z',
        orb b3 b4 = b2 ->
        (forall u v, v+1 = 1 -> u+1 = 1 -> a = z+2) ->
        z = b + 5-> z' + 1 = b + x-> x < y + b)
  (only parsing).

Set Printing Compact Contexts.

Goal big_stmt.
  intros.
  (* BIG HYPS may clutter the goal. IDE solution. *)
  (* 1. ProofGeneral: just hide it by clicking on its button, or hit
        "f" while cursor on its name. Persistent and simply based on
        hyp name. *)

  (* 2. Big hyps ask for "non verbose forward reasoning". *)
  (* Since a few years coq allows "specialize" to re-quantifies
     non-unified premisses. *)
  specialize H3 with (1:= le_S _ _ (le_n 0)).
Abort.

Goal big_stmt.
  intros.
  (* Our tactic "especialize" starts a goal to instantiate a dependent
     premiss of a hyp, and then re-quantifies everything non
     instantiated. *)
  (* THIS HAS CHANGED in libHyps 3 *)
  especialize H3 with p at 1.
  { apply le_S.
    apply le_n. }
Abort.

Goal big_stmt.
  intros.
  (* It accepts several premisses numbers. *)
  (* THIS HAS CHANGED in libHyps 3 *)
  especialize H3 with n,m,p at 2,3.
Abort.

Goal big_stmt.
  intros.
  (* you can ask a goal for all premisses, in the spirit of the
     "exploit" tactic from CompCert. *)
  (* THIS HAS CHANGED in libHyps 3 *)
  especialize H3 with  n,m,p at *.
Abort.

Goal big_stmt.
  intros.
  (* You can also specify that you want to instantiate the n first premisses. *)
  (* THIS HAS CHANGED in libHyps 3 *)
  especialize H3 with n,m,p until 3.
  (* Show 4. *)
Abort.

Goal big_stmt.
  intros.
  (* Variables can be given in any order: *)
  especialize H3 with n,p,m until 3.
Abort.

Goal big_stmt.
  intros.
  (* VARIABLES MIXED WITH HYPOTHESIS. *)
  (* move_up_types X. moves X at top near something of the same type,
     but only if X is Type-sorted (not Prop). *)
  move_up_types b4. (* group z on top *)
  move_up_types H. (* does nothing because H:..:Prop *)
Abort.

Goal big_stmt.
  intros.
  Unset Printing Compact Contexts.
  (* Do that on all hyps: *)
  onAllHyps move_up_types.
  Set Printing Compact Contexts.
Abort.

Goal big_stmt.
  (* Better do that on new hyps only. *)
  intros ; { move_up_types }.
Abort.

Goal big_stmt.
  (* Shortcut: *)
  intros /g.
Abort.

Goal big_stmt.
  (* combined with subst: *)
  intros /s/g.
  (* And have this coq option on fo saving a bit more room: *)
  Set Printing Compact Contexts.
Abort.

(*** HYPOTHESIS NAMES. ***)
Goal big_stmt.
  intros.
Abort.

Goal big_stmt.
  (* After a lot of non interesting thinking. *)
  intros x b1 y b2 h_x_eq_y h_or_b2_b1 a b b3 t
         h_a_t h_b_t hh hex z b4 z' h_b3_b4 h_all_uvaz
         heq_z heq_z'_b.
  (* But at each change in definitions or statements ==> Adapt the
     intros and "as". *)
Abort.

Goal big_stmt.
  intros.
  (* tactic "autorename H" applies the naming heursitc to H. *)
  autorename H.
  (* Notice the trailing "_": avoids coq replacing digits. *)
Abort.

Goal big_stmt.
  intros.
  (* Again, one can apply it to all hyps: *)
  onAllHyps autorename.
  (* experimental: (setq coq-libhyps-intros t) *)
Abort.

Goal big_stmt.
  (* Again, better combine it with "; { }". *)
  intros ; { autorename }.
  (* You can still shorten big hyps. but hiding most of the time is better. *)
  rename h_all_eq_lcm_p_ into hall.
Abort.

Goal big_stmt.
  (* shortcut: *)
  intros /n.
Abort.

Goal big_stmt.
  (* Combining with other cleaning operators: *)
  intros /s/n/g. (* /sng is also accepted *)
  (* Long names, this is configurable (next demo), but IDE provides
     easy ways to see them (highlight) and to input them:
     - middle-click on hyp's name.
     - completion (company-coq). *)

  (* tactic that generate names can be easily tamed. *)
  decompose [ex and or] h_ex_and_neq_and_/sng.
  (* No more obscure "as" to maintain *)
  inversion h_le_y_y_ /sng.
  (* Show 2. *)
Abort.

Goal big_stmt.
  intros /s/n/g.
  decompose [ex and or] h_ex_and_neq_and_/sng.
  (* You can still use destructive pattern, but without inventing names: *)
  assert (y < a /\ b < t /\ z' < t) /n.
  {admit. }
  destruct h_and_lt_y_a_and_lt_lt_ as [ ? [? ?]] /n.
Abort.

(* customization of autorename *)

(* Local Open Scope autonaming_scope. *)
Import ListNotations.
Require Import Ltac2.Ltac2.
(* Define the naming scheme as new tactic pattern matching on a type
th, and the depth n of the recursive naming analysis. Here we state
that a type starting with Nat.eqb should start with _Neqb, followed by
the name of both arguments. #n here means normal decrement of depth.
(S n) would increase depth by 1 (n-1) would decrease depth. *)

Ltac2 rename_hyp_2 _n th :=
  match! th with
  | Nat.eqb ?x ?y => [ String "Neqb" ; Rename x ; Rename y]
  end.

(* Then overwrite the customization hook of the naming tactic *)
Ltac2 Set rename_hyp := rename_hyp_2.


(** Suppose I want to add another naming rule: I need to cumulate the
    previous scheme with the new one. First define a new tactic that
    will replace the old one. it should call previous naming schemes
    in case of failure of the new scheme. It is thus important that
    rename_hyp_2 was defined by itself and directly as rename_hyp. *)
Ltac2 rename_hyp_3 n th :=
  match! th with
  | ?x = false => [ Rename x ; String "isf" ]
  | ?x = true => [ Rename x ; String "ist" ]
  | _ => rename_hyp_2 n th (* previous naming scheme *)
  end.

(* Then update the customization hook *)
Ltac2 Set rename_hyp := rename_hyp_3.
(* Close the naming scope *)


Local Set Default Proof Mode "Classic".

Local Notation naming_stmt :=
  (forall (x:nat) (b1:bool) (y:nat) (b2:bool),
    x = y
    -> orb b2 b1 = false
    -> forall  a b:nat, forall b3:bool, forall t : nat,
        true = Nat.eqb (a+1) (t+2)
        -> b + 5 = t - 7
        -> forall z, forall b4:bool, forall z',
            orb b3 b4 = b2
            -> (forall u v, v+1 = 1 -> u+1 = 1 -> a = z+2)
            -> z = b + 5-> z' + 1 = b + x-> x < y + b)
  (only parsing).

(* Customize the starting depth *)
Ltac2 Set rename_depth := 3.

Goal naming_stmt.
  intros/n/g.
Abort.

(* Have shorter names: *)
Ltac2 Set rename_depth := 2.

Goal naming_stmt.
  intros/n/g.
Abort.

(*** Local Variables: ***)
(*** eval: (company-coq-mode 1) ***)
(*** End: ***)
