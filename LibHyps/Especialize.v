Require Import Ltac2.Ltac2.
Require Sorting.Mergesort Structures.OrdersEx.
From Ltac2 Require Import Option Constr Printf.
Import Constr.Unsafe.
Local Set Default Proof Mode "Classic".

(* ESPECIALIZE: OVERVIEW

   Given a hypothesis (or term) H : forall x1 .. xk, P1 -> .. -> Pn -> C,
   especialize builds a new hypothesis by deciding, for each binder of
   the type of H (both the quantified variables and the premises), what
   to do with it:
   - Keep: it stays quantified in the new hypothesis;
   - MkEvar: it is replaced by an evar (option "with x");
   - MkGoal: it is replaced by a new subgoal (options "at", "until", "at *");
   - Stop: (assert premise) the new hypothesis is this premise itself,
     the remaining binders are dropped.

   This is done in three phases:
   1. telescope: compute the list of binders of the type of H, with their
      names and, for non-dependent ones (premises), their number.
   2. plan: from this list and the user's arguments (spec), compute the
      list of actions, one per binder. This is pure and raises all the
      errors due to the user's arguments. No backtracking is needed: the
      action for a binder depends only on its name, its number and the
      arguments (names first, then numbers, otherwise Keep).
   3. exec: execute the actions in a goal whose type is still an evar
      (created by "assert ?ev as newH"), by mimicking H binder by binder
      (see the example below), and conclude by "exact H".

   Premises are numbered from 1, and only non-dependent products count.
   Names given after "with" can be given in any order; if several binders
   have the same name, each occurrence of the name in the list consumes
   the first unused one. *)

(* ESPECIALIZE INTERNAL DOC (example of phase 3, by hand). Not compiled.
(* ESPECIALIZE INTERNAL DOC *)
(* We show here by hand what the especialize tactic does. We start
with a hypothesis H of type

H: (forall n m:nat, n<m -> n<=m -> forall p:nat, p>0 -> p+1 = m+n)

Suppose we want:

1. let the user prove that the premise (n <= m) can be proved from the
   other premise (n < m) and can thus be removed from H

2. let the user prove the premise (p > 0) for a p yet to be determined
   (evar) and remove both p and (p>0) from H.
*)
Lemma foo: forall x y : nat, (forall n m:nat, n < m -> n <= m -> forall p:nat, p > 0 -> p+1 = m+n) -> False.
Proof.

  intros x y H. 
  (* - We start from a goal evarEV with no typing constraint. *)
  let ev1 := open_constr:(_) in
  assert ev1 as newH.
  (* then we refine this unknown goal by mimick H until we reach the
  premise we want to remove: *)
  intro n. (*or refine (fun (n:nat) => _) *)
  specialize (H n).
  intro m. 
  specialize (H m).

  (* 1 more times, but more automatic *)
  match type of H with
    (forall nme:?t, _) => (intro nme) (*refine (fun nme:t => _)*); specialize (H nme)
  end.
  
  (* We want to prove (n<=m) as a consequence of (n<m) in H. So here
  instead of mimickig H we assert the premise as a new goal. *)
  assert (n<=m) as h.
  all:swap 1 2.
  (* we go on by specializing H with this new goal *)
  specialize (H h).

  (* let us make the premise p an evar and specialize H with it. *)
  evar (p:nat).
  specialize (H p);subst p.
  (* Let us make another goal for (?p > 0) *)
  assert (?p>0) as h'.
  all:swap 1 2.
  (* we go on by specializing H with this new goal *)
  specialize (H h').
  (* Now we have finished, we finish refining the unknown goal with H itself. *)
  exact H. (* Building the new hyp: the specialized version of H. *)
  (* Now we are left with 2 subgoals and the initial goal where H has
     been specialized. *)
Abort.

Lemma foo: forall x y : nat, (forall n m:nat, n < m -> n <= m -> forall p:nat, p >= 0 -> p+1 = m+n) -> True.
Proof.

  intros x y H. 
  (* - We start from a goal evarEV with no typing constraint. *)
  let ev1 := open_constr:(_) in
  assert ev1 as newH.
  (* then we refine this unknown goal by mimick H until we reach the
  premise we want to remove: *)
  (* ignore n, m n<m and n<=m *)
  
  evar (p:nat).
  assert (p >= 0) as h.
  2:{ exact h. } (* Building the new hyp: h itself, that is the premise of H *)

  { unfold p. apply OrdersEx.Nat_as_OT.le_0_1. }
  specialize H with (3:=newH).
  
  
Abort.
*)

(* * Errors *)

(* Internal errors. *)
Local Ltac2 invalid_arg (msg:string) := Control.throw (Invalid_argument (Some (Message.of_string msg))).

(* Errors due to the user's arguments: not catchable by backtracking. *)
Local Ltac2 user_error (msg:message) :=
  Control.throw (Tactic_failure (Some (Message.concat (Message.of_string "especialize: ") msg))).

(* * Phase 1: binders of a type *)

(* num = Some k iff the binder is non-dependent and is the k-th such binder. *)
Local Ltac2 Type binder_info := { bname : ident option; num : int option }.

Local Ltac2 telescope (t:constr) : binder_info list :=
  let rec aux t n :=
    match Unsafe.kind t with
    | Prod bnd body =>
        let bname := Constr.Binder.name bnd in
        if Unsafe.noccur_between 1 1 body
        then let n := Int.add n 1 in { bname := bname; num := Some n } :: aux body n
        else { bname := bname; num := None } :: aux body n
    | _ => []
    end in
  aux t 0.

(* * Phase 2: plan *)

(* Which premises become subgoals. *)
Local Ltac2 Type premises := [
  | AtNums (int list) (* "at i,j": these ones. *)
  | Until (int)       (* "until i": all premises up to the i-th one. *)
  | All               (* "at *": all premises. *)
  | Target (int)      (* "assert premise i": the i-th premise is the result. *)
].

Local Ltac2 Type spec := { evars : ident list; prems : premises }.

Local Ltac2 Type action := [ Keep | MkEvar (ident) | MkGoal | Stop ].

Local Ltac2 selected (p:premises) (k:int) : bool :=
  match p with
  | AtNums l => List.mem Int.equal k l
  | Until m => Int.le k m
  | All => true
  | Target t => Int.equal k t
  end.

Local Ltac2 is_target (p:premises) (k:int) : bool :=
  match p with
  | Target t => Int.equal k t
  | _ => false
  end.

(* Remove the first occurrence of x in l, None if there is none. *)
Local Ltac2 rec remove_ident (x:ident) (l:ident list) : ident list option :=
  match l with
  | [] => None
  | y :: l' =>
      if Ident.equal x y then Some l'
      else
        match remove_ident x l' with
        | None => None
        | Some r => Some (y :: r)
        end
  end.

(* Check that all the user's arguments have been used. names: unused
   names, used: numbers of premises turned into subgoals, total: number
   of premises of the hypothesis. *)
Local Ltac2 check_plan (s:spec) (total:int) (names:ident list) (used:int list) : unit :=
  (match names with
   | x :: _ =>
       match s.(prems) with
       | Target t => user_error (fprintf "no variable named %I before premise %i." x t)
       | _ => user_error (fprintf "no variable named %I in the hypothesis." x)
       end
   | [] => ()
   end);
  let check_used k :=
    if List.mem Int.equal k used then ()
    else if Int.gt k total
    then user_error (fprintf "premise %i does not exist (the hypothesis has %i non-dependent premises)." k total)
    else user_error (fprintf "premise %i is already instantiated by 'with'." k) in
  match s.(prems) with
  | AtNums l => List.iter check_used l
  | Until m => if Int.gt m total then check_used m else ()
  | All => ()
  | Target t => check_used t
  end.

Local Ltac2 nb_premises (tel:binder_info list) : int :=
  List.length (List.filter (fun b => match b.(num) with Some _ => true | None => false end) tel).

Local Ltac2 plan (s:spec) (tel:binder_info list) : action list :=
  let p := s.(prems) in
  let total := nb_premises tel in
  let rec go tel names used :=
    match tel with
    | [] => check_plan s total names used; []
    | b :: tel' =>
        let by_name :=
          match b.(bname) with
          | Some x =>
              match remove_ident x names with
              | Some names' => Some (x, names')
              | None => None
              end
          | None => None
          end in
        match by_name with
        | Some (x, names') => MkEvar x :: go tel' names' used
        | None =>
            match b.(num) with
            | Some k =>
                if is_target p k then (check_plan s total names (k :: used); [Stop])
                else if selected p k then MkGoal :: go tel' names (k :: used)
                else Keep :: go tel' names used
            | None => Keep :: go tel' names used
            end
        end
    end in
  go tel (s.(evars)) [].

(* * Phase 3: execution *)

Local Ltac2 mk_evar ename typ :=
  let tac := ltac1:(ename typ|- evar (ename:typ)) in
  tac (Ltac1.of_ident ename) (Ltac1.of_constr typ).

Local Ltac2 assert_evar nme :=
  let tac := ltac1:(nme |-let ev1 := open_constr:(_) in assert ev1 as nme) in
  tac (Ltac1.of_ident nme).

Local Ltac2 intro_typed (name:ident) (typ:constr) :=
  let tac := ltac1:(name typ |- refine (fun (name:typ) => _)) in
  tac (Ltac1.of_ident name) (Ltac1.of_constr typ).

(* replace h by (h c). *)
Local Ltac2 specialize_with (h:ident) (c:constr) : unit :=
  let hc := Control.hyp h in
  Std.specialize (Unsafe.make (Unsafe.App hc [|c|]), Std.NoBindings) None.

(* Precondition: the goal is the one created by assert_evar. *)
Local Ltac2 rec exec (h:ident) (acts:action list) : unit :=
  match acts with
  | [] => let hc := Control.hyp h in exact $hc
  | a :: acts' =>
      let th := Constr.type (Control.hyp h) in
      match Unsafe.kind th with
      | Prod bnd _ =>
          let typ := Constr.Binder.type bnd in
          match a with
          | Keep =>
              let x := match Constr.Binder.name bnd with
                       | Some x => x
                       | None => Fresh.in_goal @h_premis
                       end in
              intro_typed x typ;
              specialize_with h (Control.hyp x);
              exec h acts'
          | MkEvar x =>
              let x := Fresh.in_goal x in
              mk_evar x typ;
              specialize_with h (Control.hyp x);
              subst $x;
              exec h acts'
          | MkGoal =>
              let gl := Fresh.in_goal @h in
              (unshelve (epose (_:$typ) as $gl))
                > [ | specialize_with h (Control.hyp gl); exec h acts' ]
          | Stop =>
              let gl := Fresh.in_goal @h in
              (unshelve (epose (_:$typ) as $gl))
                > [ | let g := Control.hyp gl in exact $g ]
          end
      | _ => invalid_arg "especialize: internal error (not a product)."
      end
  end.

Local Ltac2 espec_run (h:ident) (s:spec) : unit :=
  let tel := telescope (Constr.type (Control.hyp h)) in
  exec h (plan s tel).

(* * Entry points *)

Local Ltac2 dest_var (c:constr) : ident :=
  match Unsafe.kind c with
  | Unsafe.Var x => x
  | _ => invalid_arg "dest_var"
  end.

(* Build the new hypothesis name (fresh), and replace h by it if
   replaceb. If h is not a variable, it is first copied as a temporary
   hypothesis whose base name is tmp. *)
Local Ltac2 espec_gen_noinst (h:constr) (s:spec) (tmp:ident) (name:ident) (replaceb:bool) :=
  if is_var h
  then
    let h := dest_var h in
    if replaceb
    then assert_evar name > [ espec_run h s | Std.clear [h]; Std.rename [(name, h)] ]
    else assert_evar name > [ espec_run h s | ]
  else
    (* replaceb should be false in this case. *)
    let h' := Fresh.in_goal tmp in
    Std.specialize (h , Std.NoBindings) (Some (Std.IntroNaming (Std.IntroIdentifier h')));
    assert_evar name > [ espec_run h' s | Std.clear [h'] ].

(* * Direct instantiations: especialize H (x:=v) ...

   They are applied first, by the native "specialize H with (x:=v)",
   which keeps the other binders (with their names) quantified. Then
   the engine above is called on the result. *)

(* The numbers of the premises of tel instantiated directly (by name,
   the first binder with this name). *)
Local Ltac2 instantiated_premises (tel:binder_info list) (names:ident list) : int list :=
  let rec go tel names :=
    match tel with
    | [] => []
    | b :: tel' =>
        let by_name :=
          match b.(bname) with
          | Some x => remove_ident x names
          | None => None
          end in
        match by_name with
        | Some names' =>
            match b.(num) with
            | Some k => k :: go tel' names'
            | None => go tel' names'
            end
        | None => go tel' names
        end
    end in
  go tel names.

(* The user's premise numbers refer to the hypothesis before the direct
   instantiations, translate them for the hypothesis after them. *)
Local Ltac2 renumber (tel:binder_info list) (names:ident list) (p:premises) : premises :=
  let gone := instantiated_premises tel names in
  let total := nb_premises tel in
  let nb_gone_le k := List.length (List.filter (fun m => Int.le m k) gone) in
  let check_exists k :=
    if Int.gt k total
    then user_error (fprintf "premise %i does not exist (the hypothesis has %i non-dependent premises)." k total)
    else () in
  let shift k :=
    check_exists k;
    if List.mem Int.equal k gone
    then user_error (fprintf "premise %i is instantiated directly." k)
    else Int.sub k (nb_gone_le k) in
  match p with
  | AtNums l => AtNums (List.map shift l)
  | Until m => check_exists m; Until (Int.sub m (nb_gone_le m))
  | All => All
  | Target t => Target (shift t)
  end.

Local Ltac2 espec_gen (h:constr) (binds:(ident * constr) list) (s:spec) (tmp:ident) (name:ident) (replaceb:bool) :=
  let name_of b := match b with (x, _) => x end in
  List.iter (fun b =>
               let x := name_of b in
               if List.mem Ident.equal x (s.(evars))
               then user_error (fprintf "%I is both instantiated and given after 'with'." x)
               else ()) binds;
  match binds with
  | [] => espec_gen_noinst h s tmp name replaceb
  | _ :: _ =>
      let tel := telescope (Constr.type h) in
      let s := { evars := s.(evars); prems := renumber tel (List.map name_of binds) (s.(prems)) } in
      let bl := Std.ExplicitBindings
                  (List.map (fun b => match b with (x, c) => (Std.NamedHyp x, c) end) binds) in
      if Bool.and (is_var h) replaceb
      then
        (* specialize h in place, then replace it by the result. *)
        (Std.specialize (h, bl) None;
         espec_gen_noinst h s tmp name true)
      else
        (* h is kept: work on a specialized copy. *)
        let h' := Fresh.in_goal tmp in
        Std.specialize (h, bl) (Some (Std.IntroNaming (Std.IntroIdentifier h')));
        espec_gen_noinst (Control.hyp h') s tmp name false;
        (* Remove the copy, from the subgoals too. *)
        Control.enter (fun () =>
          if List.exist (fun d => match d with (x, _, _) => Ident.equal x h' end) (Control.hyps ())
          then Std.clear [h'] else ())
  end.

(* Premise numbers given by the user: >= 1 and no duplicates. *)
Local Ltac2 check_premise_numbers (li:int list) : unit :=
  List.iter (fun i => if Int.lt i 1
                      then user_error (fprintf "premise numbers start at 1 (got %i)." i)
                      else ()) li;
  let rec check_dup l :=
    match l with
    | i :: l' =>
        match l' with
        | j :: _ =>
            if Int.equal i j
            then user_error (fprintf "premise %i is given twice." i)
            else check_dup l'
        | [] => ()
        end
    | [] => ()
    end in
  check_dup (List.sort Int.compare li).

(* * Interface with Ltac1 notations *)

(* The notations (generated, see below) call espec_ltac1 or
   prem_ltac1. Their arguments are the Ltac1 values of the notation;
   the static information (which clauses are present) is given by the
   following types. *)

(* The clause about premises. *)
Local Ltac2 Type prem_arg := [
  | PNone              (* no clause: only "with" *)
  | PAt (Ltac1.t)      (* at i,j *)
  | PAll               (* at * *)
  | PUntil (Ltac1.t)   (* until i *)
].

(* The "as" clause. *)
Local Ltac2 Type as_arg := [
  | AsNone             (* replace the hypothesis (especialize) *)
  | AsAuto (Ltac1.t)   (* as ?, the name is computed by the notation *)
  | AsIdent (Ltac1.t)  (* as name *)
].

Local Ltac2 to_ident (x:Ltac1.t) : ident := Option.get (Ltac1.to_ident x).
Local Ltac2 to_int (x:Ltac1.t) : int := Option.get (Ltac1.to_int x).
Local Ltac2 to_ident_list (l:Ltac1.t) : ident list := List.map to_ident (Option.get (Ltac1.to_list l)).
Local Ltac2 to_int_list (l:Ltac1.t) : int list := List.map to_int (Option.get (Ltac1.to_list l)).
Local Ltac2 to_binds (l:(Ltac1.t * Ltac1.t) list) : (ident * constr) list :=
  List.map (fun b => match b with (x, v) => (to_ident x, Option.get (Ltac1.to_constr v)) end) l.

Local Ltac2 no_as_error () :=
  Control.zero (Tactic_failure (Some (fprintf "You must provide a name with 'as'."))).

(* especialize h (x1:=v1)...(xk:=vk) <p> with <levars> as <a> *)
Local Ltac2 espec_ltac1 (h:Ltac1.t) (binds:(Ltac1.t * Ltac1.t) list) (p:prem_arg)
  (levars:Ltac1.t option) (a:as_arg) : unit :=
  let h := Option.get (Ltac1.to_constr h) in
  let binds := to_binds binds in
  let evars := match levars with Some l => to_ident_list l | None => [] end in
  let prems :=
    match p with
    | PNone => AtNums []
    | PAt li => let li := to_int_list li in check_premise_numbers li; AtNums li
    | PAll => All
    | PUntil li =>
        match to_int_list li with
        | [i] => check_premise_numbers [i]; Until i
        | _ => Control.zero (Tactic_failure
                               (Some (fprintf "In 'specialize X until I', I must be a singleton.")))
        end
    end in
  let s := { evars := evars; prems := prems } in
  match a with
  | AsNone =>
      (* The new hypothesis is renamed as h at the end, any fresh name will do. *)
      if is_var h then espec_gen h binds s @H (Fresh.in_goal @H_spec_) true else no_as_error ()
  | AsAuto x => espec_gen h binds s @H (to_ident x) false
  | AsIdent x => espec_gen h binds s @H (to_ident x) false
  end.

(* assert premise n of h (x1:=v1)...(xk:=vk) with <levars> as <a>.
   Creates a new subgoal, based on the nth premise of h. h is not
   modified. *)
Local Ltac2 prem_ltac1 (h:Ltac1.t) (binds:(Ltac1.t * Ltac1.t) list) (n:Ltac1.t)
  (levars:Ltac1.t option) (a:as_arg) : unit :=
  let h := Option.get (Ltac1.to_constr h) in
  let binds := to_binds binds in
  let n := to_int n in
  check_premise_numbers [n];
  let evars := match levars with Some l => to_ident_list l | None => [] end in
  let s := { evars := evars; prems := Target n } in
  let name := match a with
              | AsNone => Fresh.in_goal @H
              | AsAuto x => to_ident x
              | AsIdent x => to_ident x
              end in
  espec_gen h binds s @H_temp name false.

(* * Notations *)

(* The notations between the BEGIN/END markers are generated by
   resources/gen_especialize_notations.py (make notations). Do not edit
   them by hand. *)

(* Name used by "as ?": H_spec_ for the hypothesis or constant H. *)
Ltac gen_hyp_name h := match goal with
                       | |- _ => let _ := is_var h in fresh h "_spec_"
                       | |- _ => fresh "H_spec_"
                       end.

(* Name used by "assert premise ... as ?": H_prem_ for the hypothesis or constant H. *)
Ltac gen_prem_name h := match goal with
                        | |- _ => let _ := is_var h in fresh h "_prem_"
                        | |- _ => fresh "H_prem_"
                        end.

(* BEGIN GENERATED NOTATIONS *)
(* assert premise, 0 instantiation(s) *)

Tactic Notation "assert" "premise" int(n) "of" constr(h) :=
  let tac := ltac2:(n h |- prem_ltac1 h [] n None AsNone) in
  tac n h.

Tactic Notation "assert" "premise" int(n) "of" constr(h) "as" ident(newH) :=
  let tac := ltac2:(n h newH |- prem_ltac1 h [] n None (AsIdent newH)) in
  tac n h newH.

Tactic Notation "assert" "premise" int(n) "of" constr(h) "as" "?" :=
  let newH := gen_prem_name h in
  let tac := ltac2:(n h newH |- prem_ltac1 h [] n None (AsAuto newH)) in
  tac n h ident:(newH).

Tactic Notation "assert" "premise" int(n) "of" constr(h) "with" ne_ident_list_sep(levars,",") :=
  let tac := ltac2:(n h levars |- prem_ltac1 h [] n (Some levars) AsNone) in
  tac n h levars.

Tactic Notation "assert" "premise" int(n) "of" constr(h) "with" ne_ident_list_sep(levars,",") "as" ident(newH) :=
  let tac := ltac2:(n h levars newH |- prem_ltac1 h [] n (Some levars) (AsIdent newH)) in
  tac n h levars newH.

Tactic Notation "assert" "premise" int(n) "of" constr(h) "with" ne_ident_list_sep(levars,",") "as" "?" :=
  let newH := gen_prem_name h in
  let tac := ltac2:(n h levars newH |- prem_ltac1 h [] n (Some levars) (AsAuto newH)) in
  tac n h levars ident:(newH).

(* assert premise, 1 instantiation(s) *)

Tactic Notation "assert" "premise" int(n) "of" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" :=
  let tac := ltac2:(n h x1 v1 |- prem_ltac1 h [(x1, v1)] n None AsNone) in
  tac n h x1 v1.

Tactic Notation "assert" "premise" int(n) "of" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "as" ident(newH) :=
  let tac := ltac2:(n h x1 v1 newH |- prem_ltac1 h [(x1, v1)] n None (AsIdent newH)) in
  tac n h x1 v1 newH.

Tactic Notation "assert" "premise" int(n) "of" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "as" "?" :=
  let newH := gen_prem_name h in
  let tac := ltac2:(n h x1 v1 newH |- prem_ltac1 h [(x1, v1)] n None (AsAuto newH)) in
  tac n h x1 v1 ident:(newH).

Tactic Notation "assert" "premise" int(n) "of" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "with" ne_ident_list_sep(levars,",") :=
  let tac := ltac2:(n h x1 v1 levars |- prem_ltac1 h [(x1, v1)] n (Some levars) AsNone) in
  tac n h x1 v1 levars.

Tactic Notation "assert" "premise" int(n) "of" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "with" ne_ident_list_sep(levars,",") "as" ident(newH) :=
  let tac := ltac2:(n h x1 v1 levars newH |- prem_ltac1 h [(x1, v1)] n (Some levars) (AsIdent newH)) in
  tac n h x1 v1 levars newH.

Tactic Notation "assert" "premise" int(n) "of" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "with" ne_ident_list_sep(levars,",") "as" "?" :=
  let newH := gen_prem_name h in
  let tac := ltac2:(n h x1 v1 levars newH |- prem_ltac1 h [(x1, v1)] n (Some levars) (AsAuto newH)) in
  tac n h x1 v1 levars ident:(newH).

(* assert premise, 2 instantiation(s) *)

Tactic Notation "assert" "premise" int(n) "of" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" :=
  let tac := ltac2:(n h x1 v1 x2 v2 |- prem_ltac1 h [(x1, v1); (x2, v2)] n None AsNone) in
  tac n h x1 v1 x2 v2.

Tactic Notation "assert" "premise" int(n) "of" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "as" ident(newH) :=
  let tac := ltac2:(n h x1 v1 x2 v2 newH |- prem_ltac1 h [(x1, v1); (x2, v2)] n None (AsIdent newH)) in
  tac n h x1 v1 x2 v2 newH.

Tactic Notation "assert" "premise" int(n) "of" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "as" "?" :=
  let newH := gen_prem_name h in
  let tac := ltac2:(n h x1 v1 x2 v2 newH |- prem_ltac1 h [(x1, v1); (x2, v2)] n None (AsAuto newH)) in
  tac n h x1 v1 x2 v2 ident:(newH).

Tactic Notation "assert" "premise" int(n) "of" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "with" ne_ident_list_sep(levars,",") :=
  let tac := ltac2:(n h x1 v1 x2 v2 levars |- prem_ltac1 h [(x1, v1); (x2, v2)] n (Some levars) AsNone) in
  tac n h x1 v1 x2 v2 levars.

Tactic Notation "assert" "premise" int(n) "of" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "with" ne_ident_list_sep(levars,",") "as" ident(newH) :=
  let tac := ltac2:(n h x1 v1 x2 v2 levars newH |- prem_ltac1 h [(x1, v1); (x2, v2)] n (Some levars) (AsIdent newH)) in
  tac n h x1 v1 x2 v2 levars newH.

Tactic Notation "assert" "premise" int(n) "of" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "with" ne_ident_list_sep(levars,",") "as" "?" :=
  let newH := gen_prem_name h in
  let tac := ltac2:(n h x1 v1 x2 v2 levars newH |- prem_ltac1 h [(x1, v1); (x2, v2)] n (Some levars) (AsAuto newH)) in
  tac n h x1 v1 x2 v2 levars ident:(newH).

(* assert premise, 3 instantiation(s) *)

Tactic Notation "assert" "premise" int(n) "of" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" :=
  let tac := ltac2:(n h x1 v1 x2 v2 x3 v3 |- prem_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] n None AsNone) in
  tac n h x1 v1 x2 v2 x3 v3.

Tactic Notation "assert" "premise" int(n) "of" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "as" ident(newH) :=
  let tac := ltac2:(n h x1 v1 x2 v2 x3 v3 newH |- prem_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] n None (AsIdent newH)) in
  tac n h x1 v1 x2 v2 x3 v3 newH.

Tactic Notation "assert" "premise" int(n) "of" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "as" "?" :=
  let newH := gen_prem_name h in
  let tac := ltac2:(n h x1 v1 x2 v2 x3 v3 newH |- prem_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] n None (AsAuto newH)) in
  tac n h x1 v1 x2 v2 x3 v3 ident:(newH).

Tactic Notation "assert" "premise" int(n) "of" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "with" ne_ident_list_sep(levars,",") :=
  let tac := ltac2:(n h x1 v1 x2 v2 x3 v3 levars |- prem_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] n (Some levars) AsNone) in
  tac n h x1 v1 x2 v2 x3 v3 levars.

Tactic Notation "assert" "premise" int(n) "of" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "with" ne_ident_list_sep(levars,",") "as" ident(newH) :=
  let tac := ltac2:(n h x1 v1 x2 v2 x3 v3 levars newH |- prem_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] n (Some levars) (AsIdent newH)) in
  tac n h x1 v1 x2 v2 x3 v3 levars newH.

Tactic Notation "assert" "premise" int(n) "of" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "with" ne_ident_list_sep(levars,",") "as" "?" :=
  let newH := gen_prem_name h in
  let tac := ltac2:(n h x1 v1 x2 v2 x3 v3 levars newH |- prem_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] n (Some levars) (AsAuto newH)) in
  tac n h x1 v1 x2 v2 x3 v3 levars ident:(newH).

(* assert premise, 4 instantiation(s) *)

Tactic Notation "assert" "premise" int(n) "of" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" :=
  let tac := ltac2:(n h x1 v1 x2 v2 x3 v3 x4 v4 |- prem_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] n None AsNone) in
  tac n h x1 v1 x2 v2 x3 v3 x4 v4.

Tactic Notation "assert" "premise" int(n) "of" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "as" ident(newH) :=
  let tac := ltac2:(n h x1 v1 x2 v2 x3 v3 x4 v4 newH |- prem_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] n None (AsIdent newH)) in
  tac n h x1 v1 x2 v2 x3 v3 x4 v4 newH.

Tactic Notation "assert" "premise" int(n) "of" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "as" "?" :=
  let newH := gen_prem_name h in
  let tac := ltac2:(n h x1 v1 x2 v2 x3 v3 x4 v4 newH |- prem_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] n None (AsAuto newH)) in
  tac n h x1 v1 x2 v2 x3 v3 x4 v4 ident:(newH).

Tactic Notation "assert" "premise" int(n) "of" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "with" ne_ident_list_sep(levars,",") :=
  let tac := ltac2:(n h x1 v1 x2 v2 x3 v3 x4 v4 levars |- prem_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] n (Some levars) AsNone) in
  tac n h x1 v1 x2 v2 x3 v3 x4 v4 levars.

Tactic Notation "assert" "premise" int(n) "of" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "with" ne_ident_list_sep(levars,",") "as" ident(newH) :=
  let tac := ltac2:(n h x1 v1 x2 v2 x3 v3 x4 v4 levars newH |- prem_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] n (Some levars) (AsIdent newH)) in
  tac n h x1 v1 x2 v2 x3 v3 x4 v4 levars newH.

Tactic Notation "assert" "premise" int(n) "of" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "with" ne_ident_list_sep(levars,",") "as" "?" :=
  let newH := gen_prem_name h in
  let tac := ltac2:(n h x1 v1 x2 v2 x3 v3 x4 v4 levars newH |- prem_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] n (Some levars) (AsAuto newH)) in
  tac n h x1 v1 x2 v2 x3 v3 x4 v4 levars ident:(newH).

(* assert premise, 5 instantiation(s) *)

Tactic Notation "assert" "premise" int(n) "of" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" :=
  let tac := ltac2:(n h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 |- prem_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] n None AsNone) in
  tac n h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5.

Tactic Notation "assert" "premise" int(n) "of" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "as" ident(newH) :=
  let tac := ltac2:(n h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 newH |- prem_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] n None (AsIdent newH)) in
  tac n h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 newH.

Tactic Notation "assert" "premise" int(n) "of" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "as" "?" :=
  let newH := gen_prem_name h in
  let tac := ltac2:(n h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 newH |- prem_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] n None (AsAuto newH)) in
  tac n h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 ident:(newH).

Tactic Notation "assert" "premise" int(n) "of" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "with" ne_ident_list_sep(levars,",") :=
  let tac := ltac2:(n h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars |- prem_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] n (Some levars) AsNone) in
  tac n h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars.

Tactic Notation "assert" "premise" int(n) "of" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "with" ne_ident_list_sep(levars,",") "as" ident(newH) :=
  let tac := ltac2:(n h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars newH |- prem_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] n (Some levars) (AsIdent newH)) in
  tac n h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars newH.

Tactic Notation "assert" "premise" int(n) "of" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "with" ne_ident_list_sep(levars,",") "as" "?" :=
  let newH := gen_prem_name h in
  let tac := ltac2:(n h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars newH |- prem_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] n (Some levars) (AsAuto newH)) in
  tac n h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars ident:(newH).

(* especialize, 0 instantiation(s) *)

Tactic Notation "especialize" constr(h) "with" ne_ident_list_sep(levars,",") :=
  let tac := ltac2:(h levars |- espec_ltac1 h [] PNone (Some levars) AsNone) in
  tac h levars.

Tactic Notation "especialize" constr(h) "with" ne_ident_list_sep(levars,",") "as" ident(newH) :=
  let tac := ltac2:(h levars newH |- espec_ltac1 h [] PNone (Some levars) (AsIdent newH)) in
  tac h levars newH.

Tactic Notation "especialize" constr(h) "with" ne_ident_list_sep(levars,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h levars newH |- espec_ltac1 h [] PNone (Some levars) (AsAuto newH)) in
  tac h levars ident:(newH).

Tactic Notation "especialize" constr(h) "at" ne_integer_list_sep(li,",") :=
  let tac := ltac2:(h li |- espec_ltac1 h [] (PAt li) None AsNone) in
  tac h li.

Tactic Notation "especialize" constr(h) "at" ne_integer_list_sep(li,",") "as" ident(newH) :=
  let tac := ltac2:(h li newH |- espec_ltac1 h [] (PAt li) None (AsIdent newH)) in
  tac h li newH.

Tactic Notation "especialize" constr(h) "at" ne_integer_list_sep(li,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h li newH |- espec_ltac1 h [] (PAt li) None (AsAuto newH)) in
  tac h li ident:(newH).

Tactic Notation "especialize" constr(h) "at" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") :=
  let tac := ltac2:(h li levars |- espec_ltac1 h [] (PAt li) (Some levars) AsNone) in
  tac h li levars.

Tactic Notation "especialize" constr(h) "with" ne_ident_list_sep(levars,",") "at" ne_integer_list_sep(li,",") :=
  let tac := ltac2:(h levars li |- espec_ltac1 h [] (PAt li) (Some levars) AsNone) in
  tac h levars li.

Tactic Notation "especialize" constr(h) "at" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") "as" ident(newH) :=
  let tac := ltac2:(h li levars newH |- espec_ltac1 h [] (PAt li) (Some levars) (AsIdent newH)) in
  tac h li levars newH.

Tactic Notation "especialize" constr(h) "with" ne_ident_list_sep(levars,",") "at" ne_integer_list_sep(li,",") "as" ident(newH) :=
  let tac := ltac2:(h levars li newH |- espec_ltac1 h [] (PAt li) (Some levars) (AsIdent newH)) in
  tac h levars li newH.

Tactic Notation "especialize" constr(h) "at" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h li levars newH |- espec_ltac1 h [] (PAt li) (Some levars) (AsAuto newH)) in
  tac h li levars ident:(newH).

Tactic Notation "especialize" constr(h) "with" ne_ident_list_sep(levars,",") "at" ne_integer_list_sep(li,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h levars li newH |- espec_ltac1 h [] (PAt li) (Some levars) (AsAuto newH)) in
  tac h levars li ident:(newH).

Tactic Notation "especialize" constr(h) "at" "*" :=
  let tac := ltac2:(h |- espec_ltac1 h [] PAll None AsNone) in
  tac h.

Tactic Notation "especialize" constr(h) "at" "*" "as" ident(newH) :=
  let tac := ltac2:(h newH |- espec_ltac1 h [] PAll None (AsIdent newH)) in
  tac h newH.

Tactic Notation "especialize" constr(h) "at" "*" "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h newH |- espec_ltac1 h [] PAll None (AsAuto newH)) in
  tac h ident:(newH).

Tactic Notation "especialize" constr(h) "at" "*" "with" ne_ident_list_sep(levars,",") :=
  let tac := ltac2:(h levars |- espec_ltac1 h [] PAll (Some levars) AsNone) in
  tac h levars.

Tactic Notation "especialize" constr(h) "with" ne_ident_list_sep(levars,",") "at" "*" :=
  let tac := ltac2:(h levars |- espec_ltac1 h [] PAll (Some levars) AsNone) in
  tac h levars.

Tactic Notation "especialize" constr(h) "at" "*" "with" ne_ident_list_sep(levars,",") "as" ident(newH) :=
  let tac := ltac2:(h levars newH |- espec_ltac1 h [] PAll (Some levars) (AsIdent newH)) in
  tac h levars newH.

Tactic Notation "especialize" constr(h) "with" ne_ident_list_sep(levars,",") "at" "*" "as" ident(newH) :=
  let tac := ltac2:(h levars newH |- espec_ltac1 h [] PAll (Some levars) (AsIdent newH)) in
  tac h levars newH.

Tactic Notation "especialize" constr(h) "at" "*" "with" ne_ident_list_sep(levars,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h levars newH |- espec_ltac1 h [] PAll (Some levars) (AsAuto newH)) in
  tac h levars ident:(newH).

Tactic Notation "especialize" constr(h) "with" ne_ident_list_sep(levars,",") "at" "*" "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h levars newH |- espec_ltac1 h [] PAll (Some levars) (AsAuto newH)) in
  tac h levars ident:(newH).

Tactic Notation "especialize" constr(h) "until" ne_integer_list_sep(li,",") :=
  let tac := ltac2:(h li |- espec_ltac1 h [] (PUntil li) None AsNone) in
  tac h li.

Tactic Notation "especialize" constr(h) "until" ne_integer_list_sep(li,",") "as" ident(newH) :=
  let tac := ltac2:(h li newH |- espec_ltac1 h [] (PUntil li) None (AsIdent newH)) in
  tac h li newH.

Tactic Notation "especialize" constr(h) "until" ne_integer_list_sep(li,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h li newH |- espec_ltac1 h [] (PUntil li) None (AsAuto newH)) in
  tac h li ident:(newH).

Tactic Notation "especialize" constr(h) "until" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") :=
  let tac := ltac2:(h li levars |- espec_ltac1 h [] (PUntil li) (Some levars) AsNone) in
  tac h li levars.

Tactic Notation "especialize" constr(h) "with" ne_ident_list_sep(levars,",") "until" ne_integer_list_sep(li,",") :=
  let tac := ltac2:(h levars li |- espec_ltac1 h [] (PUntil li) (Some levars) AsNone) in
  tac h levars li.

Tactic Notation "especialize" constr(h) "until" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") "as" ident(newH) :=
  let tac := ltac2:(h li levars newH |- espec_ltac1 h [] (PUntil li) (Some levars) (AsIdent newH)) in
  tac h li levars newH.

Tactic Notation "especialize" constr(h) "with" ne_ident_list_sep(levars,",") "until" ne_integer_list_sep(li,",") "as" ident(newH) :=
  let tac := ltac2:(h levars li newH |- espec_ltac1 h [] (PUntil li) (Some levars) (AsIdent newH)) in
  tac h levars li newH.

Tactic Notation "especialize" constr(h) "until" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h li levars newH |- espec_ltac1 h [] (PUntil li) (Some levars) (AsAuto newH)) in
  tac h li levars ident:(newH).

Tactic Notation "especialize" constr(h) "with" ne_ident_list_sep(levars,",") "until" ne_integer_list_sep(li,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h levars li newH |- espec_ltac1 h [] (PUntil li) (Some levars) (AsAuto newH)) in
  tac h levars li ident:(newH).

(* especialize, 1 instantiation(s) *)

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" :=
  let tac := ltac2:(h x1 v1 |- espec_ltac1 h [(x1, v1)] PNone None AsNone) in
  tac h x1 v1.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 newH |- espec_ltac1 h [(x1, v1)] PNone None (AsIdent newH)) in
  tac h x1 v1 newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 newH |- espec_ltac1 h [(x1, v1)] PNone None (AsAuto newH)) in
  tac h x1 v1 ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "with" ne_ident_list_sep(levars,",") :=
  let tac := ltac2:(h x1 v1 levars |- espec_ltac1 h [(x1, v1)] PNone (Some levars) AsNone) in
  tac h x1 v1 levars.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "with" ne_ident_list_sep(levars,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 levars newH |- espec_ltac1 h [(x1, v1)] PNone (Some levars) (AsIdent newH)) in
  tac h x1 v1 levars newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "with" ne_ident_list_sep(levars,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 levars newH |- espec_ltac1 h [(x1, v1)] PNone (Some levars) (AsAuto newH)) in
  tac h x1 v1 levars ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "at" ne_integer_list_sep(li,",") :=
  let tac := ltac2:(h x1 v1 li |- espec_ltac1 h [(x1, v1)] (PAt li) None AsNone) in
  tac h x1 v1 li.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "at" ne_integer_list_sep(li,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 li newH |- espec_ltac1 h [(x1, v1)] (PAt li) None (AsIdent newH)) in
  tac h x1 v1 li newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "at" ne_integer_list_sep(li,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 li newH |- espec_ltac1 h [(x1, v1)] (PAt li) None (AsAuto newH)) in
  tac h x1 v1 li ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "at" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") :=
  let tac := ltac2:(h x1 v1 li levars |- espec_ltac1 h [(x1, v1)] (PAt li) (Some levars) AsNone) in
  tac h x1 v1 li levars.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "with" ne_ident_list_sep(levars,",") "at" ne_integer_list_sep(li,",") :=
  let tac := ltac2:(h x1 v1 levars li |- espec_ltac1 h [(x1, v1)] (PAt li) (Some levars) AsNone) in
  tac h x1 v1 levars li.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "at" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 li levars newH |- espec_ltac1 h [(x1, v1)] (PAt li) (Some levars) (AsIdent newH)) in
  tac h x1 v1 li levars newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "with" ne_ident_list_sep(levars,",") "at" ne_integer_list_sep(li,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 levars li newH |- espec_ltac1 h [(x1, v1)] (PAt li) (Some levars) (AsIdent newH)) in
  tac h x1 v1 levars li newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "at" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 li levars newH |- espec_ltac1 h [(x1, v1)] (PAt li) (Some levars) (AsAuto newH)) in
  tac h x1 v1 li levars ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "with" ne_ident_list_sep(levars,",") "at" ne_integer_list_sep(li,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 levars li newH |- espec_ltac1 h [(x1, v1)] (PAt li) (Some levars) (AsAuto newH)) in
  tac h x1 v1 levars li ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "at" "*" :=
  let tac := ltac2:(h x1 v1 |- espec_ltac1 h [(x1, v1)] PAll None AsNone) in
  tac h x1 v1.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "at" "*" "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 newH |- espec_ltac1 h [(x1, v1)] PAll None (AsIdent newH)) in
  tac h x1 v1 newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "at" "*" "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 newH |- espec_ltac1 h [(x1, v1)] PAll None (AsAuto newH)) in
  tac h x1 v1 ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "at" "*" "with" ne_ident_list_sep(levars,",") :=
  let tac := ltac2:(h x1 v1 levars |- espec_ltac1 h [(x1, v1)] PAll (Some levars) AsNone) in
  tac h x1 v1 levars.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "with" ne_ident_list_sep(levars,",") "at" "*" :=
  let tac := ltac2:(h x1 v1 levars |- espec_ltac1 h [(x1, v1)] PAll (Some levars) AsNone) in
  tac h x1 v1 levars.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "at" "*" "with" ne_ident_list_sep(levars,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 levars newH |- espec_ltac1 h [(x1, v1)] PAll (Some levars) (AsIdent newH)) in
  tac h x1 v1 levars newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "with" ne_ident_list_sep(levars,",") "at" "*" "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 levars newH |- espec_ltac1 h [(x1, v1)] PAll (Some levars) (AsIdent newH)) in
  tac h x1 v1 levars newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "at" "*" "with" ne_ident_list_sep(levars,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 levars newH |- espec_ltac1 h [(x1, v1)] PAll (Some levars) (AsAuto newH)) in
  tac h x1 v1 levars ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "with" ne_ident_list_sep(levars,",") "at" "*" "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 levars newH |- espec_ltac1 h [(x1, v1)] PAll (Some levars) (AsAuto newH)) in
  tac h x1 v1 levars ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "until" ne_integer_list_sep(li,",") :=
  let tac := ltac2:(h x1 v1 li |- espec_ltac1 h [(x1, v1)] (PUntil li) None AsNone) in
  tac h x1 v1 li.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "until" ne_integer_list_sep(li,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 li newH |- espec_ltac1 h [(x1, v1)] (PUntil li) None (AsIdent newH)) in
  tac h x1 v1 li newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "until" ne_integer_list_sep(li,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 li newH |- espec_ltac1 h [(x1, v1)] (PUntil li) None (AsAuto newH)) in
  tac h x1 v1 li ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "until" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") :=
  let tac := ltac2:(h x1 v1 li levars |- espec_ltac1 h [(x1, v1)] (PUntil li) (Some levars) AsNone) in
  tac h x1 v1 li levars.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "with" ne_ident_list_sep(levars,",") "until" ne_integer_list_sep(li,",") :=
  let tac := ltac2:(h x1 v1 levars li |- espec_ltac1 h [(x1, v1)] (PUntil li) (Some levars) AsNone) in
  tac h x1 v1 levars li.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "until" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 li levars newH |- espec_ltac1 h [(x1, v1)] (PUntil li) (Some levars) (AsIdent newH)) in
  tac h x1 v1 li levars newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "with" ne_ident_list_sep(levars,",") "until" ne_integer_list_sep(li,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 levars li newH |- espec_ltac1 h [(x1, v1)] (PUntil li) (Some levars) (AsIdent newH)) in
  tac h x1 v1 levars li newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "until" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 li levars newH |- espec_ltac1 h [(x1, v1)] (PUntil li) (Some levars) (AsAuto newH)) in
  tac h x1 v1 li levars ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "with" ne_ident_list_sep(levars,",") "until" ne_integer_list_sep(li,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 levars li newH |- espec_ltac1 h [(x1, v1)] (PUntil li) (Some levars) (AsAuto newH)) in
  tac h x1 v1 levars li ident:(newH).

(* especialize, 2 instantiation(s) *)

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" :=
  let tac := ltac2:(h x1 v1 x2 v2 |- espec_ltac1 h [(x1, v1); (x2, v2)] PNone None AsNone) in
  tac h x1 v1 x2 v2.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 newH |- espec_ltac1 h [(x1, v1); (x2, v2)] PNone None (AsIdent newH)) in
  tac h x1 v1 x2 v2 newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 newH |- espec_ltac1 h [(x1, v1); (x2, v2)] PNone None (AsAuto newH)) in
  tac h x1 v1 x2 v2 ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "with" ne_ident_list_sep(levars,",") :=
  let tac := ltac2:(h x1 v1 x2 v2 levars |- espec_ltac1 h [(x1, v1); (x2, v2)] PNone (Some levars) AsNone) in
  tac h x1 v1 x2 v2 levars.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "with" ne_ident_list_sep(levars,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 levars newH |- espec_ltac1 h [(x1, v1); (x2, v2)] PNone (Some levars) (AsIdent newH)) in
  tac h x1 v1 x2 v2 levars newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "with" ne_ident_list_sep(levars,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 levars newH |- espec_ltac1 h [(x1, v1); (x2, v2)] PNone (Some levars) (AsAuto newH)) in
  tac h x1 v1 x2 v2 levars ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "at" ne_integer_list_sep(li,",") :=
  let tac := ltac2:(h x1 v1 x2 v2 li |- espec_ltac1 h [(x1, v1); (x2, v2)] (PAt li) None AsNone) in
  tac h x1 v1 x2 v2 li.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "at" ne_integer_list_sep(li,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 li newH |- espec_ltac1 h [(x1, v1); (x2, v2)] (PAt li) None (AsIdent newH)) in
  tac h x1 v1 x2 v2 li newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "at" ne_integer_list_sep(li,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 li newH |- espec_ltac1 h [(x1, v1); (x2, v2)] (PAt li) None (AsAuto newH)) in
  tac h x1 v1 x2 v2 li ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "at" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") :=
  let tac := ltac2:(h x1 v1 x2 v2 li levars |- espec_ltac1 h [(x1, v1); (x2, v2)] (PAt li) (Some levars) AsNone) in
  tac h x1 v1 x2 v2 li levars.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "with" ne_ident_list_sep(levars,",") "at" ne_integer_list_sep(li,",") :=
  let tac := ltac2:(h x1 v1 x2 v2 levars li |- espec_ltac1 h [(x1, v1); (x2, v2)] (PAt li) (Some levars) AsNone) in
  tac h x1 v1 x2 v2 levars li.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "at" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 li levars newH |- espec_ltac1 h [(x1, v1); (x2, v2)] (PAt li) (Some levars) (AsIdent newH)) in
  tac h x1 v1 x2 v2 li levars newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "with" ne_ident_list_sep(levars,",") "at" ne_integer_list_sep(li,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 levars li newH |- espec_ltac1 h [(x1, v1); (x2, v2)] (PAt li) (Some levars) (AsIdent newH)) in
  tac h x1 v1 x2 v2 levars li newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "at" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 li levars newH |- espec_ltac1 h [(x1, v1); (x2, v2)] (PAt li) (Some levars) (AsAuto newH)) in
  tac h x1 v1 x2 v2 li levars ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "with" ne_ident_list_sep(levars,",") "at" ne_integer_list_sep(li,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 levars li newH |- espec_ltac1 h [(x1, v1); (x2, v2)] (PAt li) (Some levars) (AsAuto newH)) in
  tac h x1 v1 x2 v2 levars li ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "at" "*" :=
  let tac := ltac2:(h x1 v1 x2 v2 |- espec_ltac1 h [(x1, v1); (x2, v2)] PAll None AsNone) in
  tac h x1 v1 x2 v2.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "at" "*" "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 newH |- espec_ltac1 h [(x1, v1); (x2, v2)] PAll None (AsIdent newH)) in
  tac h x1 v1 x2 v2 newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "at" "*" "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 newH |- espec_ltac1 h [(x1, v1); (x2, v2)] PAll None (AsAuto newH)) in
  tac h x1 v1 x2 v2 ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "at" "*" "with" ne_ident_list_sep(levars,",") :=
  let tac := ltac2:(h x1 v1 x2 v2 levars |- espec_ltac1 h [(x1, v1); (x2, v2)] PAll (Some levars) AsNone) in
  tac h x1 v1 x2 v2 levars.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "with" ne_ident_list_sep(levars,",") "at" "*" :=
  let tac := ltac2:(h x1 v1 x2 v2 levars |- espec_ltac1 h [(x1, v1); (x2, v2)] PAll (Some levars) AsNone) in
  tac h x1 v1 x2 v2 levars.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "at" "*" "with" ne_ident_list_sep(levars,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 levars newH |- espec_ltac1 h [(x1, v1); (x2, v2)] PAll (Some levars) (AsIdent newH)) in
  tac h x1 v1 x2 v2 levars newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "with" ne_ident_list_sep(levars,",") "at" "*" "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 levars newH |- espec_ltac1 h [(x1, v1); (x2, v2)] PAll (Some levars) (AsIdent newH)) in
  tac h x1 v1 x2 v2 levars newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "at" "*" "with" ne_ident_list_sep(levars,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 levars newH |- espec_ltac1 h [(x1, v1); (x2, v2)] PAll (Some levars) (AsAuto newH)) in
  tac h x1 v1 x2 v2 levars ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "with" ne_ident_list_sep(levars,",") "at" "*" "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 levars newH |- espec_ltac1 h [(x1, v1); (x2, v2)] PAll (Some levars) (AsAuto newH)) in
  tac h x1 v1 x2 v2 levars ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "until" ne_integer_list_sep(li,",") :=
  let tac := ltac2:(h x1 v1 x2 v2 li |- espec_ltac1 h [(x1, v1); (x2, v2)] (PUntil li) None AsNone) in
  tac h x1 v1 x2 v2 li.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "until" ne_integer_list_sep(li,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 li newH |- espec_ltac1 h [(x1, v1); (x2, v2)] (PUntil li) None (AsIdent newH)) in
  tac h x1 v1 x2 v2 li newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "until" ne_integer_list_sep(li,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 li newH |- espec_ltac1 h [(x1, v1); (x2, v2)] (PUntil li) None (AsAuto newH)) in
  tac h x1 v1 x2 v2 li ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "until" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") :=
  let tac := ltac2:(h x1 v1 x2 v2 li levars |- espec_ltac1 h [(x1, v1); (x2, v2)] (PUntil li) (Some levars) AsNone) in
  tac h x1 v1 x2 v2 li levars.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "with" ne_ident_list_sep(levars,",") "until" ne_integer_list_sep(li,",") :=
  let tac := ltac2:(h x1 v1 x2 v2 levars li |- espec_ltac1 h [(x1, v1); (x2, v2)] (PUntil li) (Some levars) AsNone) in
  tac h x1 v1 x2 v2 levars li.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "until" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 li levars newH |- espec_ltac1 h [(x1, v1); (x2, v2)] (PUntil li) (Some levars) (AsIdent newH)) in
  tac h x1 v1 x2 v2 li levars newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "with" ne_ident_list_sep(levars,",") "until" ne_integer_list_sep(li,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 levars li newH |- espec_ltac1 h [(x1, v1); (x2, v2)] (PUntil li) (Some levars) (AsIdent newH)) in
  tac h x1 v1 x2 v2 levars li newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "until" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 li levars newH |- espec_ltac1 h [(x1, v1); (x2, v2)] (PUntil li) (Some levars) (AsAuto newH)) in
  tac h x1 v1 x2 v2 li levars ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "with" ne_ident_list_sep(levars,",") "until" ne_integer_list_sep(li,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 levars li newH |- espec_ltac1 h [(x1, v1); (x2, v2)] (PUntil li) (Some levars) (AsAuto newH)) in
  tac h x1 v1 x2 v2 levars li ident:(newH).

(* especialize, 3 instantiation(s) *)

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] PNone None AsNone) in
  tac h x1 v1 x2 v2 x3 v3.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] PNone None (AsIdent newH)) in
  tac h x1 v1 x2 v2 x3 v3 newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] PNone None (AsAuto newH)) in
  tac h x1 v1 x2 v2 x3 v3 ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "with" ne_ident_list_sep(levars,",") :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 levars |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] PNone (Some levars) AsNone) in
  tac h x1 v1 x2 v2 x3 v3 levars.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "with" ne_ident_list_sep(levars,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 levars newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] PNone (Some levars) (AsIdent newH)) in
  tac h x1 v1 x2 v2 x3 v3 levars newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "with" ne_ident_list_sep(levars,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 levars newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] PNone (Some levars) (AsAuto newH)) in
  tac h x1 v1 x2 v2 x3 v3 levars ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "at" ne_integer_list_sep(li,",") :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 li |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] (PAt li) None AsNone) in
  tac h x1 v1 x2 v2 x3 v3 li.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "at" ne_integer_list_sep(li,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 li newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] (PAt li) None (AsIdent newH)) in
  tac h x1 v1 x2 v2 x3 v3 li newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "at" ne_integer_list_sep(li,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 li newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] (PAt li) None (AsAuto newH)) in
  tac h x1 v1 x2 v2 x3 v3 li ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "at" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 li levars |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] (PAt li) (Some levars) AsNone) in
  tac h x1 v1 x2 v2 x3 v3 li levars.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "with" ne_ident_list_sep(levars,",") "at" ne_integer_list_sep(li,",") :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 levars li |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] (PAt li) (Some levars) AsNone) in
  tac h x1 v1 x2 v2 x3 v3 levars li.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "at" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 li levars newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] (PAt li) (Some levars) (AsIdent newH)) in
  tac h x1 v1 x2 v2 x3 v3 li levars newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "with" ne_ident_list_sep(levars,",") "at" ne_integer_list_sep(li,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 levars li newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] (PAt li) (Some levars) (AsIdent newH)) in
  tac h x1 v1 x2 v2 x3 v3 levars li newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "at" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 li levars newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] (PAt li) (Some levars) (AsAuto newH)) in
  tac h x1 v1 x2 v2 x3 v3 li levars ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "with" ne_ident_list_sep(levars,",") "at" ne_integer_list_sep(li,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 levars li newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] (PAt li) (Some levars) (AsAuto newH)) in
  tac h x1 v1 x2 v2 x3 v3 levars li ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "at" "*" :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] PAll None AsNone) in
  tac h x1 v1 x2 v2 x3 v3.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "at" "*" "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] PAll None (AsIdent newH)) in
  tac h x1 v1 x2 v2 x3 v3 newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "at" "*" "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] PAll None (AsAuto newH)) in
  tac h x1 v1 x2 v2 x3 v3 ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "at" "*" "with" ne_ident_list_sep(levars,",") :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 levars |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] PAll (Some levars) AsNone) in
  tac h x1 v1 x2 v2 x3 v3 levars.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "with" ne_ident_list_sep(levars,",") "at" "*" :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 levars |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] PAll (Some levars) AsNone) in
  tac h x1 v1 x2 v2 x3 v3 levars.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "at" "*" "with" ne_ident_list_sep(levars,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 levars newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] PAll (Some levars) (AsIdent newH)) in
  tac h x1 v1 x2 v2 x3 v3 levars newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "with" ne_ident_list_sep(levars,",") "at" "*" "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 levars newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] PAll (Some levars) (AsIdent newH)) in
  tac h x1 v1 x2 v2 x3 v3 levars newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "at" "*" "with" ne_ident_list_sep(levars,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 levars newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] PAll (Some levars) (AsAuto newH)) in
  tac h x1 v1 x2 v2 x3 v3 levars ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "with" ne_ident_list_sep(levars,",") "at" "*" "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 levars newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] PAll (Some levars) (AsAuto newH)) in
  tac h x1 v1 x2 v2 x3 v3 levars ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "until" ne_integer_list_sep(li,",") :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 li |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] (PUntil li) None AsNone) in
  tac h x1 v1 x2 v2 x3 v3 li.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "until" ne_integer_list_sep(li,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 li newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] (PUntil li) None (AsIdent newH)) in
  tac h x1 v1 x2 v2 x3 v3 li newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "until" ne_integer_list_sep(li,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 li newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] (PUntil li) None (AsAuto newH)) in
  tac h x1 v1 x2 v2 x3 v3 li ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "until" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 li levars |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] (PUntil li) (Some levars) AsNone) in
  tac h x1 v1 x2 v2 x3 v3 li levars.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "with" ne_ident_list_sep(levars,",") "until" ne_integer_list_sep(li,",") :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 levars li |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] (PUntil li) (Some levars) AsNone) in
  tac h x1 v1 x2 v2 x3 v3 levars li.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "until" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 li levars newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] (PUntil li) (Some levars) (AsIdent newH)) in
  tac h x1 v1 x2 v2 x3 v3 li levars newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "with" ne_ident_list_sep(levars,",") "until" ne_integer_list_sep(li,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 levars li newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] (PUntil li) (Some levars) (AsIdent newH)) in
  tac h x1 v1 x2 v2 x3 v3 levars li newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "until" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 li levars newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] (PUntil li) (Some levars) (AsAuto newH)) in
  tac h x1 v1 x2 v2 x3 v3 li levars ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "with" ne_ident_list_sep(levars,",") "until" ne_integer_list_sep(li,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 levars li newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3)] (PUntil li) (Some levars) (AsAuto newH)) in
  tac h x1 v1 x2 v2 x3 v3 levars li ident:(newH).

(* especialize, 4 instantiation(s) *)

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] PNone None AsNone) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] PNone None (AsIdent newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] PNone None (AsAuto newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "with" ne_ident_list_sep(levars,",") :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 levars |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] PNone (Some levars) AsNone) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 levars.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "with" ne_ident_list_sep(levars,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 levars newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] PNone (Some levars) (AsIdent newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 levars newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "with" ne_ident_list_sep(levars,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 levars newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] PNone (Some levars) (AsAuto newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 levars ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "at" ne_integer_list_sep(li,",") :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 li |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] (PAt li) None AsNone) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 li.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "at" ne_integer_list_sep(li,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 li newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] (PAt li) None (AsIdent newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 li newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "at" ne_integer_list_sep(li,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 li newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] (PAt li) None (AsAuto newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 li ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "at" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 li levars |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] (PAt li) (Some levars) AsNone) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 li levars.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "with" ne_ident_list_sep(levars,",") "at" ne_integer_list_sep(li,",") :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 levars li |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] (PAt li) (Some levars) AsNone) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 levars li.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "at" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 li levars newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] (PAt li) (Some levars) (AsIdent newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 li levars newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "with" ne_ident_list_sep(levars,",") "at" ne_integer_list_sep(li,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 levars li newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] (PAt li) (Some levars) (AsIdent newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 levars li newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "at" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 li levars newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] (PAt li) (Some levars) (AsAuto newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 li levars ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "with" ne_ident_list_sep(levars,",") "at" ne_integer_list_sep(li,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 levars li newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] (PAt li) (Some levars) (AsAuto newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 levars li ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "at" "*" :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] PAll None AsNone) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "at" "*" "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] PAll None (AsIdent newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "at" "*" "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] PAll None (AsAuto newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "at" "*" "with" ne_ident_list_sep(levars,",") :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 levars |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] PAll (Some levars) AsNone) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 levars.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "with" ne_ident_list_sep(levars,",") "at" "*" :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 levars |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] PAll (Some levars) AsNone) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 levars.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "at" "*" "with" ne_ident_list_sep(levars,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 levars newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] PAll (Some levars) (AsIdent newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 levars newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "with" ne_ident_list_sep(levars,",") "at" "*" "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 levars newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] PAll (Some levars) (AsIdent newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 levars newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "at" "*" "with" ne_ident_list_sep(levars,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 levars newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] PAll (Some levars) (AsAuto newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 levars ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "with" ne_ident_list_sep(levars,",") "at" "*" "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 levars newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] PAll (Some levars) (AsAuto newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 levars ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "until" ne_integer_list_sep(li,",") :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 li |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] (PUntil li) None AsNone) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 li.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "until" ne_integer_list_sep(li,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 li newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] (PUntil li) None (AsIdent newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 li newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "until" ne_integer_list_sep(li,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 li newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] (PUntil li) None (AsAuto newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 li ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "until" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 li levars |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] (PUntil li) (Some levars) AsNone) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 li levars.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "with" ne_ident_list_sep(levars,",") "until" ne_integer_list_sep(li,",") :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 levars li |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] (PUntil li) (Some levars) AsNone) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 levars li.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "until" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 li levars newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] (PUntil li) (Some levars) (AsIdent newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 li levars newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "with" ne_ident_list_sep(levars,",") "until" ne_integer_list_sep(li,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 levars li newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] (PUntil li) (Some levars) (AsIdent newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 levars li newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "until" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 li levars newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] (PUntil li) (Some levars) (AsAuto newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 li levars ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "with" ne_ident_list_sep(levars,",") "until" ne_integer_list_sep(li,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 levars li newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4)] (PUntil li) (Some levars) (AsAuto newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 levars li ident:(newH).

(* especialize, 5 instantiation(s) *)

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] PNone None AsNone) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] PNone None (AsIdent newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] PNone None (AsAuto newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "with" ne_ident_list_sep(levars,",") :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] PNone (Some levars) AsNone) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "with" ne_ident_list_sep(levars,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] PNone (Some levars) (AsIdent newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "with" ne_ident_list_sep(levars,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] PNone (Some levars) (AsAuto newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "at" ne_integer_list_sep(li,",") :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 li |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] (PAt li) None AsNone) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 li.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "at" ne_integer_list_sep(li,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 li newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] (PAt li) None (AsIdent newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 li newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "at" ne_integer_list_sep(li,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 li newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] (PAt li) None (AsAuto newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 li ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "at" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 li levars |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] (PAt li) (Some levars) AsNone) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 li levars.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "with" ne_ident_list_sep(levars,",") "at" ne_integer_list_sep(li,",") :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars li |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] (PAt li) (Some levars) AsNone) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars li.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "at" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 li levars newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] (PAt li) (Some levars) (AsIdent newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 li levars newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "with" ne_ident_list_sep(levars,",") "at" ne_integer_list_sep(li,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars li newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] (PAt li) (Some levars) (AsIdent newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars li newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "at" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 li levars newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] (PAt li) (Some levars) (AsAuto newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 li levars ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "with" ne_ident_list_sep(levars,",") "at" ne_integer_list_sep(li,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars li newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] (PAt li) (Some levars) (AsAuto newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars li ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "at" "*" :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] PAll None AsNone) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "at" "*" "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] PAll None (AsIdent newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "at" "*" "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] PAll None (AsAuto newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "at" "*" "with" ne_ident_list_sep(levars,",") :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] PAll (Some levars) AsNone) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "with" ne_ident_list_sep(levars,",") "at" "*" :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] PAll (Some levars) AsNone) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "at" "*" "with" ne_ident_list_sep(levars,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] PAll (Some levars) (AsIdent newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "with" ne_ident_list_sep(levars,",") "at" "*" "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] PAll (Some levars) (AsIdent newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "at" "*" "with" ne_ident_list_sep(levars,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] PAll (Some levars) (AsAuto newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "with" ne_ident_list_sep(levars,",") "at" "*" "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] PAll (Some levars) (AsAuto newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "until" ne_integer_list_sep(li,",") :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 li |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] (PUntil li) None AsNone) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 li.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "until" ne_integer_list_sep(li,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 li newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] (PUntil li) None (AsIdent newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 li newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "until" ne_integer_list_sep(li,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 li newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] (PUntil li) None (AsAuto newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 li ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "until" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 li levars |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] (PUntil li) (Some levars) AsNone) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 li levars.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "with" ne_ident_list_sep(levars,",") "until" ne_integer_list_sep(li,",") :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars li |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] (PUntil li) (Some levars) AsNone) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars li.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "until" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 li levars newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] (PUntil li) (Some levars) (AsIdent newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 li levars newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "with" ne_ident_list_sep(levars,",") "until" ne_integer_list_sep(li,",") "as" ident(newH) :=
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars li newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] (PUntil li) (Some levars) (AsIdent newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars li newH.

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "until" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 li levars newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] (PUntil li) (Some levars) (AsAuto newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 li levars ident:(newH).

Tactic Notation "especialize" constr(h) "(" ident(x1) ":=" lconstr(v1) ")" "(" ident(x2) ":=" lconstr(v2) ")" "(" ident(x3) ":=" lconstr(v3) ")" "(" ident(x4) ":=" lconstr(v4) ")" "(" ident(x5) ":=" lconstr(v5) ")" "with" ne_ident_list_sep(levars,",") "until" ne_integer_list_sep(li,",") "as" "?" :=
  let newH := gen_hyp_name h in
  let tac := ltac2:(h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars li newH |- espec_ltac1 h [(x1, v1); (x2, v2); (x3, v3); (x4, v4); (x5, v5)] (PUntil li) (Some levars) (AsAuto newH)) in
  tac h x1 v1 x2 v2 x3 v3 x4 v4 x5 v5 levars li ident:(newH).
(* END GENERATED NOTATIONS *)
