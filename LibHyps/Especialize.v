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

Local Ltac2 plan (s:spec) (tel:binder_info list) : action list :=
  let p := s.(prems) in
  let total :=
    List.length (List.filter (fun b => match b.(num) with Some _ => true | None => false end) tel) in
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
Local Ltac2 espec_gen (h:constr) (s:spec) (tmp:ident) (name:ident) (replaceb:bool) :=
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

Local Ltac2 no_as_error () :=
  Control.zero (Tactic_failure (Some (fprintf "You must provide a name with 'as'."))).

Local Ltac2 espec_at_using_ltac1_gen (h:constr) (li:int list) (occsevar:ident list) (newH: ident) (replaceb:bool):unit :=
  if Bool.and (Bool.neg (is_var h)) replaceb
  then no_as_error ()
  else
    check_premise_numbers li;
    espec_gen h { evars := occsevar; prems := AtNums li } @H newH replaceb.

(* li is empty if atAll, a singleton otherwise. *)
Local Ltac2 espec_until_using_ltac1_gen (h:constr) (li:int list) (occsevar:ident list) (newH: ident) (replaceb:bool) (atAll:bool):unit :=
  (* FIXME: we should also refuse when a section variables is given. *)
  if Bool.and (Bool.neg (is_var h)) replaceb
  then no_as_error ()
  else
    check_premise_numbers li;
    let p := match atAll, li with
             | true, _ => All
             | false, [i] => Until i
             | _, _ => invalid_arg "espec_until_using_ltac1_gen"
             end in
    espec_gen h { evars := occsevar; prems := p } @H newH replaceb.

(* Create a new subgoal, based on the ith premise of h, named newH.
   Creating occsevar on the fly. h is not modified. *)
Local Ltac2 eprem_at_using_ltac1_gen (h:constr) (i:int) (occsevar:ident list) (newH: ident):unit :=
  check_premise_numbers [i];
  espec_gen h { evars := occsevar; prems := Target i } @H_temp newH false.

(* * Interface with Ltac1 notations *)

Local Ltac2 interp_ltac1_id_list (lid:Ltac1.t list) : ident list :=
  List.map (fun x => Option.get (Ltac1.to_ident x)) lid.

Local Ltac2 interp_ltac1_int_list (li:Ltac1.t list) : int list :=
  List.map (fun x => Option.get (Ltac1.to_int x)) li.

Local Ltac2 interp_ltac1_hyp (h:Ltac1.t) : constr := Option.get (Ltac1.to_constr h).

Local Ltac2 default := Option.default.

(* Arguments that are not given are passed as dummy_term (not a list,
   not an ident), see the notations below. *)
Local Ltac2 call_specialize_ltac2_gen (h:Ltac1.t) (li:Ltac1.t) levars newh (replaceb:bool) :=
  let li2 := interp_ltac1_int_list (default [] (Ltac1.to_list li)) in
  let levar2 := interp_ltac1_id_list (default [] (Ltac1.to_list levars)) in
  let nme := Option.get (Ltac1.to_ident newh) in
  espec_at_using_ltac1_gen (interp_ltac1_hyp h) li2 levar2 nme replaceb.

Local Ltac2 call_specialize_until_ltac2_gen (h:Ltac1.t) li levars newh replaceb (atAll:bool) :=
  let li2 := interp_ltac1_int_list (default [] (Ltac1.to_list li)) in
  let levar2 := interp_ltac1_id_list (default [] (Ltac1.to_list levars)) in
  if Int.gt (List.length li2) 1
  then
    Control.zero (Tactic_failure
                    (Some (fprintf "In 'specialize X until I', I must be a singleton.")))
  else
    let nme := Option.get (Ltac1.to_ident newh) in
    espec_until_using_ltac1_gen (interp_ltac1_hyp h) li2 levar2 nme replaceb atAll.

Local Ltac2 call_premise_ltac2_gen (h:Ltac1.t) (i:Ltac1.t) levars (newh:Ltac1.t) :=
  let i2 := Option.get (Ltac1.to_int i) in
  let levar2 := interp_ltac1_id_list (default [] (Ltac1.to_list levars))  in
  let newh2 := Option.default (Fresh.in_goal @H) (Ltac1.to_ident newh) in
  eprem_at_using_ltac1_gen (interp_ltac1_hyp h) i2 levar2 newh2.

(* * Notations *)

Ltac gen_hyp_name h := match goal with
                       | |- _ => let _ := is_var h in fresh h "_spec_"
                       | |- _ => fresh "H_spec_"
                       end.
Ltac dummy_term := constr:(Prop).

(* TODO only one integer, + evars + as => create a subgoal that wioll
   be added as hyp, h is not specialized. Since a new hyp is created,
   the "as" field is mandatory. *)

Tactic Notation "assert" "premise" int(n) "of" constr(h) "with" ne_ident_list_sep(levars,",") "as" ident(newH) :=
  let tac := ltac2:(h n levars newH |- call_premise_ltac2_gen h n levars newH) in
  tac h n levars newH.

Tactic Notation "assert" "premise" int(n) "of" constr(h) "as" ident(newH) :=
  let tac := ltac2:(h n levars newH |- call_premise_ltac2_gen h n levars newH) in
  let levars := dummy_term in       (* something that is not a list. *)
  tac h n levars newH.

(* Explicitely asking for a autogen name, this is discouraged unless
   you use another naming mechanism e.g. LibHyps's "/n" tactical. *)
Tactic Notation "assert" "premise" int(n) "of" constr(h) "with" ne_ident_list_sep(levars,",") "as" "?" :=
  let tac := ltac2:(h n levars newH |- call_premise_ltac2_gen h n levars newH) in
  let newH := fresh "HHH" in
  tac h n levars newH.

Tactic Notation "assert" "premise" int(n) "of" constr(h) "as" "?" :=
  let tac := ltac2:(h n levars newH |- call_premise_ltac2_gen h n levars newH) in
  let levars := dummy_term in       (* something that is not a list. *)
  let newH := fresh "HHH" in
  tac h n levars newH.

(* VERSION WITHOUT "AS". Should it be forbidden? *)
(* TODO only one integer, + evars + as => create a subgoal that wioll be added as hyp, h is not specialized *)
Tactic Notation "assert" "premise" int(n) "of" constr(h) "with" ne_ident_list_sep(levars,",") :=
  let tac := ltac2:(h n levars newH |- call_premise_ltac2_gen h n levars newH) in
  let newH := dummy_term in
  tac h n levars newH.

Tactic Notation "assert" "premise" int(n) "of" constr(h) :=
  let tac := ltac2:(h n levars newH |- call_premise_ltac2_gen h n levars newH) in
  let levars := dummy_term in       (* something that is not a list. *)
  let newH := dummy_term in
  tac h n levars newH.




(* ESPECIALIZE AT *)
(* ********************* *)

Tactic Notation "especialize" constr(h) "with" ne_ident_list_sep(levars,",") "at" ne_integer_list_sep(li,",") "as" ident(newH) :=
  let tac := ltac2:(h li levars newH |- call_specialize_ltac2_gen h li levars newH false) in
  tac h li levars newH.

Tactic Notation "especialize" constr(h) "at" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") "as" ident(newH) :=
  let tac := ltac2:(h li levars newH |- call_specialize_ltac2_gen h li levars newH false) in
  tac h li levars newH.


Tactic Notation "especialize" constr(h) "with" ne_ident_list_sep(levars,",") "at" ne_integer_list_sep(li,",") "as" "?" :=
  let tac := ltac2:(h li levars newH |- call_specialize_ltac2_gen h li levars newH false) in
  let newH := gen_hyp_name h in
  tac h li levars ident:(newH).

Tactic Notation "especialize" constr(h) "at" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") "as" "?" :=
  let tac := ltac2:(h li levars newH |- call_specialize_ltac2_gen h li levars newH false) in
  let newH := gen_hyp_name h in
  tac h li levars ident:(newH).

(* ********************* *)
Tactic Notation "especialize" constr(h) "at" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") :=
  let tac := ltac2:(h li levars newH |- call_specialize_ltac2_gen h li levars newH true) in
  let dummy_id := gen_hyp_name h in
  tac h li levars ident:(dummy_id).

Tactic Notation "especialize" constr(h) "with" ne_ident_list_sep(levars,",") "at" ne_integer_list_sep(li,",") :=
  let tac := ltac2:(h li levars newH |- call_specialize_ltac2_gen h li levars newH true) in
  let dummy_id := gen_hyp_name h in
  tac h li levars ident:(dummy_id).

(* ********************* *)
Tactic Notation "especialize" constr(h) "with" ne_ident_list_sep(levars,",") "as" ident(newH) :=
  let tac := ltac2:(h li levars newH |- call_specialize_ltac2_gen h li levars newH false) in
  let li := dummy_term in       (* something that is not a list. *)
  tac h li levars newH.

Tactic Notation "especialize" constr(h) "with" ne_ident_list_sep(levars,",") "as" "?" :=
  let tac := ltac2:(h li levars newH |- call_specialize_ltac2_gen h li levars newH false) in
  let li := dummy_term in       (* something that is not a list. *)
  let newH := gen_hyp_name h in
  tac h li levars ident:(newH).

(* ********************* *)
Tactic Notation "especialize" constr(h) "at" ne_integer_list_sep(li,",") "as" ident(newH) :=
    let tac := ltac2:(h li levars newH |- call_specialize_ltac2_gen h li levars newH false) in
    let levars := dummy_term in       (* something that is not a list. *)
    tac h li levars newH.

(* ********************* *)
Tactic Notation "especialize" constr(h) "at" ne_integer_list_sep(li,",") "as" "?" :=
    let tac := ltac2:(h li levars newH |- call_specialize_ltac2_gen h li levars newH false) in
    let levars := dummy_term in       (* something that is not a list. *)
    let newH := gen_hyp_name h in
    tac h li levars ident:(newH).

(* ********************* *)
Tactic Notation "especialize" constr(h) "with" ne_ident_list_sep(levars,",") :=
  let tac := ltac2:(h li levars newH |- call_specialize_ltac2_gen h li levars newH true) in
  let li := dummy_term  in       (* something that is not a list. *)
  let dummy_id := gen_hyp_name h in
  tac h li levars ident:(dummy_id).

(* ********************* *)
Tactic Notation "especialize" constr(h) "at" ne_integer_list_sep(li,",") :=
    let tac := ltac2:(h li levars newH |- call_specialize_ltac2_gen h li levars newH true) in
    let levars := dummy_term in       (* something that is not a list. *)
    let dummy_id := gen_hyp_name h in
    tac h li levars ident:(dummy_id).




(* ESPECIALIZE UNTIL *)
(* ********************* *)
(* at * is actually a special case of until *)
Tactic Notation "especialize" constr(h) "at" "*" "with"  ne_ident_list_sep(levars,",") :=
    let tac := ltac2:(h li levars newH |- call_specialize_until_ltac2_gen h li levars newH true true) in
    let dummy_id := gen_hyp_name h in
    let li := dummy_term in
    tac h li levars ident:(dummy_id).

Tactic Notation "especialize" constr(h) "with"  ne_ident_list_sep(levars,",") "at" "*" :=
    let tac := ltac2:(h li levars newH |- call_specialize_until_ltac2_gen h li levars newH true true) in
    let dummy_id := gen_hyp_name h in
    let li := dummy_term in
    tac h li levars ident:(dummy_id).

Tactic Notation "especialize" constr(h) "at" "*" "with"  ne_ident_list_sep(levars,",") "as" ident(newH)
  :=
    let tac := ltac2:(h li levars newH |- call_specialize_until_ltac2_gen h li levars newH false true) in
    let li := dummy_term in
    tac h li levars newH.

Tactic Notation "especialize" constr(h) "with"  ne_ident_list_sep(levars,",") "at" "*" "as" ident(newH) :=
    let tac := ltac2:(h li levars newH |- call_specialize_until_ltac2_gen h li levars newH false true) in
    let li := dummy_term in
    tac h li levars newH.


Tactic Notation "especialize" constr(h) "with"  ne_ident_list_sep(levars,",") "at" "*" "as" "?" :=
    let tac := ltac2:(h li levars newH |- call_specialize_until_ltac2_gen h li levars newH false true) in
    let dummy_id := gen_hyp_name h in
    let li := dummy_term in
    tac h li levars ident:(dummy_id).

Tactic Notation "especialize" constr(h) "at" "*" "with"  ne_ident_list_sep(levars,",") "as" "?" :=
    let tac := ltac2:(h li levars newH |- call_specialize_until_ltac2_gen h li levars newH false true) in
    let dummy_id := gen_hyp_name h in
    let li := dummy_term in
    tac h li levars ident:(dummy_id).

Tactic Notation "especialize" constr(h) "at" "*" "as" ident(newH) :=
    let tac := ltac2:(h li levars newH |- call_specialize_until_ltac2_gen h li levars newH false true) in
    let levars := dummy_term in       (* something that is not a list. *)
    let li := dummy_term in
    tac h li levars newH.

Tactic Notation "especialize" constr(h) "at" "*" "as" "?" :=
    let tac := ltac2:(h li levars newH |- call_specialize_until_ltac2_gen h li levars newH false true) in
    let levars := dummy_term in       (* something that is not a list. *)
    let dummy_id := gen_hyp_name h in
    let li := dummy_term in
    tac h li levars ident:(dummy_id).

Tactic Notation "especialize" constr(h) "at" "*" :=
    let tac := ltac2:(h li levars newH |- call_specialize_until_ltac2_gen h li levars newH true true) in
    let levars := dummy_term in       (* something that is not a list. *)
    let dummy_id := gen_hyp_name h in
    let li := dummy_term in
    tac h li levars ident:(dummy_id).


Tactic Notation "especialize" constr(h) "until" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") "as" ident(newH) :=
  let tac := ltac2:(h li levars newH |- call_specialize_until_ltac2_gen h li levars newH false false) in
  tac h li levars newH.

Tactic Notation "especialize" constr(h) "with" ne_ident_list_sep(levars,",") "until" ne_integer_list_sep(li,",") "as" ident(newH) :=
  let tac := ltac2:(h li levars newH |- call_specialize_until_ltac2_gen h li levars newH false false) in
  tac h li levars newH.

Tactic Notation "especialize" constr(h) "until" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") "as" "?" :=
  let tac := ltac2:(h li levars newH |- call_specialize_until_ltac2_gen h li levars newH false false) in
  let nme := gen_hyp_name h in
  tac h li levars ident:(nme).

Tactic Notation "especialize" constr(h) "with" ne_ident_list_sep(levars,",") "until" ne_integer_list_sep(li,",") "as" "?" :=
  let tac := ltac2:(h li levars newH |- call_specialize_until_ltac2_gen h li levars newH false false) in
  let nme := gen_hyp_name h in
  tac h li levars ident:(nme).


Tactic Notation "especialize" constr(h) "until" ne_integer_list_sep(li,",") "with" ne_ident_list_sep(levars,",") :=
  let tac := ltac2:(h li levars newH |- call_specialize_until_ltac2_gen h li levars newH true false) in
  let nme := gen_hyp_name h in
  tac h li levars ident:(nme).

Tactic Notation "especialize" constr(h) "with" ne_ident_list_sep(levars,",") "until" ne_integer_list_sep(li,",") :=
  let tac := ltac2:(h li levars newH |- call_specialize_until_ltac2_gen h li levars newH true false) in
  let nme := gen_hyp_name h in
  tac h li levars ident:(nme).

Tactic Notation "especialize" constr(h) "until" ne_integer_list_sep(li,",") "as"  ident(newH) :=
  let tac := ltac2:(h li levars newH |- call_specialize_until_ltac2_gen h li levars newH false false) in
  let levars := dummy_term in
  tac h li levars ident:(newH).

Tactic Notation "especialize" constr(h) "until" ne_integer_list_sep(li,",") "as"  "?" :=
  let tac := ltac2:(h li levars newH |- call_specialize_until_ltac2_gen h li levars newH false false) in
  let nme := gen_hyp_name h in
  let levars := dummy_term in
  tac h li levars ident:(nme).

Tactic Notation "especialize" constr(h) "until" ne_integer_list_sep(li,",") :=
  let tac := ltac2:(h li levars newH |- call_specialize_until_ltac2_gen h li levars newH true false) in
  let nme := gen_hyp_name h in
  let levars := dummy_term in
  tac h li levars ident:(nme).
