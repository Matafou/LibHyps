#!/usr/bin/env python3
"""Generate the Ltac1 notations of especialize and assert premise.

Usage: resources/gen_especialize_notations.py [--check] [FILE]

Rewrites, in FILE (default: LibHyps/Especialize.v), the region between
the lines "(* BEGIN GENERATED NOTATIONS *)" and
"(* END GENERATED NOTATIONS *)". With --check, FILE is not modified:
the script fails if this region is not up to date.

Tactic Notation cannot express optional or repeated groups, so we
generate one notation per combination of:

- k direct instantiations "(x:=v)" right after the hypothesis,
  0 <= k <= MAX_INST;
- the clause about premises: none, "at i,j", "at *", "until i";
- the "with x,y" clause (and its position w.r.t. the premise clause);
- the "as" clause: none, "as name", "as ?".

Every notation calls espec_ltac1 (or prem_ltac1 for assert premise)
with the Ltac1 values of its arguments; the static information (which
clauses are present) is passed as Ltac2 constructors.
"""

import sys

MAX_INST = 5

# Clauses about premises: (grammar tokens, Ltac1 variables, Ltac2 prem_arg).
PREM_CLAUSES = [
    None,
    ('"at" ne_integer_list_sep(li,",")', ["li"], "(PAt li)"),
    ('"at" "*"', [], "PAll"),
    ('"until" ne_integer_list_sep(li,",")', ["li"], "(PUntil li)"),
]

WITH_CLAUSE = ('"with" ne_ident_list_sep(levars,",")', ["levars"], "(Some levars)")

# The last component tells whether the name must be computed (as ?) by
# the Ltac1 expression given to notation() (auto_name).
AS_CLAUSES = [
    None,
    ('"as" ident(newH)', ["newH"], "(AsIdent newH)", False),
    ('"as" "?"', [], "(AsAuto newH)", True),
]


def inst_clause(k):
    """Grammar tokens, Ltac1 variables and Ltac2 list for k instantiations."""
    toks, vars_, pairs = [], [], []
    for i in range(1, k + 1):
        # lconstr: "(x:=f a)" needs no parentheses around "f a".
        toks.append(f'"(" ident(x{i}) ":=" lconstr(v{i}) ")"')
        vars_ += [f"x{i}", f"v{i}"]
        pairs.append(f"(x{i}, v{i})")
    return toks, vars_, "[" + "; ".join(pairs) + "]"


def notation(head, head_vars, k, clauses, call, auto_name=None):
    """One Tactic Notation. clauses: list of (tokens, vars) in grammar order.
    call: function from the Ltac2 list of instantiations to the Ltac2 call.
    auto_name: if not None, Ltac1 expression computing the name newH (as ?);
    it is passed to Ltac2 as ident:(newH), which Ltac1.to_ident accepts."""
    itoks, ivars, ilist = inst_clause(k)
    toks = [head] + itoks + [c[0] for c in clauses]
    vars_ = head_vars + ivars + [v for c in clauses for v in c[1]]
    l2args, l1args = list(vars_), list(vars_)
    prelude = ""
    if auto_name:
        prelude = f"  let newH := {auto_name} in\n"
        l2args.append("newH")
        l1args.append("ident:(newH)")
    return (
        f"Tactic Notation {' '.join(toks)} :=\n"
        f"{prelude}"
        f"  let tac := ltac2:({' '.join(l2args)} |- {call(ilist)}) in\n"
        f"  tac {' '.join(l1args)}.\n"
    )


def especialize_notations():
    out = []
    head = '"especialize" constr(h)'
    for k in range(MAX_INST + 1):
        out.append(f"(* especialize, {k} instantiation(s) *)\n")
        for prem in PREM_CLAUSES:
            for withc in (None, WITH_CLAUSE):
                for asc in AS_CLAUSES:
                    # Without instantiation, there must be a premise or a with clause.
                    if k == 0 and prem is None and withc is None:
                        continue
                    p = prem[2] if prem else "PNone"
                    w = withc[2] if withc else "None"
                    a = asc[2] if asc else "AsNone"
                    tail = [asc[:2]] if asc else []

                    def call(ilist, p=p, w=w, a=a):
                        return f"espec_ltac1 h {ilist} {p} {w} {a}"

                    # Both orders when both a premise clause and a with clause are present.
                    orders = [[prem[:2], withc[:2]], [withc[:2], prem[:2]]] if prem and withc \
                        else [[c[:2] for c in (prem, withc) if c]]
                    auto = "gen_hyp_name h" if asc and asc[3] else None
                    for order in orders:
                        out.append(notation(head, ["h"], k, order + tail, call, auto))
    return out


def premise_notations():
    out = []
    head = '"assert" "premise" ne_integer_list_sep(li,"->") "of" constr(h)'
    for k in range(MAX_INST + 1):
        out.append(f"(* assert premise, {k} instantiation(s) *)\n")
        for withc in (None, WITH_CLAUSE):
            for asc in AS_CLAUSES:
                w = withc[2] if withc else "None"
                a = asc[2] if asc else "AsNone"
                clauses = [c[:2] for c in (withc, asc) if c]

                def call(ilist, w=w, a=a):
                    return f"prem_ltac1 h {ilist} li {w} {a}"

                auto = "gen_prem_name h" if asc and asc[3] else None
                out.append(notation(head, ["li", "h"], k, clauses, call, auto))
    return out


BEGIN = "(* BEGIN GENERATED NOTATIONS *)\n"
END = "(* END GENERATED NOTATIONS *)\n"


def main():
    args = sys.argv[1:]
    check = "--check" in args
    args = [a for a in args if a != "--check"]
    path = args[0] if args else "LibHyps/Especialize.v"
    with open(path) as f:
        text = f.read()
    if text.count(BEGIN) != 1 or text.count(END) != 1:
        sys.exit(f"{path}: expected exactly one BEGIN and one END marker.")
    before, rest = text.split(BEGIN)
    _, after = rest.split(END)
    body = "\n".join(premise_notations() + especialize_notations())
    new = before + BEGIN + body + END + after
    if check:
        if new != text:
            sys.exit(f"{path}: the generated notations are not up to date, run 'make notations'.")
        return
    with open(path, "w") as f:
        f.write(new)


if __name__ == "__main__":
    main()
