# Under NEXP ⊆ TC0, every regular language has polynomial-size constant-depth threshold circuits

- Hypothesis: #84 NEXP is contained in TC0 ([file](../../hypotheses/084-nexp-is-contained-in-tc0.md), [Lean](../../formal/H084.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [084-under-nexp-tc0-every-regular-language-has-polynomial-size-co-try2.lean](084-under-nexp-tc0-every-regular-language-has-polynomial-size-co-try2.lean)

## Result
Take any deterministic finite automaton over the binary alphabet. It has finitely many states `Fin m`, a transition map `δ`, a start state `q0` and an accepting set `F`. The language it accepts (strings `x` with `x.foldl δ q0 ∈ F`) has non-uniform threshold circuits of constant depth and polynomial size.

This is a collapse at the very bottom of the circuit hierarchy. By Barrington's theorem, the word problem for the permutation group S5 is a regular language that is complete for NC1. So "every regular language is in TC0" is the same as NC1 ⊆ TC0 (non-uniform), and that is a well-known open problem. The hypothesis is about exponential-time nondeterministic search, yet it forces the collapse of the small classes NC1 and TC0. The Lean statement is the automaton form, with no reductions needed.

## How it follows from the hypothesis
1. Build a single-tape NTM `dfaNTM` with the automaton's states and no extra work symbols. Its only moves are on an input bit `b`: switch from state `q` to `δ q b`, write the same bit back, and move right. On a blank it has no moves.
2. Tape bookkeeping. `tp L l` is the tape with left part `L` and the unread suffix `l` under and to the right of the head. The initial configuration is `(q0, tp [] x)` by definition (`init_eq`).
3. `step_nil`: a configuration whose unread suffix is empty has no successor.
4. `step_cons`: from `(q, tp L (b :: l))` the unique successor is `(δ q b, tp (L.cons b) l)`. Both directions hold by definitional computation on `Turing.Tape`.
5. `reach_le`, by induction on the unread suffix: every computation path from `(q, tp L l)` has length at most `|l|`. So the time bound `t ≤ |x| < 2^|x| ≤ 2^(|x|^1+1)` holds, and the machine runs in NEXP time with `k = 1`.
6. `acc_iff`, by induction on the suffix: some path from `(q, tp L l)` halts in an accepting state exactly when `l.foldl δ q ∈ F`. When the suffix is empty, the configuration has halted and only the zero-length path applies. For `b :: l`, the first step is forced and the induction hypothesis applies.
7. Steps 5 and 6 together show the automaton's language is in `InNEXP`. The hypothesis then puts it in `InTC0`.

## Why the hypothesis is needed
Proving this statement outright would show that every regular language is in non-uniform TC0, including the NC1-complete S5 word problem. That would settle NC1 ⊆ TC0, which is open. Every known way of computing iterated products in a nonsolvable group needs depth that grows with the input length. The hypothesis supplies constant depth because NEXP machines can simulate the automaton and the hypothesis gives TC0 circuits for every NEXP language. The step from "exponential nondeterministic time" down to "finite-state machines" is where the hypothesis is used.

```lean
/-- The language of a deterministic finite automaton over `Bool` with states `Fin m`,
transition function `δ`, start state `q0` and accepting states `F`. -/
def DFALang (m : ℕ) (δ : Fin m → Bool → Fin m) (q0 : Fin m) (F : Set (Fin m)) :
    Set (List Bool) :=
  {x | x.foldl δ q0 ∈ F}

/-- Every regular language has polynomial-size constant-depth threshold circuits. -/
def Result : Prop :=
  ∀ (m : ℕ) (δ : Fin m → Bool → Fin m) (q0 : Fin m) (F : Set (Fin m)),
    InTC0 (DFALang m δ q0 F)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English matches Result: every DFA language over Bool is in non-uniform TC0 with polynomial size. The Barrington remark is commentary, and it's accurate: TC0 is closed under AC0 reductions, so non-uniformly "every regular language is in TC0" is the same as NC1 ⊆ TC0.

FROM_WILD fails because the hypothesis is only instantiated. Regular languages are in linear-time DTIME, so they're trivially in NEXP. The whole derivation (steps 1–7) just checks that a DFA is an NTM running in |x| steps and then applies "∀ L ∈ NEXP, L ∈ TC0" to that one L. That makes Result a special case of the hypothesis. Nothing specific to NEXP is used: the exponential search, the nondeterminism and the time bound all go unused. The same argument works with "DSPACE(O(1)) ⊆ TC0", or with "NC1 ⊆ TC0" itself in place of the hypothesis. The "collapse at the bottom" is a downward restriction (C ⊆ NEXP ⊆ TC0 for any C inside NEXP), not a consequence.

The interesting known consequences of NEXP ⊆ TC0 go the other way. They include NEXP ⊆ P/poly ⇒ NEXP = MA (Impagliazzo–Kabanets–Wigderson), and the hypothesis is close to being refuted by Williams-style lower bounds (NEXP ⊄ ACC0, and the push toward TC0). Those would be the non-trivial things to show. "Regular ⊆ TC0" is just restricting the hypothesis to a subclass, and anyone in complexity theory knows it.

Searches: "NEXP TC0 implies NC1 ⊆ TC0 collapse". No paper states this as a result, because it is the trivial chain NC1 ⊆ P ⊆ NEXP. Related context:
- [Williams, weak uniformity (MIT)](https://people.csail.mit.edu/rrw/WeakUniformity-journal-rev.pdf): non-uniform NC1 ⊆ TC0 and uniformity
- [ECCC 2019/167](https://eccc.weizmann.ac.il/report/2019/167/revision/2/download): TC0 lower bounds and MAEXP
- [Quantified derandomization of LTF circuits (arXiv 1709.07635)](https://arxiv.org/pdf/1709.07635): routes to NEXP ⊄ TC0
- [ECCC 2010/101](https://eccc.weizmann.ac.il/report/2010/101/download)

Verdict: not worth keeping.
