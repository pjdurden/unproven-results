# If NEXP is in TC0, then every regular language has polynomial-size constant-depth threshold circuits

- Hypothesis: #84 NEXP is contained in TC0 ([file](../../hypotheses/084-nexp-is-contained-in-tc0.md), [Lean](../../formal/H084.lean))
- Date: 2026-12-04
- Status: REJECTED
- Lean: [084-if-nexp-is-in-tc0-then-every-regular-language-has-polynomial-try2.lean](084-if-nexp-is-in-tc0-then-every-regular-language-has-polynomial-try2.lean)

## Result
Assume NEXP is contained in non-uniform TC0. Let M be any deterministic finite automaton over the alphabet {0,1}, with any finite set of states. Then the language M recognizes has polynomial-size, constant-depth threshold circuits. So every regular language is in non-uniform TC0.

Whether every regular language is in TC0 is an open question. Barrington (1989) showed that the word problem of the group S5 is a regular language and is complete for NC1. The Result is therefore the open statement NC1 ⊆ TC0/poly in its automata form. The proof does not use Barrington's theorem; that theorem only explains why the Result matters.

## How it follows from the hypothesis
1. **The simulating machine.** For a DFA M with state set σ, build an NTM `dfaNTM M`. Its states are `Fin (card σ)`, through `Fintype.equivFin`, and it has no extra work symbols. Its transition relation `dfaTrans` works as follows. On an input bit b in state q, it rewrites b, moves right and goes to `M.step q b`. On a blank it has no moves.
2. **Configuration invariant.** `cfgOf M q L l` is the configuration in state q with the unread suffix l starting at the head. By definition, the initial configuration is `cfgOf M M.start [] x`.
3. **One step.** `step_cons`: the only successor of `cfgOf M q L (b :: l)` is `cfgOf M (M.step q b) (L.cons b) l`. `step_nil`: `cfgOf M q L []` has no successor.
4. **Every path stays on the run.** `reach_cfg` is proved by induction on the suffix. Every path of length t satisfies t ≤ |l| and ends at `cfgOf M (evalFrom q (take t l)) L' (drop t l)`.
5. **The run exists.** `run`: some path of length |l| ends at `cfgOf M (evalFrom q l) L' []`.
6. **Time bound.** Every path on input x has length at most |x| ≤ 2^(|x|^1+1) (`le_two_pow`), so k = 1 works.
7. **Correctness.** `accepts_iff`: suppose a halting configuration were reached at some t < |x|. Step 3 would give it a successor, which is a contradiction. So the machine halts exactly at t = |x|, in state `M.eval x`. For the converse, step 5 supplies the accepting path.
8. **Applying the hypothesis.** By steps 6 and 7, the language of M is in NEXP. The hypothesis then places it in non-uniform TC0.

## Why the hypothesis is needed
Nobody knows how to prove outright that every regular language has polynomial-size, constant-depth threshold circuits. By Barrington's theorem, that statement is equivalent to NC1 ⊆ TC0/poly. The best known lower bounds against TC0 are only slightly superlinear wire bounds for fixed depth, which are far from separating TC0 from NC1. The hypothesis supplies what is missing: steps 1 to 7 place regular languages in NEXP, and the hypothesis maps NEXP into TC0.

```lean
/-- Every language recognized by a deterministic finite automaton over `Bool`
(every regular language) has polynomial-size constant-depth threshold circuits. -/
def Result : Prop :=
  ∀ (σ : Type) [Fintype σ] (M : DFA Bool σ),
    InTC0 {x : List Bool | M.eval x ∈ M.accept}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim and the Lean `Result` say the same thing: every language a DFA over Bool accepts is in non-uniform TC0, with polynomial size and constant depth. The Lean code wraps it in the hypothesis as Hypothesis → Result, and the English adds nothing beyond that.
- **FROM_WILD is NO because this is a trivial special case.** Steps 1–7 only show that regular languages are in NEXP, and that is obvious: DFA languages are in linear deterministic time, so REG ⊆ DLIN ⊆ NEXP. The proof then applies the hypothesis once to that one language, which just restricts the hypothesis to a tiny subclass. Nothing in it uses exponential time or nondeterminism, so the hard part of the hypothesis is never touched. The Result is a much weaker statement: NC1 ⊆ TC0/poly, by Barrington. NEXP ⊆ TC0/poly gives it immediately, since NC1 ⊆ P/poly sits trivially inside anything that contains NEXP. Anyone in the field would call this a one-line corollary. The Lean work is mostly bookkeeping to show that a DFA can be run on an NTM.
- **Was the Result already known to follow? Yes.** NEXP ⊆ TC0 ⇒ NC1 ⊆ TC0 holds simply because the classes are nested (NC1 ⊆ L ⊆ P ⊆ NEXP), and treating NEXP ⊄ TC0 as a "weaker" target than NC1 ≠ TC0 is standard in the circuit-lower-bound literature (Williams and others). By Barrington, the Result is the known open problem NC1 ⊆ TC0/poly, so the implication adds nothing new.
- **The search summary made an error.** It said "NC1 ⊆ TC0 is known." That is backwards: TC0 ⊆ NC1 is the known direction, and NC1 ⊆ TC0 is open. The summary also found no source about the Barrington/regular-language angle, which doesn't matter here because the implication follows from the class nesting.
- **Verdict: not worth keeping.** It is a correct but trivial corollary of the hypothesis.

Search: "NEXP contained in TC0 open problem NC1 subset TC0 Barrington regular languages" (standard).

Sources:
- [Williams, weak uniformity (journal rev.)](https://people.csail.mit.edu/rrw/WeakUniformity-journal-rev.pdf)
- [Williams, natural proofs (journal)](https://people.csail.mit.edu/rrw/natural-journal.pdf)
- [Quantified Derandomization of Linear Threshold Circuits](https://arxiv.org/pdf/1709.07635)
- [ECCC TR19-167](https://eccc.weizmann.ac.il/report/2019/167/revision/2/download)
- [arXiv 1805.10698](https://arxiv.org/abs/1805.10698v1)
- [ECCC TR20-010](https://eccc.weizmann.ac.il/report/2020/010/download)
- [ECCC TR12-059](https://eccc.weizmann.ac.il/report/2012/059/download)
- [ECCC TR22-183](https://eccc.weizmann.ac.il/report/2022/183/download)
- [ECCC TR18-199](https://eccc.weizmann.ac.il/report/2018/199/download)
