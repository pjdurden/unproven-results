# If NEXP is in TC0, every finite-automaton language has polynomial-size constant-depth threshold circuits

- Hypothesis: #84 NEXP is contained in TC0 ([file](../../hypotheses/084-nexp-is-contained-in-tc0.md), [Lean](../../formal/H084.lean))
- Date: 2026-11-30
- Status: REJECTED
- Lean: [084-if-nexp-is-in-tc0-every-finite-automaton-language-has-polyno-try1.lean](084-if-nexp-is-in-tc0-every-finite-automaton-language-has-polyno-try1.lean)

## Result

Take any deterministic finite automaton over the binary alphabet. It has `m` states, a transition function `δ`, a start state `s` and a set `F` of accepting states. Its language is the set of words `x` with `foldl δ s x ∈ F`. The Result says that every such language is in non-uniform TC0: at every input length there are constant-depth threshold circuits of polynomial size that decide it.

This covers every regular language. One example is the word problem of the symmetric group S5: given a word coding a product of permutations, decide whether the product is the identity. By Barrington's theorem this problem is complete for NC1. So the Result implies that non-uniform NC1 collapses into non-uniform TC0. Lean does not prove that collapse here; it only explains why the Result matters.

## How it follows from the hypothesis

1. **Build the machine.** From the automaton, build a single-tape NTM `dfaNTM`. Its states are the automaton's states, and it has no extra work symbols. On a square holding input bit `b` in state `q`, it has exactly one move: write a blank, go to state `δ q b`, and step right. On a blank square it has no moves, so it halts. Its accepting states are `F`.
2. **Describe the tape.** Let `dfaTape L l` be the tape whose head and right side hold the encoded remaining input `l`, with any left part `L`. The initial configuration on `x` is literally `(s, dfaTape [] x)` (`init_eq`).
3. **One step.** From `(q, dfaTape L (b :: l))` the only successor is `(δ q b, dfaTape (L.cons blank) l)` (`step_cons`). From `(q, dfaTape L [])` there is no successor (`step_nil`).
4. **Time bound.** By induction on the remaining input, any path from `(q, dfaTape L l)` has at most `|l|` steps (`reach_le`). Since `n < 2^n` (`wild_lt_two_pow`), every path from the start has length at most `2^(n^1 + 1)`.
5. **Halting states.** By induction, any halting configuration reachable from `(q, dfaTape L l)` has state `foldl δ q l` (`reach_halt`). Such a halting configuration is in fact reached after `|l|` steps (`reach_exists`).
6. **The language is in NEXP.** Steps 4 and 5 give `x ∈ dfaLang ↔ dfaNTM accepts x`, with exponent `k = 1` (`dfa_inNEXP`).
7. **Apply the hypothesis.** Since the language is in NEXP, the hypothesis puts it in non-uniform TC0 (`main`).

## Why the hypothesis is needed

Without the hypothesis, the Result says that every regular language is in non-uniform TC0. Some regular languages, such as the S5 word problem, are complete for NC1. So proving the Result outright is equivalent to proving non-uniform NC1 ⊆ TC0, which is a well-known open problem. Placing regular languages in NEXP is easy, so the circuits can only come from the wild containment.

```lean
/-- The language of a deterministic finite automaton with `m` states over `Bool`. -/
def dfaLang (m : ℕ) (δ : Fin m → Bool → Fin m) (s : Fin m) (F : Set (Fin m)) :
    Set (List Bool) :=
  {x | x.foldl δ s ∈ F}

/-- Every regular language has polynomial-size constant-depth threshold circuits. -/
def Result : Prop :=
  ∀ (m : ℕ) (δ : Fin m → Bool → Fin m) (s : Fin m) (F : Set (Fin m)),
    InTC0 (dfaLang m δ s F)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim says every DFA language over {0,1} is in non-uniform TC0, with polynomial size and constant depth. That is exactly what `Result` states with the `InTC0` definition given. I found no modelling quirk that makes `Result` vacuous or trivially true. The `level` field forces the circuits to be acyclic, so the valuation in `Accepts` is unique. Depth `d` and exponent `c` are chosen once for all input lengths. The m = 0 case cannot arise, because the start state `s : Fin 0` cannot exist. The remark about NC1 collapsing into TC0 is clearly labelled as motivation that Lean does not prove, so the claim does not say more than `Result`.
- **From the wild part: no, it is just a special case.** `Result` is the hypothesis applied to a small, easy subclass. The proof's only real step is "regular ⊆ NEXP", and the DFA-as-NTM simulation does that in linear time. Everything else just passes through `Hypothesis`. Any language in NC1, P, PSPACE and so on would work the same way. `Result` is open without the hypothesis, but only because the hypothesis implies a much weaker open statement, NC1 ⊆ TC0, through a trivial inclusion. None of the "exponential search" power that makes NEXP ⊆ TC0 wild is used. This falls under "special case / instantiated use", so the answer is NO.
- **Novelty: known.** Every regular language is in NC1, and Barrington showed the S5 word problem is NC1-complete. So "regular languages ⊆ TC0" is equivalent to NC1 ⊆ TC0, a standard open problem. That NEXP ⊆ TC0 implies NC1 ⊆ TC0 is folklore, since NC1 ⊆ NEXP. The derivation adds nothing new.
- **Search:** I ran one query on regular languages, TC0, NC1, Barrington and S5. The sources confirm that the S5 word problem is NC1-complete, that regular languages are in NC1, and that NC1 ⊆ TC0 is open.

Sources:
- [What Formal Languages Can Transformers Express? A Survey](https://arxiv.org/pdf/2311.00208)
- [Barrington guest lecture (UMass)](https://people.cs.umass.edu/~immerman/cs601/BarringtonGuestLecture.pdf)
- [Regular languages in NC1 (Barrington–Compton–Straubing–Thérien)](https://deepblue.lib.umich.edu/handle/2027.42/30017?show=full)
- [Rethinking Transformers in Solving POMDPs](https://arxiv.org/pdf/2405.17358)
- [ECCC 2011/095](https://eccc.weizmann.ac.il/report/2011/095/download)
