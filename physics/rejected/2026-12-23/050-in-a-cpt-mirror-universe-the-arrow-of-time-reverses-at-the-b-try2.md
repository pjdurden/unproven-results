# In a CPT-mirror universe the arrow of time reverses at the Bang, so a second law holding for all time would forbid any entropy production

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [050-in-a-cpt-mirror-universe-the-arrow-of-time-reverses-at-the-b-try2.lean](050-in-a-cpt-mirror-universe-the-arrow-of-time-reverses-at-the-b-try2.lean)

## Result
Take any world that satisfies the CPT-mirror hypothesis. Measure time by the single conformal time τ that runs across the Bang. Then:
1. Before the Bang (τ ≤ 0), total entropy never increases as τ increases. On the other branch, the thermodynamic arrow of time points the opposite way to τ.
2. The Bang (τ = 0) is the lowest-entropy moment in the whole history, on both branches.
3. No global second law is possible. Suppose entropy were nondecreasing in τ over the whole real line, with the same time direction on both sides of the Bang. Then entropy would be constant forever, so no entropy would ever be produced anywhere. Any world with a real arrow of time therefore has opposite arrows on its two branches.

## How it follows from the hypothesis
1. The third clause of the hypothesis, used at -τ, gives S(τ) = S(-τ) for every τ. This is lemma `hS`.
2. Global minimum. For τ ≥ 0, the second law on our side gives S(0) ≤ S(τ). For τ ≤ 0 we have -τ ≥ 0, so S(τ) = S(-τ) ≥ S(0).
3. Reversed arrow. Take x ≤ y ≤ 0. Then 0 ≤ -y ≤ -x. The second law gives S(-y) ≤ S(-x), and step 1 turns this into S(y) ≤ S(x). So S is antitone on (-∞, 0].
4. No global second law. Assume S is monotone on all of ℝ and fix τ. If τ ≤ 0, monotonicity gives S(τ) ≤ S(0). If τ ≥ 0, then S(τ) = S(-τ) ≤ S(0), because -τ ≤ 0. Together with step 2, S(τ) = S(0).

## Why the hypothesis is needed
On its own, `World` only requires the second law for τ ≥ 0 and puts no condition on τ < 0. Take the world with entropy S(τ) = τ and everything else as in the toy model. It satisfies the second law on our side and is in fact monotone on all of ℝ. But S(1) ≠ S(0), so clause 3 of the Result fails, and clauses 1 and 2 fail too. The arrow reverses because of the hypothesis's mirror symmetry of entropy across the Bang: the CPT image runs backward in time.

```lean
/-- Thermodynamic content of a CPT-mirror cosmology:
* entropy is nonincreasing in conformal time before the Bang (reversed arrow of time),
* the Bang is the global entropy minimum,
* a second law holding on the whole conformal-time line forces zero entropy production. -/
def Result (w : World) : Prop :=
  AntitoneOn w.entropy (Set.Iic 0) ∧
  (∀ τ : ℝ, w.entropy 0 ≤ w.entropy τ) ∧
  (Monotone w.entropy → ∀ τ : ℝ, w.entropy τ = w.entropy 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The English claim follows Result closely. Points 1 and 2 are clauses 1 and 2 of Result. Point 3 is clause 3. The extra sentence ("any world with a real arrow of time has opposite arrows on its two branches") also holds: clause 1 plus the World's own second law, plus the fact that a mirror-symmetric entropy that varies on one side varies on the other. Three small overstatements: "lowest-entropy moment" only means minimum or tied; "no entropy would ever be produced anywhere" is a physical gloss on "S is constant"; and "the arrow of time" just means the direction in which S is monotone. None of these goes beyond Result, so YES.

**From the wild part.** No. The proof uses only clause 3 of the Hypothesis, S(−τ) = S(τ), together with the second law for τ ≥ 0 that World already assumes. Result is then a basic fact about real functions: if f is even and nondecreasing on [0,∞), then
- f is nonincreasing on (−∞,0],
- f has its minimum at 0,
- f is constant if it is nondecreasing on all of ℝ.

The physically wild content plays no part in the proof: CPT conjugation, antimatter on the other side, the odd scale factor a(τ), the abundance map through `conj`, and the 4.8e8 GeV right-handed-neutrino dark matter. None of the `conj`, `mass`, `helicity`, `baryon`, `lepton`, `isDarkMatter` or `a` fields is touched. Moreover, "entropy is mirror-symmetric" is not something CPT symmetry gives you. Entropy is a scalar that does not change under C, P or T, so this clause was added by hand, and it is already a statement about the arrow of time. Result is a restatement of that clause plus a one-line real-analysis lemma. Keeping only clause 3 of the Hypothesis would give the same theorem.

**Novelty.** Known, and stated in the source paper itself. Boyle, Finn and Turok 2018 (PRL 121, 251301) say the thermodynamic arrow of time points away from the bang in both directions, toward both the future and the past. Boyle and Turok's 2021 "Two-Sheeted Universe, Analyticity and the Arrow of Time" presents why the arrow points away from the bang as the central point. The "no global second law" clause is just the contrapositive for an even function and adds nothing physical. The same picture (entropy minimal at the bounce or bang, with arrows pointing outward on each side) has been around much longer, for example in Carroll and Chen's two-headed arrow of time and in Barbour, Koslowski and Mercati's Janus point. I did not search for those two separately.

**Verdict.** Not worth keeping. The theorem is an elementary fact about even functions that depends on a symmetry assumption about entropy written in by hand. It does not test the CPT-universe hypothesis, and the paper itself already states it.

Searches: "Boyle Finn Turok CPT-symmetric universe arrow of time entropy increases away from Big Bang both sides".

Sources:
- [arXiv:1803.08928 (CPT-Symmetric Universe), catalog record](https://katalog.lib.cas.cz/KNAV/EdsRecord/edsarx,edsarx.1803.08928)
- [CITA: CPT symmetric universe](https://www.cita.utoronto.ca/items/cpt-symmetric-universe)
- [PIRSA talk: CPT symmetric universe](https://pirsa.org/18040100)
- [arXiv:2109.06204, Two-Sheeted Universe, Analyticity and the Arrow of Time](https://www.arxiv.org/abs/2109.06204)
- [ar5iv version of 2109.06204](https://ar5iv.labs.arxiv.org/html/2109.06204)
- [CPT Symmetry in Projective de Sitter Universes (arXiv:2002.07550)](https://arxiv.org/pdf/2002.07550)
