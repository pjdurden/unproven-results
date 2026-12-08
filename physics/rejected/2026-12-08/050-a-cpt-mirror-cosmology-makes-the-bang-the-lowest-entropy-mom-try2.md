# A CPT-mirror cosmology makes the Bang the lowest-entropy moment, rules out a global arrow of time, and requires every C-odd charge excess to be generated after the Bang

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-08
- Status: REJECTED
- Lean: [050-a-cpt-mirror-cosmology-makes-the-bang-the-lowest-entropy-mom-try2.lean](050-a-cpt-mirror-cosmology-makes-the-bang-the-lowest-entropy-mom-try2.lean)

## Result
Take any world that satisfies the CPT-mirror hypothesis. Then:

1. **Past Hypothesis.** The entropy at the Bang is the lowest the universe ever has, at any conformal time on either side: S(0) ≤ S(τ) for every τ.
2. **No global arrow of time.** Suppose entropy never decreased over the whole time line, before and after the Bang. Then it is constant forever. So a thermodynamic history that is not constant must have its arrow reversed on the far side of the Bang.
3. **Sakharov-type statement.** Take any charge that flips sign under C, meaning q(s̄) = −q(s). This covers baryon number, lepton number, B−L and electric charge.
   - Its net density is exactly zero at the Bang.
   - If its net density stays at its Bang value for all τ ≥ 0, then it is zero at every time, before and after the Bang.

   So a nonzero matter excess today forces the net charge density to change after the Bang. Some process of baryogenesis or leptogenesis is required.

## How it follows from the hypothesis
1. **Lemma: net charge is odd in time.** Write N_q(τ) = Σ_s q(s)·n_s(τ) for a C-odd charge q.
   - The C-clause gives n_s(−τ) = n_{s̄}(τ). Because conj is an involution, q(s) = q(s̄̄).
   - So N_q(−τ) is a sum of terms g(s̄), where g(t) = q(t̄)·n_t(τ).
   - conj is a permutation of the finite set of species, so the sum can be reindexed: N_q(−τ) = Σ_t q(t̄)·n_t(τ).
   - Since q(t̄) = −q(t), this equals −N_q(τ).
2. **Charge vanishes at the Bang.** Set τ = 0 in the lemma: N_q(0) = −N_q(0), so N_q(0) = 0.
3. **Constant charge means zero charge.** Suppose N_q is constant on τ ≥ 0.
   - For τ ≥ 0, N_q(τ) = N_q(0) = 0.
   - For τ ≤ 0, the lemma gives N_q(τ) = −N_q(−τ) = 0.
4. **The Bang is the entropy minimum.** Take any τ.
   - If τ ≥ 0, the second law on our side gives S(0) ≤ S(τ).
   - If τ ≤ 0, the entropy mirror gives S(τ) = S(−τ). Since −τ ≥ 0, the second law gives S(0) ≤ S(−τ).
5. **No global arrow.** Suppose S is monotone on all of ℝ. Step 4 gives S(0) ≤ S(τ), so it is enough to show S(τ) ≤ S(0).
   - For τ ≤ 0 this follows directly from monotonicity.
   - For τ ≥ 0, S(τ) = S(−τ) ≤ S(0), using monotonicity at −τ ≤ 0.

   Antisymmetry then gives S(τ) = S(0).

## Why the hypothesis is needed
The World axioms constrain entropy only for τ ≥ 0, and nothing in them links the two sides of the Bang. A counterexample is the toy universe with entropy S(τ) = τ.
- It obeys the second law on our side.
- Before the Bang its entropy drops below the Bang value: S(−1) = −1 < 0 = S(0).

So clause 1 fails. Without the hypothesis the Bang is not special, and a low-entropy beginning has to be assumed instead of derived.

```lean
/-- net density of a charge `q` (e.g. baryon or lepton number) at conformal time τ -/
def netCharge (w : World) (q : Fin w.n → ℚ) (τ : ℝ) : ℝ :=
  ∑ s : Fin w.n, (q s : ℝ) * w.density s τ

def Result (w : World) : Prop :=
  (∀ τ : ℝ, w.entropy 0 ≤ w.entropy τ) ∧
  (Monotone w.entropy → ∀ τ : ℝ, w.entropy τ = w.entropy 0) ∧
  (∀ q : Fin w.n → ℚ, (∀ s, q (w.conj s) = - q s) →
      netCharge w q 0 = 0 ∧
      ((∀ τ : ℝ, 0 ≤ τ → netCharge w q τ = netCharge w q 0) →
        ∀ τ : ℝ, netCharge w q τ = 0))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The English follows Result clause by clause:
- S(0) ≤ S(τ) for every τ.
- If S is monotone on all of ℝ, it is constant.
- A C-odd charge has zero net density at τ = 0, and if it stays constant for τ ≥ 0 it is zero at all times.

The phrases "rules out a global arrow" and "must be generated after the Bang" are just contrapositives of clauses 2 and 3. "Lowest" means a non-strict minimum, which is what S(0) ≤ S(τ) says. Electric charge is listed only as an example of an arbitrary C-odd q, so it adds nothing beyond Result.

**From wild: no.** Every clause of Result is elementary calculus applied to symmetries that the Hypothesis simply writes down:
- **Clause 1:** The entropy clause says S is even. The World gives monotonicity on [0,∞). An even function that is monotone on [0,∞) has its minimum at 0. That is all clause 1 says.
- **Clause 2:** An even function that is monotone on all of ℝ is constant. This is a one-line fact.
- **Clause 3:** The density clause, plus reindexing a finite sum by an involution, makes N_q an odd function. An odd function vanishes at 0, and an odd function that is constant on [0,∞) is zero everywhere.
- **The scale-factor clause:** a(−τ) = −a(τ) is never used.
- **The physics:** No CPT dynamics, vacuum selection, or field theory enters. The parts of Boyle–Finn–Turok that are actually wild (the unique CPT-invariant vacuum, the 4.8×10⁸ GeV right-handed neutrino as dark matter) play no role.
- **The arrow of time:** The paper's "arrow points away from the Bang in both directions" is put in by hand as the stipulation S(−τ) = S(τ). It is not derived.

The result is a restatement of the encoded symmetry plus textbook facts about even and odd functions. The "Why the hypothesis is needed" counterexample (S(τ) = τ) only shows that an assumption was added, not that anything non-trivial was derived from it.

**Novelty: known.** Boyle, Finn and Turok say explicitly that the thermodynamic arrow of time points away from the Bang in both directions. Their pre-Bang branch is the antimatter CPT image, so any baryon or lepton excess is mirrored on the other side. They also say their framework provides a new interpretation of the baryon asymmetry. Boyle and Turok's "Two-Sheeted Universe, Analyticity and the Arrow of Time" (2021) develops the arrow-of-time point further. The C-odd charge statement is the standard Sakharov observation that a C-symmetric (or CPT-mirror) initial state has zero net charge.

**Verdict:** Not worth keeping. It is trivial bookkeeping on a hypothesis stated by fiat, and it repeats claims already in the source paper.

Search: "Boyle Finn Turok CPT-symmetric universe arrow of time entropy reversed before Big Bang baryon asymmetry"

Sources:
- [arXiv:1803.08928 (alphaxiv mirror)](https://alphaxiv.org/abs/1803.08928)
- [CPT-Symmetric Universe, PRL (ADS)](https://ui.adsabs.harvard.edu/abs/2018PhRvL.121y1301B/abstract)
- [CITA summary](https://www.cita.utoronto.ca/items/cpt-symmetric-universe)
- [PIRSA talk](https://pirsa.org/18040100)
- [Boyle & Turok, Two-Sheeted Universe, Analyticity and the Arrow of Time, arXiv:2109.06204](https://arxiv.org/pdf/2109.06204v1)
- [CPT Symmetry in Projective de Sitter Universes, arXiv:2002.07550](https://arxiv.org/pdf/2002.07550)
- [Baryon and Time Asymmetries of the Universe, hep-ph/9505413](https://arxiv.org/pdf/hep-ph/9505413)
