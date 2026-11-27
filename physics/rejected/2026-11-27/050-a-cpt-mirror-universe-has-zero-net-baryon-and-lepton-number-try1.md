# A CPT-mirror universe has zero net baryon and lepton number at the Bang, and the Bang is its entropy minimum

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-11-27
- Status: REJECTED
- Lean: [050-a-cpt-mirror-universe-has-zero-net-baryon-and-lepton-number-try1.lean](050-a-cpt-mirror-universe-has-zero-net-baryon-and-lepton-number-try1.lean)

## Result
Define the net density of a charge q (baryon or lepton number) at conformal time τ as the sum over species s of q(s) times density(s, τ). Every World that satisfies the hypothesis has these four properties:

1. The net baryon-number density at the Bang (τ = 0) is exactly zero.
2. The net lepton-number density at the Bang is exactly zero.
3. The total entropy at the Bang is no larger than at any other time, before or after it.
4. Before the Bang, entropy never increases as τ increases. Seen from our side, time's arrow on the other side points backward.

A World imposes the second law only for τ ≥ 0, and it says nothing about charge densities at τ = 0. The four statements come from combining the CPT reflection with the single-particle facts about C.

## How it follows from the hypothesis
1. The hypothesis gives density(s, -τ) = density(conj s, τ). Substituting this into the net charge gives Q(-τ) = Σ_s q(s) density(conj s, τ). Using q(s) = -q(conj s), this equals Σ_s -(q(conj s) density(conj s, τ)).
2. `conj` is an involution, so it is a permutation of the species. Reindexing the sum by s ↦ conj s gives Q(-τ) = -Q(τ). So every C-odd net charge is an odd function of conformal time.
3. At τ = 0 this reads Q(0) = -Q(0), so Q(0) = 0. This applies to baryon number and to lepton number.
4. If τ ≥ 0, the second law gives S(0) ≤ S(τ). If τ < 0, mirror symmetry gives S(τ) = S(-τ) with -τ > 0, so S(0) ≤ S(-τ) = S(τ).
5. If σ ≤ τ ≤ 0, then S(τ) = S(-τ) and S(σ) = S(-σ). Since 0 ≤ -τ ≤ -σ, the second law gives S(-τ) ≤ S(-σ). So entropy is antitone before the Bang.

## Why the hypothesis is needed
Take a World with one self-conjugate species and entropy S(τ) = τ. It obeys the second law for τ ≥ 0, but S(-1) = -1 < 0 = S(0). So the Bang is not the entropy minimum, and the Result fails. Without the mirror condition, nothing links the pre-Bang branch, or the charge content at τ = 0, to anything else.

```lean
/-- Net density of a charge `q` (e.g. baryon or lepton number) at conformal time τ. -/
def charge (w : World) (q : Fin w.n → ℚ) (τ : ℝ) : ℝ :=
  ∑ s, (q s : ℝ) * w.density s τ

def Result (w : World) : Prop :=
  charge w w.baryon 0 = 0 ∧
  charge w w.lepton 0 = 0 ∧
  (∀ τ : ℝ, w.entropy 0 ≤ w.entropy τ) ∧
  (∀ σ τ : ℝ, σ ≤ τ → τ ≤ 0 → w.entropy τ ≤ w.entropy σ)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement matches all four parts of `Result`: net baryon density is zero at τ=0, net lepton density is zero at τ=0, S(0) ≤ S(τ) for every τ, and S is antitone on τ ≤ 0. The phrase "time's arrow on the other side points backward" is a gloss on part 4, not an extra claim. One small point: the claim says the CPT reflection is combined with "the single-particle facts about C", but the proof only uses `baryon_conj`/`lepton_conj` and the involution property. Mass and helicity are not used.
- **From the wild part.** The result just restates the symmetry that was assumed.
  - The charge part: the hypothesis sets density(s,−τ) = density(conj s, τ) and the World makes q C-odd. That makes Q an odd function of τ, and any odd function is zero at 0. The modelling axiom `baryon_conj` does the real work, and the only extra step is reindexing a sum over a permutation.
  - The entropy part: S(−τ) = S(τ) is assumed outright. An even function that is monotone on [0,∞) has its minimum at 0 and is antitone on (−∞,0]. That is elementary real analysis.
  - None of the physically substantive content of Boyle–Finn–Turok is used: the analytic continuation through the Bang, the selection of a CPT-invariant vacuum, and the 4.8×10⁸ GeV right-handed-neutrino dark matter. The theorem is a special case of "a mirror symmetry forces C-odd quantities to vanish on the mirror plane and even quantities to be extremal there". Any reflection-symmetric toy model gives the same result, so the CPT-universe idea is decorative here.
  - Part 4 only re-expresses the assumed entropy symmetry. It is not a derived physical arrow of time.
- **Novelty.** The arrow-of-time content is stated in the original paper and in its follow-up: the thermodynamic arrow points away from the Bang in both directions, and the state is CPT-symmetric, so the universe/anti-universe pair has no net C-odd charge. Search: "Boyle Finn Turok CPT-symmetric universe entropy increases away from bang arrow of time reversed".
  - [arXiv:1803.08928 record](https://katalog.lib.cas.cz/KNAV/EdsRecord/edsarx,edsarx.1803.08928)
  - [Two-Sheeted Universe, Analyticity and the Arrow of Time, arXiv:2109.06204](https://www.arxiv.org/abs/2109.06204) ([ar5iv](https://ar5iv.labs.arxiv.org/html/2109.06204))
  - [PIRSA talk](https://pirsa.org/18040100)
  - [CITA summary](https://www.cita.utoronto.ca/items/cpt-symmetric-universe)
- **Verdict:** not worth keeping. It is correct but trivial, and it adds nothing to the literature.
