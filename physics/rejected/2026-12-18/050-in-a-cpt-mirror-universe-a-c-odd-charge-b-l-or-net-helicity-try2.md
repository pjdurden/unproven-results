# In a CPT-mirror universe, a C-odd charge (B−L or net helicity) that stays conserved through the Bang must be zero on our side

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [050-in-a-cpt-mirror-universe-a-c-odd-charge-b-l-or-net-helicity-try2.lean](050-in-a-cpt-mirror-universe-a-c-odd-charge-b-l-or-net-helicity-try2.lean)

## Result
Take any additive charge q that flips sign under particle ↔ antiparticle conjugation, such as B−L or net helicity. Measure its comoving content as the net density Σ q_s n_s times the physical comoving volume |a|³. Suppose this comoving charge has one constant value C at every conformal time τ ≠ 0, on both sides of the Bang. Then the net density of q is exactly zero at every moment after the Bang.

Put the other way: if our universe has any net B−L or net helicity, the comoving charge cannot keep one value through the Bang. It must jump from −C before the Bang to +C after it. The Standard Model conserves B−L exactly, sphalerons included. So a CPT-mirror cosmology with nonzero B−L today needs physics that breaks B−L conservation through the Bang, for example lepton-number violating Majorana neutrino masses.

## How it follows from the hypothesis
1. **The net density is odd in τ.** The C-part of the hypothesis gives n_s(−τ) = n_{conj s}(τ). Oddness of q under conj, together with conj∘conj = id, gives q_s = −q_{conj s}. Reindexing the sum over the bijection conj then gives Q(−τ) = −Q(τ), where Q(τ) = Σ q_s n_s(τ).
2. **The physical volume is even in τ.** The T/P part says a is odd, so |a(−τ)| = |a(τ)|.
3. **The comoving charge is odd in τ.** Combining steps 1 and 2, |a(−τ)|³ Q(−τ) = −|a(τ)|³ Q(τ).
4. **The constant must be zero.** Constancy at τ = 1 and at τ = −1 gives C = Q_com(1) and C = Q_com(−1) = −Q_com(1). So C = −C, which means C = 0.
5. **The net density vanishes after the Bang.** For τ > 0 we have a(τ) > 0, so |a(τ)|³ > 0. Since |a(τ)|³ Q(τ) = 0, it follows that Q(τ) = 0.

## Why the hypothesis is needed
Without the mirror relation, a conserved nonzero C-odd charge is consistent. The world `wN` in the proof below shows this. It has a particle and its antiparticle with helicities +1 and −1, and only the particle is present, at density 1. The scale factor is a = 1 for τ ≠ 0 and a(0) = 0. The comoving net helicity is 1 at every τ ≠ 0, yet the net helicity density after the Bang is 1, not 0. This world breaks the hypothesis on purpose: a is even rather than odd, and the antiparticle abundance does not mirror the particle abundance.

```lean
/-- Net density of an additive charge `q` at conformal time τ. -/
def netDensity (w : World) (q : Fin w.n → ℚ) (τ : ℝ) : ℝ :=
  ∑ s : Fin w.n, (q s : ℝ) * w.density s τ

/-- Comoving content of the charge: net density times physical comoving volume |a|³. -/
def comovingCharge (w : World) (q : Fin w.n → ℚ) (τ : ℝ) : ℝ :=
  |w.a τ| ^ 3 * netDensity w q τ

/-- Any C-odd charge whose comoving content takes one constant value at all τ ≠ 0
has zero net density everywhere after the Bang. -/
def Result (w : World) : Prop :=
  ∀ q : Fin w.n → ℚ, (∀ s, q (w.conj s) = - q s) →
    (∃ C : ℝ, ∀ τ : ℝ, τ ≠ 0 → comovingCharge w q τ = C) →
    ∀ τ : ℝ, 0 < τ → netDensity w q τ = 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**Match.** The core English statement does match `Result`: for any C-odd q, if the comoving charge |a|³ Σ q_s n_s equals one constant C at every τ ≠ 0, then the net density is zero for all τ > 0. But the write-up claims more than that:
- "It must jump from −C before the Bang to +C after" comes from the Hypothesis, not from `Result`.
- "The Standard Model conserves B−L exactly, sphalerons included" is outside the formal content, and so is "a CPT-mirror cosmology with nonzero B−L today needs B−L-violating physics through the Bang, e.g. Majorana masses". The step from "constant across τ = 0" to "conserved by the SM" is also wrong. SM B−L conservation is a statement about each side separately. It says nothing about continuity through a singularity where the scale factor is zero, and nothing physical forces the two sides to share one value.
- "Net helicity" is presented as a conserved additive charge that can sit alongside B−L. For massive particles, helicity is not Lorentz-invariant and is not conserved.

Because of these extra claims, the answer is NO.

**From the wild part.** The proof just restates the mirror condition and adds trivial algebra:
- The C-part of the Hypothesis says n_s(−τ) = n_{conj s}(τ). That already means every C-odd density is odd in τ.
- The oddness of `a` makes |a|³ even.
- "An odd function that is constant on τ ≠ 0 is zero" is elementary.
- The "constant through the Bang" premise is not physical. It is put in so it can contradict the mirror, so the theorem amounts to "the mirror flips C-odd charges", which is the definition of the CPT image.
- The dark-matter and neutrino content, which is the wild prediction, is never used.

This is the hypothesis used in a decorative, restatement-level way.

**Novelty.** In Boyle–Finn–Turok, the pre-Bang universe is the CPT image of ours by construction. Its baryon and lepton asymmetries are the opposite of ours, and the pair as a whole has zero net charge. The theorem is that built-in feature in a slightly different form. My search found the BFT framework and its matter/antimatter framing. It did not turn up a separate explicit statement of this exact "constant ⇒ zero" form, but that form is a trivial repackaging.

**Verdict:** not worth keeping.

Sources:
- [CPT-Symmetric Universe, arXiv:1803.08928](https://arxiv.org/pdf/1803.08928)
- [The Big Bang, CPT, and neutrino dark matter, arXiv:1803.08930](https://arxiv.org/abs/1803.08930v1)
- [CITA summary](https://www.cita.utoronto.ca/items/cpt-symmetric-universe)
- [PIRSA talk](https://pirsa.org/18040100)
- [arXiv:2603.22381](https://arxiv.org/html/2603.22381v1)
