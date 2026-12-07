# Comoving baryon and lepton number are conserved straight through a CPT-mirror Bang

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [050-comoving-baryon-and-lepton-number-are-conserved-straight-thr-try2.lean](050-comoving-baryon-and-lepton-number-are-conserved-straight-thr-try2.lean)

## Result
Let Q(τ) = Σ_s q_s n_s(τ) be the net density of an additive charge q, such as baryon or lepton number. Let a(τ)³ Q(τ) be the comoving charge: the net charge in a fixed comoving volume, measured with the signed scale factor. Suppose the comoving baryon number has one constant value c at every time after the Bang, so baryon number is conserved on our side. Then it has the same value c at every time before the Bang. The same is true for lepton number.

Before the Bang the universe is made of antimatter, so its net charge density has the opposite sign to ours. You might expect the comoving charge to jump from c to −c across the Bang, but it does not. The mirror also reverses the sign of a³, and the two sign flips cancel. A conserved charge passes through the singularity with its value unchanged.

## How it follows from the hypothesis
1. **The net charge density is odd in time.** By the density clause, Q(−τ) = Σ_s q_s n_{conj s}(τ). Re-index the finite sum using the bijection conj, an involution on the species. This gives Σ_s q_{conj s} n_s(τ). The CPT fact q_{conj s} = −q_s then gives Q(−τ) = −Q(τ).
2. **The comoving volume factor is odd.** By the scale-factor clause, a(−τ)³ = (−a(τ))³ = −a(τ)³.
3. **The comoving charge is even.** Multiplying steps 1 and 2 gives a(−τ)³ Q(−τ) = a(τ)³ Q(τ).
4. **Conservation carries over.** Take τ < 0. Then −τ > 0, so the comoving charge at −τ equals c. By step 3 the comoving charge at τ also equals c. Applying this with q = baryon number and with q = lepton number gives the Result.

## Why the hypothesis is needed
Without the hypothesis the result can fail. Take a world with two species, a baryon (B = +1) and its antibaryon (B = −1), linked by conj. The antibaryon has density 1 and the baryon has density 0. The scale factor is a(τ) = 1 for τ > 0 and 0 otherwise. All the World axioms hold. After the Bang the comoving baryon number is constant at −1, but before the Bang it is 0, so the Result fails.

The result uses both wild clauses:
- The antimatter clause makes the charge density odd.
- The odd scale factor reverses the orientation of comoving volume.

If you keep the antimatter clause but use an even scale factor (a bounce), the same steps give −c before the Bang instead of c.

```lean
/-- Net density of an additive charge `q` (baryon or lepton number) at conformal time τ. -/
def netCharge (w : World) (q : Fin w.n → ℚ) (τ : ℝ) : ℝ :=
  ∑ s, (q s : ℝ) * w.density s τ

/-- Net charge in a fixed comoving volume, using the signed scale factor. -/
def comovingCharge (w : World) (q : Fin w.n → ℚ) (τ : ℝ) : ℝ :=
  w.a τ ^ 3 * netCharge w q τ

/-- If the comoving charge is conserved (constant) after the Bang, it has the same
constant value before the Bang. -/
def ConservedThroughBang (w : World) (q : Fin w.n → ℚ) : Prop :=
  ∀ c : ℝ, (∀ τ : ℝ, 0 < τ → comovingCharge w q τ = c) →
    ∀ τ : ℝ, τ < 0 → comovingCharge w q τ = c

def Result (w : World) : Prop :=
  ConservedThroughBang w w.baryon ∧ ConservedThroughBang w w.lepton
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH:** The English says what `Result` says. If a³·Σq·n is constant at c for all τ > 0, it equals c for all τ < 0, for both baryon and lepton number. The counterexample (a = 1 for τ > 0, 0 otherwise; only the antibaryon present) satisfies every World axiom and breaks the Result. The remark about a bounce giving −c is commentary, not an extra claim.
- **FROM_WILD: NO.** Here is why:
  - **It is a restatement of the symmetry.** The hypothesis defines the τ < 0 branch as an exact image of the τ > 0 branch. Any quantity built to be even under that reflection must copy its value on our side onto the other side. "Conserved through the Bang" is only the statement that a reflected constant is still constant. The physics is just odd × odd = even: (−a³)(−Q) = a³Q. The "two sign flips cancel" story repackages that parity count.
  - **The key observable was chosen to make the result come out.** `comovingCharge` uses the *signed* a³. That gives "volume" a negative sign before the Bang, with no physical justification. With the physically natural |a|³, or with proper volume, the same hypothesis gives −c. So the result depends on a definition chosen to cancel the C-flip, not on the CPT-mirror idea.
  - **The wild part does not decide the outcome.** Nothing here is specific to an antimatter universe running backward in time. A plain "the past copies the future" assumption, with no C at all and an even scale factor, would also carry over a conserved charge. The headline prediction (4.8×10⁸ GeV right-handed-neutrino dark matter) is not touched. Neither are vacuum selection or the baryon asymmetry. Entropy, helicity and mass play no role.
  - **Verdict:** this is a definitional symmetry identity, not a consequence of the hypothesis. Not worth keeping.
- **NOVELTY:** The search did not turn up this exact "signed comoving charge is even" statement. It is a trivial parity remark. BFT's own setup already treats a(τ) ∝ τ as odd through the Bang (analytic continuation; Volovik's version is compared in 2002.07550), so the cancellation is implicit there. I did not confirm that in the full text.
- **Searches:** "Boyle Finn Turok CPT-symmetric universe baryon number conserved across Bang scale factor odd a(-τ) = -a(τ)". Sources:
  - [arXiv 1803.08928 (alphaxiv)](https://alphaxiv.org/abs/1803.08928)
  - [PRL 121, 251301 abstract](https://ui.adsabs.harvard.edu/abs/2018PhRvL.121y1301B/abstract)
  - [arXiv 1803.08930](https://arxiv.org/abs/1803.08930v2)
  - [arXiv 2002.07550](https://arxiv.org/pdf/2002.07550)
  - [PIRSA talk](https://pirsa.org/18040100)
  - [core.ac.uk PDF](https://core.ac.uk/download/334960649.pdf)
