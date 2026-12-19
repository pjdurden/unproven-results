# A CPT-mirror Bang has zero net baryon and lepton number and minimal entropy

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [050-a-cpt-mirror-bang-has-zero-net-baryon-and-lepton-number-and-try1.lean](050-a-cpt-mirror-bang-has-zero-net-baryon-and-lepton-number-and-try1.lean)

## Result
In any World satisfying the hypothesis:
1. The net baryon number density at the Bang is zero: Σ_s B(s) n_s(0) = 0.
2. The net lepton number density at the Bang is also zero.
3. The Bang is a global minimum of entropy. S(0) ≤ S(τ) for every conformal time τ, including times before the Bang.

So the Bang is matter-antimatter neutral. Any baryon or lepton asymmetry in our universe has to be produced after τ = 0. Also, the arrow of time points away from the Bang on both sides, even though the World imposes the second law only for τ ≥ 0.

## How it follows from the hypothesis
1. Set τ = 0 in the density clause of the hypothesis. Since -0 = 0, this gives n_s(0) = n_{conj s}(0) for every species s. At the mirror point itself, each particle is exactly as abundant as its antiparticle.
2. `conj` is an involution, so it is a bijection of the species labels. Relabelling the sum Σ_s q(s) n_s(0) by s ↦ conj s therefore leaves it unchanged.
3. Take any charge q that is odd under conjugation (q(conj s) = -q(s)). Combine step 1 with conj ∘ conj = id. The relabelled sum is then Σ_s -q(s) n_s(0), which is minus the original sum. A real number equal to its own negative is zero.
4. Baryon number and lepton number are both odd under `conj` (these are World fields). Applying step 3 to each gives parts 1 and 2.
5. For τ ≥ 0, the second law on [0, ∞) gives S(0) ≤ S(τ).
6. For τ < 0, the entropy clause of the hypothesis, applied at -τ, gives S(τ) = S(-τ). Since -τ > 0, step 5 gives S(0) ≤ S(-τ) = S(τ).

## Why the hypothesis is needed
Without the hypothesis, nothing ties the τ < 0 branch to the τ > 0 branch. A World can satisfy the second law on our side while its entropy keeps falling into the past before the Bang, for example S(τ) = τ. In that World S(-1) = -1 < 0 = S(0), so part 3 of the Result fails (this is the World `wArrow` in `needs`). The charge statements also depend on the hypothesis. In general nothing forces particle and antiparticle densities to agree at τ = 0. Only the CPT mirror, evaluated at its fixed point, forces each particle to be as abundant as its antiparticle.

```lean
/-- net density of a species charge `q` at conformal time τ -/
def netCharge (w : World) (q : Fin w.n → ℚ) (τ : ℝ) : ℝ :=
  ∑ s, (q s : ℝ) * w.density s τ

/-- net baryon number density -/
def netBaryon (w : World) (τ : ℝ) : ℝ := netCharge w w.baryon τ

/-- net lepton number density -/
def netLepton (w : World) (τ : ℝ) : ℝ := netCharge w w.lepton τ

/-- The Bang is baryon- and lepton-neutral and is the global entropy minimum. -/
def Result (w : World) : Prop :=
  netBaryon w 0 = 0 ∧ netLepton w 0 = 0 ∧ ∀ τ : ℝ, w.entropy 0 ≤ w.entropy τ
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH (no):** Points 1–3 in the English match Result. The "So…" paragraph claims more than Result does:
  - "Any baryon or lepton asymmetry has to be produced after τ = 0." Result says nothing about any time after 0. It only gives net charge zero at the single instant τ = 0.
  - "The arrow of time points away from the Bang on both sides." Result only says S(0) ≤ S(τ). That is a global minimum, not monotonic decrease for τ < 0. Monotonicity before the Bang would follow from the hypothesis, but Result doesn't state it.
  - Physically, quoting finite number densities at a(0) = 0 is odd. In the BFT setup, densities blow up at the Bang. In this World nothing links density to the scale factor `a`, so "neutral at the Bang" carries no physical meaning.
- **FROM_WILD (no):** The result is the hypothesis evaluated at its own fixed point, plus bookkeeping.
  - The charge part puts τ = 0 into the density clause to get n_s(0) = n_{conj s}(0). Relabelling a sum by an involution then kills any charge that is odd under conj. That is standard algebra, and the World supplies the oddness of baryon and lepton number. A world that is C-symmetric at the single instant τ = 0 gives the same result. Nothing about an anti-universe, time reversal, or the branch before the Bang is used.
  - The entropy part is the assumed clause S(−τ) = S(τ) combined with the second law that the World already imposes for τ ≥ 0. It restates an assumption, not a consequence.
  - The odd scale factor, which is the actual "mirror" content of the model, is never used. Neither is the dark-matter or right-handed-neutrino prediction, which is the wild payoff.
- **NOVELTY (known):** A CPT-symmetric state with a mirror image at the Bang, and therefore C-neutral there, is the defining premise of BFT, not a new result. Entropy growing away from the Bang in both directions is a standard theme in two-sided-arrow models such as Carroll–Chen and Barbour's Janus point. One search found the BFT papers and a later critique; none treat charge neutrality at the Bang as a separate finding. BFT themselves say the model does not explain the observed baryon asymmetry, so this result adds nothing there either.
- **Verdict:** Not worth keeping. It is a trivial restatement of the assumption at its fixed point, with an English summary that overclaims.

Sources:
- [arXiv:1803.08928](https://arxiv.org/abs/1803.08928) (BFT, the PRL)
- [arXiv:1803.08930](https://arxiv.org/abs/1803.08930v2) (BFT, the long companion paper)
- [arXiv:2002.07550](https://arxiv.org/pdf/2002.07550v1) (critique, compared with Volovik)
- [Physics World coverage](https://physicsworld.com/?p=76785)
- [Boyle slides](https://indico.hep.manchester.ac.uk/static/5326/contributions/402-15-0-slides)
