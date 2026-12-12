# Baryon-violating proton decay must emit a lighter particle whose electric charge differs from its baryon number

- Hypothesis: #67 Protons decay ([file](../../hypotheses/067-protons-decay.md), [Lean](../../formal/H067.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [067-baryon-violating-proton-decay-must-emit-a-lighter-particle-w-try2.lean](067-baryon-violating-proton-decay-must-emit-a-lighter-particle-w-try2.lean)

## Result
In every world satisfying the hypothesis, some open proton decay channel contains a product particle b with three properties: b is not the proton, b is lighter than the proton, and b's electric charge Q(b) is not equal to its baryon number B(b).

Put simply, a decaying proton cannot turn entirely into particles that share its own pattern Q = B. Some lighter particle whose charge does not match its baryon number has to appear among the products. A positron, with Q = 1 and B = 0, is an example. Another way to say it: the quantity Q − B is 0 for the proton, the decay breaks it, and some product carries it away.

## How it follows from the hypothesis
1. The baryon-violation part of the hypothesis gives a channel F with a positive proton decay rate and Σ_F B ≠ B(p) = 1.
2. Every product b in F is lighter than the proton. Masses are nonnegative, so m(b) ≤ Σ_F m (lemma `le_sum_of_mem`). The `kinematic` assumption gives Σ_F m < m(p). Since m(b) < m(p), b is not the proton (lemma `mem_lighter`).
3. Suppose, for contradiction, that every lighter product other than the proton had Q(b) = B(b). Then the multiset of baryon numbers over F equals the multiset of charges over F, cast to ℚ.
4. Casting commutes with multiset sums (lemma `cast_sum`), so Σ_F B = (Σ_F Q : ℚ).
5. Charge conservation (`charge_cons`) gives Σ_F Q = Q(p) = 1, so Σ_F B = 1 = B(p). This contradicts step 1.

## Why the hypothesis is needed
Proton decay alone does not force this result if baryon number is conserved. The witness world for `needs` has a proton that does decay, through p → X⁺ + Y⁰:
- X has Q = 1, B = 1 and mass 1 MeV.
- Y has Q = 0, B = 0 and mass 1 MeV.

This decay conserves charge, is kinematically allowed, has two bodies and conserves baryon number. Every species lighter than the proton has Q = B, so Result fails. What forces a product with Q ≠ B is the clash between the violated sum Σ_F B ≠ 1 and the conserved sum Σ_F Q = 1.

```lean
/-- Some open proton decay channel contains a product, distinct from and lighter than the
proton, whose electric charge differs from its baryon number. -/
def Result (w : World) : Prop :=
  ∃ F ∈ w.channels, 0 < w.rate w.proton F ∧
    ∃ b ∈ F, b ≠ w.proton ∧ w.mass b < w.mass w.proton ∧ ((w.charge b : ℚ) ≠ w.baryon b)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English claim matches Result closely enough. One small wording gap: the English says "*baryon-violating* proton decay must emit…". Result only says that *some* open proton channel contains such a product, and does not say it is the baryon-violating channel. That makes Result weaker than the English, not stronger, so the English slightly overclaims. The proof does get its witness from the violating channel. Two of the three conditions, "b ≠ proton" and "b lighter than proton", come straight from the modelling assumptions (`kinematic` plus `mass_nonneg`). They add nothing. The only real content is Q(b) ≠ B(b).
- **From the wild part.** The argument only works because baryon number is violated, so the dependence on the hypothesis is real. But it is trivial. The core is two lines of bookkeeping: the total charge of the products equals 1, the total baryon number does not equal 1, so the two sums differ and some product must have Q ≠ B. In other words, Q is conserved and B is not, so Q − B is not conserved. Restating "B is violated while Q is conserved" as "some product has Q ≠ B" is nearly a rephrasing. The first half of the hypothesis (survival probability → 0, "every proton eventually decays") is never used. The physics also says nothing new: it does not touch stars, white dwarfs, lifetimes, or B − L conservation. A hostile referee would call this a trivial corollary of the definitions.
- **Novelty.** This is standard textbook material. The proton is the lightest baryon, so any decay must violate B. Charge conservation forces a charged non-baryon among the products, typically a positron as in p → e⁺π⁰, and the usual GUT operators conserve B − L. Searched "proton decay charge conservation baryon number violation must emit lepton positron Q − B lightest baryon". Relevant sources:
  - [Wikipedia: Proton decay](https://en.wikipedia.org/wiki/Proton_decay)
  - [HyperPhysics: Conservation of Baryon Number](https://hyperphysics.phy-astr.gsu.edu/hbase/Astro/wcbar.html)
  - [arXiv 2203.08771 (BNV white paper)](https://arxiv.org/pdf/2203.08771)
  - [arXiv 0810.4551 (DUSEL theory white paper)](https://arxiv.org/pdf/0810.4551)
  - [arXiv 2003.02270](https://arxiv.org/pdf/2003.02270)
- **Verdict:** don't keep it.
