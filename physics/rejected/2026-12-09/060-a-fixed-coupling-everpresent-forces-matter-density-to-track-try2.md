# A fixed-coupling everpresent Λ forces matter density to track V^(-1/2) within a factor 10^4 over all of cosmic history

- Hypothesis: #60 The cosmological constant fluctuates ([file](../../hypotheses/060-the-cosmological-constant-fluctuates.md), [Lean](../../formal/H060.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [060-a-fixed-coupling-everpresent-forces-matter-density-to-track-try2.lean](060-a-fixed-coupling-everpresent-forces-matter-density-to-track-try2.lean)

## Result

For every pair of epochs j and k, at any separation in cosmic time,

  V_j · ρ_M,j² ≤ 10⁴ · V_k · ρ_M,k².

So the dimensionless combination ρ_M·√V can vary by at most a factor of 100 over the whole history. This holds from the first epoch onward and does not depend on the FRW scaling constants a and A. In other words, the ambient density must decay like V^(-1/2), which is Sorkin's Λ ~ V^(-1/2) ~ H² law, inside a universal band.

This is a constraint on the background cosmology alone. Nothing in it is random. It rules out, for example, any reheating or phase transition that raises ρ_M t² by more than a factor 100 relative to another epoch. The World structure's own scaling assumption allows that, because it bounds ρ_M t² only between arbitrary constants a and A.

## How it follows from the hypothesis

1. The hypothesis gives one coupling α. That same α sets the r.m.s. dark-energy size α²/V_k at every epoch.
2. Comparability at epoch j, ρ_M,j²/100 ≤ α²/V_j, multiplied by V_j > 0, gives ρ_M,j² V_j ≤ 100 α² (lemma `A`).
3. Comparability at epoch k, α²/V_k ≤ 100 ρ_M,k², multiplied by V_k > 0, gives α² ≤ 100 ρ_M,k² V_k (lemma `B`).
4. Chaining these through the shared α² gives V_j ρ_M,j² ≤ 10⁴ V_k ρ_M,k². What makes this work is that the dark energy is the same Poisson-fluctuation law with one universal coupling, and it is "always comparable" at every epoch. That turns a statement about dark energy into a rigid statement about how the matter history evolves.

## Why the hypothesis is needed

The World structure on its own allows ρ_M t² to wander anywhere in [a, A]. The counterexample `W2` keeps the Poisson sprinkling and V = t⁴ with t = 2^(k+1). It sets ρ_M = c_k / t², with c_0 = 1 and c_k = 1000 for k ≥ 1. It satisfies every field of World, including the scaling assumption with a = 1 and A = 1000. But V·ρ_M² = c_k², which jumps from 1 to 10⁶, and that breaks the 10⁴ bound between epochs 1 and 0.

```lean
/-- Over all of cosmic history, `V · ρ_M²` varies by at most a factor `10⁴`:
the ambient density tracks the inverse square root of the causal-past volume. -/
def Result (w : World) : Prop :=
  ∀ j k : ℕ, w.V j * w.rhoM j ^ 2 ≤ 10000 * (w.V k * w.rhoM k ^ 2)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The formula part of the English is right: for all j and k, V_j ρ_M,j² ≤ 10⁴ V_k ρ_M,k², with no dependence on a or A. Two claims go beyond what Result says:
  - "Rules out any reheating that raises ρ_M t² by more than a factor 100." This does not follow. V ρ_M² = (V/t⁴)(ρ_M t²)², so the bound on ρ_M t² is 100·√(A/a), not 100. Result says nothing about ρ_M t² without the World scaling constants.
  - "Sorkin's Λ ~ V^(-1/2) ~ H² law" is an outside interpretation. Result only constrains ρ_M √V.
- **From the wild part.** Result uses only clause (2), "|α|/√V is within a factor of 10 of ρ_M at every k, with one fixed α." That clause already says ρ_M √V lies in [|α|/10, 10|α|] at every epoch. Result is that sentence with α eliminated: the ratio of two numbers in the same band is at most 100, and squaring gives 10⁴. That is a restatement of the hypothesis, not a consequence of it. None of the wild content is used:
  - the Poisson sprinkling, the `law` field, `cnt`, and the claim that ρ_Λ equals the counting fluctuation (clause 1)
  - the sign changes (clause 3)

  The "fixed coupling" plus "factor 10" is a choice made in the formalisation. It was not derived from causal-set physics. The counterexample W2 only shows that clause (2) is not implied by World, which is trivial.
- **Novelty.** That the everpresent Λ fluctuation magnitude scales as V^(-1/2) ~ H² ~ ρ_critical, and so tracks the total or ambient density, is stated explicitly in the original papers:
  - Ahmed, Dodelson, Greene and Sorkin (2002) give ρ_Λ ~ V^(-1/2) ~ H² ~ ρ_critical.
  - Ahmed and Sorkin (2012) say the fluctuation magnitude should "track the total energy density".

  Result is the same tracking statement with an explicit factor of 100.
- **Verdict:** don't keep it. It is a tautological rearrangement of a hypothesis clause, and the content is already in the literature. Search: "Sorkin everpresent Lambda fluctuations Lambda ~ V^{-1/2} ~ H^2 tracks matter density".

Sources:
- [Everpresent Λ (astro-ph/0209274)](https://arxiv.org/abs/astro-ph/0209274)
- [Everpresent Lambda II: Structural Stability (1210.2589)](https://arxiv.org/pdf/1210.2589)
- [Out of Nowhere: causal sets (2009.02951)](https://arxiv.org/pdf/2009.02951)
- [Aspects of Everpresent Λ (I) (2304.03819)](https://arxiv.org/pdf/2304.03819)
