# In a CPT-mirror cosmos, entropy grows with distance from the Bang and the antiverse has the same mass density as ours

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [050-in-a-cpt-mirror-cosmos-entropy-grows-with-distance-from-the-try3.lean](050-in-a-cpt-mirror-cosmos-entropy-grows-with-distance-from-the-try3.lean)

## Result
Suppose the universe and its pre-Bang partner form a CPT-symmetric pair. Then two things follow.

1. **Entropy depends only on |τ|.** For any two conformal times τ₁ and τ₂ with |τ₁| ≤ |τ₂|, we have S(τ₁) ≤ S(τ₂). This has three consequences:
   - The Bang is a global entropy minimum, so the low-entropy initial state is a consequence and not an extra assumption.
   - Before the Bang, entropy decreases as τ increases. The arrow of time points backward there.
   - Any moment on either side has at most the entropy of any moment further from the Bang, on either side.
2. **The antiverse has the same rest-mass density as ours.** It is made of antiparticles, but its total rest-mass density at time −τ equals ours at time τ. So it gravitates normally, with no "negative mass" antimatter.

## How it follows from the hypothesis
1. Step 1 (`ent_abs`): the entropy clause S(−τ) = S(τ) gives S(τ) = S(|τ|) for every τ. If τ ≥ 0 there is nothing to do. If τ ≤ 0, then |τ| = −τ and the mirror clause applies.
2. Step 2: |τ₁| and |τ₂| both lie in [0, ∞), where the second law holds. So |τ₁| ≤ |τ₂| gives S(|τ₁|) ≤ S(|τ₂|). Step 1 then turns this into S(τ₁) ≤ S(τ₂).
3. Step 3: the C-clause of the hypothesis rewrites ρ(−τ) = Σₛ mₛ nₛ(−τ) as Σₛ mₛ n_{conj s}(τ).
4. Step 4: by the CPT theorem, a particle and its antiparticle have the same mass. So each term equals m_{conj s} n_{conj s}(τ).
5. Step 5: conj is an involution, so it permutes the species. Re-indexing the sum by this permutation (`Equiv.sum_comp`) gives Σₛ mₛ nₛ(τ) = ρ(τ).

## Why the hypothesis is needed
The World structure only imposes the second law for τ ≥ 0. It says nothing about entropy before the Bang. Take a world identical to the toy universe except that S(τ) = max(−τ, 0):
- S is constant for τ ≥ 0, so the second law holds.
- S is larger before the Bang: |−1| ≤ |1|, but S(−1) = 1 > 0 = S(1).

Without the mirror, nothing rules out a high-entropy pre-Bang branch, and the Bang need not be an entropy minimum.

```lean
/-- Total rest-mass (gravitating) density at conformal time τ. -/
def massDensity (w : World) (τ : ℝ) : ℝ :=
  ∑ s, w.mass s * w.density s τ

def Result (w : World) : Prop :=
  (∀ τ₁ τ₂ : ℝ, |τ₁| ≤ |τ₂| → w.entropy τ₁ ≤ w.entropy τ₂) ∧
  (∀ τ : ℝ, massDensity w (-τ) = massDensity w τ)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English claims more than Result proves.
  - "The low-entropy initial state is a consequence and not an extra assumption" goes too far. Result only says S(0) ≤ S(τ). It says nothing about the Bang having *low* entropy in absolute terms. The constant-entropy toy model `wSym` satisfies everything.
  - "So it gravitates normally, with no negative-mass antimatter" doesn't follow from Result. Masses are already non-negative through the `mass_nonneg` modelling field, whatever the hypothesis says. Result only proves that mass density is mirror-symmetric.
  - "Antiverse made of antiparticles" is not a consequence either. With conj = id, as in the toy model, nothing is an antiparticle.
- **FROM_WILD:** Result is close to a restatement of the encoded hypothesis.
  - The entropy part comes from the assumed entropy mirror symmetry S(−τ) = S(τ) plus the second law on τ ≥ 0, which is a modelling assumption. That gives "S depends only on |τ| and is monotone in it", a one-line consequence of what was assumed.
  - The mass-density part is the C-clause of the density mirror, combined with the CPT-theorem field `mass_conj` and a re-indexing of the sum over the permutation conj. That is standard mathematics plus a single-particle CPT fact that was already modelled in.
  - The scale-factor clause and the real physics content are never used. The real content is the CPT-symmetric vacuum selected by analytic continuation, and the 4.8×10⁸ GeV right-handed-neutrino dark matter.
  - The "why the hypothesis is needed" counterexample only shows that the hypothesis was assumed. It does not show that anything non-trivial was derived from it.
- **NOVELTY:** Boyle–Finn–Turok (PRL 2018) state outright that "the thermodynamic arrow of time points away from the bang in both directions." Boyle and Turok develop this in "Two-Sheeted Universe, Analyticity and the Arrow of Time" (arXiv:2109.06204). A particle and its CPT image having equal mass is textbook CPT-theorem material.
- **Verdict:** Not worth keeping. It is a tautological repackaging of the symmetry ansatz, the English adds claims that aren't proved, and the content is already in the literature.
- **Searches:** one standard web search: "Boyle Finn Turok CPT-symmetric universe arrow of time entropy increases away from bang both directions".

Sources:
- [arXiv:1803.08928 record (CAS catalogue)](https://katalog.lib.cas.cz/KNAV/EdsRecord/edsarx,edsarx.1803.08928)
- [CITA: CPT symmetric universe](https://www.cita.utoronto.ca/items/cpt-symmetric-universe)
- [PIRSA talk: CPT symmetric universe](https://pirsa.org/18040100)
- [arXiv:2109.06204 – Two-Sheeted Universe, Analyticity and the Arrow of Time](https://www.arxiv.org/abs/2109.06204)
- [ar5iv version of 2109.06204](https://ar5iv.labs.arxiv.org/html/2109.06204)
