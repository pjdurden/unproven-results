# Strange-matter ground state stays below every nucleus after absorbing a fixed fraction of any ordinary matter

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [074-strange-matter-ground-state-stays-below-every-nucleus-after-try2.lean](074-strange-matter-ground-state-stays-below-every-nucleus-after-try2.lean)

## Result
Assume the hypothesis. Then there is a neutral quark-matter composition (yu, yd, ys, ye) with ys > 0 and a fraction δ > 0 with the following property.

Take a fraction t of the baryons, with 0 ≤ t ≤ δ, and replace them with ordinary nucleon matter of any proton fraction x in [0, 1]. Do this with flavour conserved, so strong interactions only. The resulting composition is

((1-t) yu + t(1+x), (1-t) yd + t(2-x), (1-t) ys, (1-t) ye + t x).

This composition is:
- still electrically neutral bulk quark matter,
- still strange,
- strictly lower in energy per baryon than every nucleus that exists.

The fraction δ is the same for every x. Every atom (Z, A) has x = Z/A, and any mixture of atoms has an x in [0, 1]. So one δ works for every kind of ordinary matter at once. In physical terms, a lump of this strange matter can take in a finite fraction of ordinary matter of any composition, through flavour-preserving deconfinement alone, and still be more bound than ⁵⁶Fe.

## How it follows from the hypothesis
1. By `metastable`, the hypothesis gives a neutral composition g with ys > 0 whose energy is below every bound nucleus. In particular it is below ⁵⁶Fe.
2. Define F(t, x) as the energy per baryon of the mixed composition above. It is continuous on ℝ × ℝ because `quarkE` is continuous and the mixing map is polynomial.
3. The set U = {(t, x) : F(t, x) < E(⁵⁶Fe)} is open.
4. The segment K = {0} × [0, 1] is compact. It lies inside U, because F(0, x) is the energy of g for every x, and that is below iron by step 1.
5. A compact set inside an open set has a uniform thickening that still lies inside the open set. This gives δ₀ > 0 with thickening(δ₀, K) ⊆ U.
6. Set δ = min(δ₀/2, 1/2). If 0 ≤ t ≤ δ and x ∈ [0, 1], then (t, x) is at distance t < δ₀ from (0, x) ∈ K. So F(t, x) < E(⁵⁶Fe).
7. Neutrality is preserved: neutral compositions form a convex set, and ordinary nucleon matter with proton fraction x is neutral. Strangeness is preserved because (1-t) ys > 0 when t ≤ 1/2.
8. ⁵⁶Fe is the lowest nucleus (`fe_min`), so F(t, x) is below every bound nucleus.

## Why the hypothesis is needed
Without the hypothesis, nothing forces any neutral quark matter below iron. In the world where every quark composition costs 940 MeV and every nucleus costs 930 MeV, all the World axioms hold. But already at t = 0 the composition is above ⁵⁶Fe, so Result fails there. The hypothesis is what supplies the strange point below iron (step 1). Compactness then turns that single point into a uniform, finite absorption margin that covers all ordinary matter.

```lean
/-- A strange neutral composition that, after flavour-preserving absorption of any fraction
`t ≤ δ` of ordinary nucleon matter of any proton fraction `x ∈ [0,1]`, remains neutral,
strange, and strictly below every bound nucleus in energy per baryon. -/
def Result (w : World) : Prop :=
  ∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ t x : ℝ, 0 ≤ t → t ≤ δ → 0 ≤ x → x ≤ 1 →
      Neutral ((1 - t) * yu + t * (1 + x)) ((1 - t) * yd + t * (2 - x))
        ((1 - t) * ys) ((1 - t) * ye + t * x) ∧
      0 < (1 - t) * ys ∧
      ∀ Z A, w.bound Z A →
        w.quarkE ((1 - t) * yu + t * (1 + x)) ((1 - t) * yd + t * (2 - x))
          ((1 - t) * ys) ((1 - t) * ye + t * x) < w.nucE Z A
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The body of the English text mostly matches `Result`. The title and the physical reading overclaim, though. The title says the "strange-matter ground state" stays below every nucleus, and the text talks about "a lump of this strange matter". `Result` only says some neutral strange composition (yu, yd, ys, ye) exists. It does not say that composition is the energy minimiser or ground state, because the minimisation clause is dropped in `metastable` and never reused. The "lump … can take in" wording also suggests a dynamical process: absorption, deconfinement and the energy budget of conversion. `Result` is only a static claim that an energy function at mixed compositions sits below a threshold. It says nothing about whether absorption actually happens, about Coulomb barriers, or about the energy released. A hostile referee would not accept the title as stated.
- **FROM_WILD.** The wild content does only one job here: it supplies one neutral point with energy strictly below ⁵⁶Fe. Its strangeness (ys > 0) comes from the modelling axiom `ud_unstable`, not from the hypothesis. Everything else comes from the modelling assumptions plus basic topology. `quarkE_cont` is assumed, so the set where energy is below iron is open. At t = 0 the mixed composition does not depend on x, so the segment {0}×[0,1] lies inside that open set. A compact set inside an open set has a uniform margin, which gives δ. Neutrality survives because neutral compositions form a convex set, and `fe_min` extends the bound to every nucleus. So the result is "a strict inequality survives a small continuous perturbation", applied to the hypothesis's witness. That is a trivial, instantiated use of the hypothesis. The uniformity in x adds nothing physical, since x ranges over a compact set and the base point does not depend on x. No physics is derived. The size of δ is not estimated and is not tied to any physical scale, such as the bag constant or the strange quark mass.
- **NOVELTY.** The physical content is the standard Witten (1984) / Farhi–Jaffe (1984) picture: if strange quark matter is absolutely stable, a strangelet absorbs nucleons, mainly neutrons because of the Coulomb barrier against protons, and stays bound. This is the strangelet-seeding route by which a neutron star converts to a strange star, and it is textbook material. The real literature is stronger than this result: it includes the equilibration of strangeness after absorption, which this result explicitly excludes. The formal result is weaker than the known physics and adds nothing to it.
- **Search:** "strangelet absorbs nucleons remains stable strange matter conversion neutron star Farhi Jaffe 1984 absorption ordinary matter".
- **URLs:** [arXiv nucl-ex/0402015](https://arxiv.org/pdf/nucl-ex/0402015), [arXiv astro-ph/0701734](https://arxiv.org/pdf/astro-ph/0701734), [arXiv astro-ph/0403503](https://arxiv.org/pdf/astro-ph/0403503), [arXiv astro-ph/9804091](https://arxiv.org/pdf/astro-ph/9804091), [arXiv 1908.02501](https://arxiv.org/abs/1908.02501v2), [NASA NTRS 19920002727](https://ntrs.nasa.gov/api/citations/19920002727/downloads/19920002727.pdf)
- **Verdict:** not worth keeping.
