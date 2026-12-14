# Every nucleus has a strange bulk quark-matter twin of exactly equal energy, and matter at or below iron needs a fixed minimum strangeness

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [074-every-nucleus-has-a-strange-bulk-quark-matter-twin-of-exactl-try3.lean](074-every-nucleus-has-a-strange-bulk-quark-matter-twin-of-exactl-try3.lean)

## Result
Assume the hypothesis holds. Then there is a strangeness threshold s > 0 with two properties.

1. **Strangeness floor.** Every neutral bulk quark-matter composition whose energy per baryon is at or below that of ⁵⁶Fe has at least s strange quarks per baryon. A trace of strangeness is not enough: matter with only a little strangeness cannot reach the iron energy.
2. **Degenerate twins.** Every bound nucleus (Z, A), ⁵⁶Fe included, has a neutral strange quark-matter composition (ys > 0) whose energy per baryon equals that nucleus's energy per baryon exactly. Weak conversion of the atom's own flavour content toward the strange ground state passes through this level crossing.

## How it follows from the hypothesis
1. Neutral compositions with energy at or below ⁵⁶Fe form a set K. K is cut out by finitely many non-strict inequalities and equations in continuous functions, so it is closed (`strangeSet_closed`).
2. Neutrality forces yu, yd, ys ∈ [0,3] and ye ∈ [0,2], so K lies in a box [0,3]⁴. A closed subset of a compact box is compact (`strangeSet_compact`).
3. The hypothesis gives a neutral point below iron, so K is nonempty. The continuous map p ↦ ys therefore reaches a minimum value c on K.
4. If c = 0, the minimiser would be neutral two-flavour matter at or below iron, which contradicts `ud_unstable`. So c > 0. Taking s = c gives the floor (`floor`).
5. For a bound nucleus, follow the straight path from its atomic flavour content to the strange point supplied by the hypothesis (through `metastable`). Every point on the path is neutral, because neutral compositions form a convex set (`seg_neutral`).
6. Energy is continuous along the path (`seg_cont`). At the start it is above nucE Z A (`atom_stable`). At the end it is below nucE Z A, because the hypothesis puts the end point below ⁵⁶Fe and `fe_min` puts ⁵⁶Fe at or below every nucleus. By the intermediate value theorem the energy equals nucE Z A at some τ ∈ (0,1]. τ = 0 is ruled out because the energy there is strictly above nucE Z A (`seg_ivt`).
7. The strangeness at that point is τ·ys_ground > 0, which gives the twin (`main`).

## Why the hypothesis is needed
Without it, nothing has to reach down to nuclear energies. In the world where every quark-matter composition has 940 MeV per baryon and every nucleus has 930 MeV, no quark composition is degenerate with ⁵⁶Fe, so the twin statement fails (`needs`). The twin comes entirely from the wild claim: a strange composition below iron is what makes the energy curve cross every nuclear level. The floor holds trivially (vacuously) when nothing is below iron. It only carries physical content once the hypothesis makes K nonempty.

```lean
/-- There is a strangeness threshold `s > 0` with two properties. Every neutral bulk quark
composition at or below the ⁵⁶Fe energy has at least `s` strange quarks per baryon. Every
bound nucleus has a neutral strange quark composition of exactly the same energy per baryon. -/
def Result (w : World) : Prop :=
  ∃ s : ℝ, 0 < s ∧
    (∀ yu yd ys ye, Neutral yu yd ys ye → w.quarkE yu yd ys ye ≤ w.nucE 26 56 → s ≤ ys) ∧
    (∀ Z A, w.bound Z A → ∃ yu yd ys ye, Neutral yu yd ys ye ∧ 0 < ys ∧
      w.quarkE yu yd ys ye = w.nucE Z A)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The two numbered claims match `Result`: one fixed s > 0 is a lower bound on ys for every neutral composition at or below the ⁵⁶Fe energy, and every bound nucleus has a neutral composition with ys > 0 at exactly its energy. But the English says more than the formal result does. "Weak conversion of the atom's own flavour content toward the strange ground state passes through this level crossing" is a dynamical claim. `Result` only says that some point of equal energy exists. It says nothing about the conversion path or about weak processes. Calling it a "twin" also makes it sound physically meaningful when it is only a matching number. Because the English claims more than the result, I answer NO.
- **FROM_WILD.** The hypothesis does almost no work. Its only role is to supply one neutral point below iron, and generic mathematics does the rest.
  - The degenerate "twin" is the intermediate value theorem applied to the continuity assumption `quarkE_cont`. Neutral compositions form a convex set. The modelling assumption `atom_stable` puts the start of the path above nucE Z A, and the hypothesis puts the end below it.
  - The floor is compactness of a closed, bounded set plus the modelling assumption `ud_unstable`. `ud_unstable` alone already forces ys > 0 for any point below iron, and the main theorem `metastable` already proves that.
  - Exact equality of energies is not physics. It comes from assuming a continuous energy over a convex composition space: any continuous function with one value above a level and one below crosses that level. The result has no content about strange matter beyond "the hypothesis gives one point below iron." It is a restatement plus topology, not a consequence that rests on the wild claim.
- **NOVELTY.** That stability below 930 MeV needs a finite strangeness fraction is standard. Since Farhi & Jaffe (1984), E/A has been plotted against strangeness fraction, and two-flavour matter is known to lie above iron while three-flavour matter sits about 100 MeV lower (astro-ph/0407155). Bag-model studies minimise E/A over the strangeness fraction directly (hep-ph/9701335). The "twin" part appears nowhere as a stated result, but it is a trivial IVT corollary, not a new finding.
- **Searches.** One web search: strange quark matter energy per baryon as a function of strangeness fraction, minimum strangeness, iron 930 MeV.
  - [Strange Quark Matter and Compact Stars (astro-ph/0407155)](https://arxiv.org/pdf/astro-ph/0407155)
  - [Strange quark matter with effective quark masses (hep-ph/9701335)](https://arxiv.org/pdf/hep-ph/9701335)
  - [Strangeness in Neutron Stars (astro-ph/0604422)](https://arxiv.org/pdf/astro-ph/0604422)
  - [NJL-model analysis of dense quark matter (hep-ph/0402234)](https://arxiv.org/pdf/hep-ph/0402234)
  - [Fermilab Conf-91-349-A](https://lss.fnal.gov/archive/1991/conf/Conf-91-349-A.pdf)
- **Verdict.** Not worth keeping. The result is a continuity/IVT artifact presented as physics.
