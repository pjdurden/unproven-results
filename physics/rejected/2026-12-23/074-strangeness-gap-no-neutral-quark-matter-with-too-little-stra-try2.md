# Strangeness gap: no neutral quark matter with too little strangeness reaches iron

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [074-strangeness-gap-no-neutral-quark-matter-with-too-little-stra-try2.lean](074-strangeness-gap-no-neutral-quark-matter-with-too-little-stra-try2.lean)

## Result
Assume strange quark matter is the true ground state. Then there is a fixed amount of strangeness ε > 0 per baryon with two properties:

- Some electrically neutral bulk quark matter composition with exactly ε strange quarks per baryon has energy per baryon at or below that of ⁵⁶Fe.
- Every neutral composition at or below ⁵⁶Fe has at least ε strange quarks per baryon.

So there is a finite strangeness threshold. Matter carrying only a trace of strangeness, less than ε strange quarks per baryon, can never beat iron. Ordinary matter therefore cannot reach the ground state by adding strangeness a little at a time. To get under iron it has to pick up a macroscopic fraction of strange quarks per baryon, and each one needs a weak flavour change. This is the gap behind the long lifetime of ordinary matter in the Bodmer–Witten picture.

## How it follows from the hypothesis
1. The set N of neutral compositions (yu, yd, ys, ye) is compact. It is cut out by non-strict inequalities and linear equations, so it is closed. It sits inside the box [0,3]⁴, because each quark fraction is non-negative and they sum to 3, and ye ≤ 2.
2. Let S be the part of N where quarkE ≤ E(⁵⁶Fe). S is closed because quarkE is continuous, so S is compact.
3. The hypothesis supplies a neutral composition strictly below iron, so S is nonempty.
4. The strangeness coordinate ys is continuous. By the extreme value theorem it attains a minimum ε on S, at some point x.
5. ε > 0. If ε were 0, x would be a neutral two-flavour composition, and the background premise `ud_unstable` puts that strictly above iron. That contradicts x being in S.
6. So x is a neutral composition with strangeness exactly ε at or below iron, and every point of S has ys ≥ ε.

## Why the hypothesis is needed
In the `notAlways` world, quark matter sits at 940 MeV everywhere, above iron's 930 MeV. No neutral composition reaches iron, so the first half of the Result fails. Steps 1, 2, 4 and 5 hold in every World. The hypothesis is the only source of a point in S, and without such a point there is no minimum-strangeness state at all. The minimising clause of the hypothesis adds no extra assumption here: N is compact, so a minimiser of quarkE always exists. The real content is that the minimum is below iron.

```lean
/-- Strangeness gap: some neutral composition with strangeness exactly `ε > 0` per baryon is
at or below ⁵⁶Fe, and every neutral composition at or below ⁵⁶Fe has at least `ε` strange
quarks per baryon. -/
def Result (w : World) : Prop :=
  ∃ ε > 0,
    (∃ yu yd ye, Neutral yu yd ε ye ∧ w.quarkE yu yd ε ye ≤ w.nucE 26 56) ∧
    ∀ yu yd ys ye, Neutral yu yd ys ye → w.quarkE yu yd ys ye ≤ w.nucE 26 56 → ε ≤ ys
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The two bullet points in the English do match `Result`. The surrounding prose claims more than that. `Result` gives some ε > 0 and says nothing about its size. ε could be 10⁻¹⁰ per baryon. Even so, the English says ordinary matter "has to pick up a macroscopic fraction of strange quarks per baryon" and calls this "the gap behind the long lifetime of ordinary matter." Neither statement follows. The long lifetime in Bodmer–Witten comes from needing many simultaneous weak conversions at finite A, which involves surface and Coulomb terms and the size of the strangeness jump. This bulk, continuity-only model has none of those. A threshold that can be as small as you like does not explain metastability.
- **From the wild part.** The hypothesis does one thing in the proof: it shows that the set {neutral, quarkE ≤ E_Fe} is nonempty. The gap ε > 0 comes entirely from modelling assumptions and standard maths: the neutral set is compact, `quarkE` is continuous, the extreme value theorem applies, and `ud_unstable` puts two-flavour matter strictly above iron. The first clause of `Result` is a weaker version of the hypothesis ("some neutral point below iron" becomes "at or below iron"). The second clause is a closed-set argument that holds in every World. The minimising clause of the hypothesis is never used, as the authors admit. So `Result` is roughly "Hypothesis without its minimiser clause" plus a topology fact. That is a restatement plus decoration, not a consequence that depends on the wild content.
- **Novelty.** It has long been standard that two-flavour quark matter is unstable and that stability needs a substantial strange fraction, roughly n_s ≈ n_u ≈ n_d (Farhi & Jaffe 1984). The bare statement "the minimum strangeness is > 0" is a topological triviality on top of that. My search found no paper stating the abstract ε-gap in this form, but its physical content is textbook, so I'm marking it KNOWN. Examples:
  - Farhi–Jaffe stability window discussion: https://lss.fnal.gov/archive/1991/conf/Conf-91-349-A.pdf
  - Stability with respect to ⁵⁶Fe depends strongly on model parameters: https://arxiv.org/pdf/hep-ph/9810529v1
  - An NJL-type study reports a stable region in strange fraction: https://arxiv.org/pdf/hep-ph/0402234
  - Charge and stability of strange quark matter at finite temperature: https://arxiv.org/pdf/nucl-th/0203007
  - Fermilab report on strange matter: https://lss.fnal.gov/archive/1988/pub/Pub-88-058-A.pdf
- **Verdict.** Not worth keeping. It is a compactness lemma presented as physics, and the English adds a "macroscopic gap / lifetime" claim that the Lean statement doesn't support.
