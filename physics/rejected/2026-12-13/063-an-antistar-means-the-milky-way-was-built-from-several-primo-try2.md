# An antistar means the Milky Way was built from several primordial domains, or else every star in it is an antistar

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [063-an-antistar-means-the-milky-way-was-built-from-several-primo-try2.lean](063-an-antistar-means-the-milky-way-was-built-from-several-primo-try2.lean)

## Result
Take any World where the Milky Way contains an antistar born in an antimatter domain. Then at least one of these holds:

1. **Several domains.** Two Milky Way sources were born in different primordial baryon-asymmetry domains. The Galaxy's material then straddles a boundary between domains left by baryogenesis.
2. **One antimatter domain.** Every source in the Milky Way is an antistar (negative baryon number). Each one shines in annihilation gamma rays at exactly L_γ = 2 f Ṁ c², set by the rate Ṁ at which it accretes ordinary interstellar matter.

Our Galaxy has ordinary stars, so the second option is ruled out. An antistar therefore forces the Galaxy's progenitor gas to have spanned more than one primordial domain. In other words, the domains left by baryogenesis must be smaller than the material that formed the Galaxy.

## How it follows from the hypothesis
1. The hypothesis gives a source `a` inside the Milky Way whose birth domain `origin a` has η < 0.
2. Split into two cases: either some two Milky Way sources have different birth domains, or they do not. In the first case the first disjunct holds and we are done.
3. In the second case, take any Milky Way source `t`. Comparing it with `a` shows that `origin t = origin a`.
4. So η(origin t) = η(origin a) < 0. The domain's antimatter sign carries over to `t`.
5. Baryon number is conserved (`inherit`), so `t` keeps the sign of its birth domain: baryonNumber t < 0.
6. Since `t` is an antistar, the annihilation law gives gammaLum t = 2 · f · Ṁ_t · c².

Step 4 needs the conjunct η(origin a) < 0, which says an antimatter domain survived. The step that matters is moving the antimatter property from the antistar to its domain and then to every other star born in that domain. Without the domain's sign, nothing could be concluded about any star other than `a`.

## Why the hypothesis is needed
In `plainWorld` there is one ordinary star born in a matter domain (η = 1), and it lies in the Milky Way. With only one source, no two Milky Way sources come from different domains. That star also has baryon number +1, so it is not an antistar. Both disjuncts fail, so the Result is false there. Without the antistar, a galaxy built from a single matter domain is allowed.

```lean
/-- Either the Milky Way's sources come from at least two different primordial domains,
or every Milky Way source is an antistar whose annihilation gamma luminosity is
exactly `2 f Ṁ c²`. -/
def Result (w : World) : Prop :=
  (∃ s t : Fin w.nSrc, w.inMilkyWay s ∧ w.inMilkyWay t ∧ w.origin s ≠ w.origin t) ∨
  (∀ s : Fin w.nSrc, w.inMilkyWay s →
     w.baryonNumber s < 0 ∧
       w.gammaLum s = 2 * w.gammaFrac * w.accretion s * lightSpeed ^ 2)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claims more than Result says. Result is only the disjunction "two Milky Way sources come from different domains, or every Milky Way source is an antistar with L_γ = 2fṀc²". The headline conclusion, that the Galaxy spanned more than one domain and that baryogenesis domains are smaller than the Galaxy's progenitor material, needs an extra premise: an ordinary star in the Milky Way. That premise appears in neither Hypothesis nor Result. Even with it, the model says nothing about domain size, because `origin` is just a label map. "Domains smaller than the Galaxy" is extra content added in the English. Also, "exactly L_γ = 2fṀc²" is presented as a finding, but it is the `annihilation` field of `World` restated.
- **FROM_WILD.** The proof is a case split on "all Milky Way origins equal or not". If they are not, disjunct 1 holds and the antistar is never used. If they are, every source shares a's domain, and `inherit` plus `annihilation`, both modelling axioms, give disjunct 2. The wild content is used once, as a witness, to say "the shared domain has η < 0". Without the case split, the result says "if all stars share a's domain then they share its sign". That is the sign-inheritance assumption built into the structure, not a consequence of antistars existing. The disjunct-1 case also makes the statement trivial whenever there are two Milky Way sources with different labels, which the model allows freely. The `plainWorld` counterexample works only because a one-star world exists; that shows the hypothesis is needed for the logic, not that it adds physical content. This is a tautological split plus axioms, so NO.
- **NOVELTY.** That antistars need antimatter domains from inhomogeneous (e.g. Affleck–Dine) baryogenesis, and that they shine through surface annihilation of accreted matter, is standard in the Dolgov literature. Bambi & Dolgov model the accretion-annihilation luminosity explicitly. The domain-sign inheritance is the premise of that whole line of work. No new physics here.
- **Searches:** I ran one search: "antistars Milky Way antimatter domains inhomogeneous baryogenesis Dolgov Blinnikov annihilation gamma luminosity accretion".
- **Verdict:** Don't keep it. The Result follows from a case split and the modelling axioms, and the English overclaims.

Sources:
- [Bambi & Dolgov, Antimatter in the Milky Way (astro-ph/0702350)](https://ar5iv.arxiv.org/html/astro-ph/0702350)
- [Dolgov, Antimatter in the Milky Way (2112.15255)](https://arxiv.org/pdf/2112.15255)
- [Dolgov, Antistars in the Galaxy (2201.04529)](https://arxiv.org/pdf/2201.04529)
- [Dolgov, Anti-stars in the Milky Way and PBH (2205.14644)](https://arxiv.org/pdf/2205.14644.pdf)
- [Antimatter and antistars in the universe and in the Galaxy (1409.5736)](https://arxiv.org/pdf/1409.5736)
- [Antihelium flux signature for antimatter globular cluster (astro-ph/9807027)](https://arxiv.org/pdf/astro-ph/9807027)
