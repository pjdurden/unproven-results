# Capturing a Planet Nine black hole needed a non-solar force that braked it

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-11-29
- Status: REJECTED
- Lean: [100-capturing-a-planet-nine-black-hole-needed-a-non-solar-force-try2.lean](100-capturing-a-planet-nine-black-hole-needed-a-non-solar-force-try2.lean)

## Result
Suppose the hypothesis holds. Then the hidden body was braked at some time between the Sun's birth and now by forces other than the Sun's pull. The braking force is the part of its heliocentric acceleration that comes from the known planets, stars and Galaxy and from the other unseen bodies. At that moment this force pointed against the body's velocity, so the power it delivered, ⟪v, P⟫, was strictly negative.

The Sun alone could not have captured the black hole. Under the pure Sun–body attraction −G(M☉+m)x/|x|³, the two-body orbital energy is conserved. Capture means that energy went from positive to negative, so some other force must have taken energy out of the orbit by acting against the motion.

## How it follows from the hypothesis
1. The hypothesis gives a body `j` that was captured. At some time `s ≥ sunBirth` its two-body energy E = |v|²/2 − G(M☉+m_j)/|x| was positive. At a later time `tc ≤ now` it was negative.
2. On [sunBirth, now] the body obeys Newton's law (`bodies_obey`). Its heliocentric acceleration splits exactly into −G(M☉+m_j)·pull(x) + P(t). Here P is the known field plus the direct and indirect pulls of the other unseen bodies (`body_acc`).
3. The body is never at an occupied place, and the Sun's place 0 is occupied, so x(t) ≠ 0. Then E(t) is differentiable and dE/dt = ⟪v, a⟫ + μ⟪x, v⟫/|x|³. The Kepler part cancels the second term, leaving dE/dt = ⟪v, P⟫ (`kepler_energy_deriv`). This step uses the derivatives of |v|² and |x| = √|x|², and the chain rule for 1/|x|.
4. By the mean value theorem on [s, tc] there is a time c with ⟪v(c), P(c)⟫ = (E(tc) − E(s))/(tc − s). The right side is negative because E(tc) < 0 < E(s) and tc > s.

## Why the hypothesis is needed
If no unseen body exists, as in the world `eW` with k = 0, there is no body to have been braked, so Result fails. More generally, the conclusion comes only from the capture clause: a body that has always been bound, or always unbound, need not have felt any opposing non-solar force.

```lean
/-- Non-solar part of the heliocentric acceleration of unseen body `j`: the known field
plus the direct and indirect pulls of the other unseen bodies. -/
def perturb (w : World) (j : Fin w.S.k) (t : ℝ) : E3 :=
  w.S.known t (w.actual.bpos j t) +
    ∑ i ∈ Finset.univ.erase j, (w.S.G * w.S.mass i) •
      (pull (w.actual.bpos i t - w.actual.bpos j t) - pull (w.actual.bpos i t))

/-- At some moment between the Sun's birth and now, the non-solar forces on some unseen body
pointed against its velocity (they removed orbital energy from it). -/
def Result (w : World) : Prop :=
  ∃ j : Fin w.S.k, ∃ t : ℝ, w.S.sunBirth ≤ t ∧ t ≤ w.S.now ∧
    inner ℝ (w.actual.bvel j t) (perturb w j t) < 0
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English says "the hidden body," meaning the body that shapes the outer orbits, was braked. Result only says that *some* unseen body j had ⟪v, P⟫ < 0 at some time in [sunBirth, now]. It does not tie that body to the shaping, black-hole or primordial body. The proof uses the captured j, but the stated Result is weaker than the English, so the English claims more than Result says. The English also argues things Result doesn't state, such as "the Sun alone could not have captured it." That is fine as explanation, but it isn't the Result.
- **FROM_WILD.** Result uses only the `Captured` clause together with the Newtonian modelling assumptions (`bodies_obey`). Under the Sun–body force alone, the two-body Kepler energy is conserved. So E going from positive to negative forces ∫⟪v, P⟫ < 0, and the mean value theorem gives a point where ⟪v, P⟫ < 0. That is a textbook energy-balance fact. The wild parts of the hypothesis are never used: being a black hole, being primordial, having a few Earth masses, and shaping the TNO clustering. You could swap "primordial black hole" for "rock" and the result would be unchanged. The hypothesis is used only in a decorative way. Also, the "Why the hypothesis is needed" section only shows that an empty world (k = 0) fails, which says nothing about the wild content.
- **NOVELTY.** That capture needs a third body or some dissipation to remove orbital energy is standard celestial mechanics. It is stated explicitly in the Planet Nine capture literature: Li & Adams 2016, Parker et al. 2017 ("Was Planet 9 captured in the Sun's natal star-forming region?"), and studies of PBH capture in planetary systems. Search: "capture of Planet Nine requires third body energy loss two-body capture impossible".
- **Verdict:** not worth keeping. It is a trivial consequence of energy conservation, wrapped in a hypothesis it doesn't actually depend on.

Sources:
- [Was Planet 9 captured in the Sun's natal star-forming region? (arXiv:1709.00418)](https://arxiv.org/pdf/1709.00418)
- [Capture of primordial black holes in extrasolar systems (arXiv:2205.09756)](https://arxiv.org/pdf/2205.09756)
- [The Case for an Early Solar Binary Companion (arXiv:2007.10339)](https://arxiv.org/pdf/2007.10339)
- [What if planet 9 has satellites? (arXiv:2301.13471)](https://ar5iv.labs.arxiv.org/html/2301.13471)
- [White Rose eprint slx141](https://eprints.whiterose.ac.uk/122603/1/slx141.pdf)
