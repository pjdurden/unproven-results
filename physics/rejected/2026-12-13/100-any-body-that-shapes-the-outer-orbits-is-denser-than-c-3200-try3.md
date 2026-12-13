# Any body that shapes the outer orbits is denser than c⁶/(3200 G³ M⊕²)

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [100-any-body-that-shapes-the-outer-orbits-is-denser-than-c-3200-try3.lean](100-any-body-that-shapes-the-outer-orbits-is-denser-than-c-3200-try3.lean)

## Result

Suppose the hypothesis holds in a World. Then some unseen body shapes the distant orbits. Every unseen body that shapes them satisfies

  mass / radius³ ≥ c⁶ / (3200 · G³ · M⊕²).

In SI units the right side is about 2×10²⁸ kg/m³. The matching mean density, 3m/(4πr³), is about 5×10²⁷ kg/m³. That is about 10¹⁰ times nuclear density. So whatever does the sculpting beyond Neptune cannot be any ordinary or even degenerate object. The bound covers every shaping body, not just the one the hypothesis names. It needs no separate assumption about which body that is.

## How it follows from the hypothesis

1. The hypothesis gives a body j that shapes the orbits, so the existence part holds. Uniqueness (`∀ i, Shapes w i → i = j`) means any shaping body i is j. So the bound only has to be proved for j.
2. The black-hole clause gives 0 < r ≤ 2Gm/c². Multiplying by c² gives r c² ≤ 2Gm, and cubing gives c⁶ r³ = (r c²)³ ≤ (2Gm)³ = 8G³m³.
3. The few-Earth-masses clause gives 0 < m ≤ 20 M⊕, so m² ≤ 400 M⊕². Multiplying by 8G³m ≥ 0 gives 8G³m³ ≤ 3200 G³ M⊕² m.
4. Chaining these gives c⁶ r³ ≤ 3200 G³ M⊕² m. Cross-multiplying (all quantities are positive) gives c⁶/(3200 G³ M⊕²) ≤ m/r³.

The black-hole clause supplies a lower bound on m/r³ that grows like 1/m². The mass ceiling turns that into a bound that does not depend on the body at all.

## Why the hypothesis is needed

The `needs` world reuses the witness Solar System from the frozen file, with one change: the body's radius is 10 instead of 6/53. The same body still shapes the orbits and is still the only one that does. It is still primordial, still has a few Earth masses, and is still captured beyond Neptune. Only `IsBlackHole` fails, since 10 > 2Gm/c² = 12/53. In that world m/r³ = (6/53)/1000 ≈ 1.1×10⁻⁴. That is below c⁶/(3200 G³ M⊕²) = 2809/115200 ≈ 0.024, so the Result fails. The bound therefore comes from the black-hole content, not from the dynamics, capture or uniqueness alone.

```lean
/-- Every body shaping the outer orbits exists and has mass over radius cubed at least
`c^6 / (3200 G^3 M_earth^2)`. -/
def Result (w : World) : Prop :=
  (∃ j, Shapes w j) ∧ ∀ j, Shapes w j →
    w.S.c ^ 6 / (3200 * w.S.G ^ 3 * w.S.earthMass ^ 2) ≤ w.S.mass j / w.S.radius j ^ 3
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The headline says the body is "denser than c⁶/(3200 G³ M⊕²)". The Result only gives a non-strict bound, `≤`, on mass/radius³, which is not density. The English text admits mean density is a different quantity, smaller by a factor of 3/(4π). The claim also goes beyond the Result: "cannot be any ordinary or even degenerate object" and "about 10¹⁰ times nuclear density" are physical readings the Lean statement does not contain. The SI numbers do check out: about 2.2×10²⁸ kg/m³ for m/r³ and about 5×10²⁷ kg/m³ for mean density. The existence conjunct matches the English. The "needs" world described in the English is not part of the checked Result, so it carries no weight here.
- **FROM_WILD.** This is a restatement, not a consequence. The hypothesis says the shaping body satisfies r ≤ 2Gm/c² (`IsBlackHole`) and m ≤ 20 M⊕ (`FewEarthMasses`). Cubing the first and using the second to bound m² gives the inequality with one line of algebra. Uniqueness does the rest: it turns "every shaping body" into "the one body j". None of the content that makes the hypothesis wild is used: not the dynamics, not the clustering or counterfactual, not capture, not the primordial origin. The Result is the definition of a black hole of at most 20 Earth masses, with an exponent applied. It is not a prediction that follows from the hypothesis.
- **NOVELTY.** That an Earth-mass black hole has a centimetre-scale Schwarzschild radius, and so a density of about 10²⁸ kg/m³, is textbook physics. It is also stated in the source paper and its press coverage: about 5 Earth masses gives r ≈ 4–5 cm, "grapefruit/orange size". The "density" figure follows directly from that.
- **Verdict:** not worth keeping.

Searches: "Planet Nine primordial black hole 5 Earth masses Schwarzschild radius size grapefruit density".

Sources:
- [Scholtz & Unwin, PRL 125, 051103](https://ui.adsabs.harvard.edu/abs/2020PhRvL.125e1103S)
- [arXiv:1909.11090](https://arxiv.org/abs/1909.11090v1)
- [Space.com: grapefruit-size black hole](https://www.space.com/planet-nine-ancient-black-hole-theory.html)
- [PBS NOVA](https://www.pbs.org/wgbh/nova/article/planet-nine-primordial-black-hole)
- [Discover: size of a baseball](https://www.discovermagazine.com/planet-nine-might-be-a-black-hole-the-size-of-a-baseball-40160)
