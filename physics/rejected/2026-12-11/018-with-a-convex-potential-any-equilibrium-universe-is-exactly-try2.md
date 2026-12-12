# With a convex potential, any equilibrium universe is exactly Minkowski

- Hypothesis: #18 Stable dark energy is forbidden ([file](../../hypotheses/018-stable-dark-energy-is-forbidden.md), [Lean](../../formal/H018.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [018-with-a-convex-potential-any-equilibrium-universe-is-exactly-try2.lean](018-with-a-convex-potential-any-equilibrium-universe-is-exactly-try2.lean)

## Result
Take any World whose scalar potential V is convex on field space, and suppose its cosmological solution is an equilibrium: the fields stay frozen at one point for all time. Then the Hubble rate is zero at every time and the vacuum energy at that point is exactly zero. A frozen-field universe can therefore never expand, accelerating or not, and can never sit on positive vacuum energy. Without the hypothesis this fails. A constant positive potential with frozen fields gives eternal de Sitter expansion with H = 1.

## How it follows from the hypothesis
1. **The equation of motion forces a critical point.** If φ(t) = φ(0) for all t, every component t ↦ φᵢ(t) is constant, so its first and second derivatives are zero. The Klein–Gordon equation then reduces to ∂ᵢV(φ(0)) = 0 for every i (`static_crit`).
2. **The whole derivative vanishes.** Write any vector v as Σ vᵢ eᵢ. By linearity, the Fréchet derivative of V at p = φ(0) is the zero map (inside `convex_crit_min`).
3. **One-dimensional convexity lemma.** Let g be a real function with g′(0) = 0 and g(s) ≤ (1−s)g(0) + s g(1) on (0,1]. Then g(0) ≤ g(1). Suppose instead that g(1) < g(0). The convexity bound gives g(s) − g(0) ≤ −s(g(0) − g(1)). The little-o bound from g′(0) = 0 gives g(s) − g(0) ≥ −s(g(0) − g(1))/2 for small s > 0. These two bounds contradict each other (`convex_line_min`).
4. **The critical point is a global minimum.** For any q, apply step 3 to g(s) = V(p + s(q−p)). The chain rule and step 2 give g′(0) = 0, and convexity of V gives the chord bound. So V(p) ≤ V(q) for all q (`convex_crit_min`).
5. **Apply the hypothesis.** A global minimum is a local minimum. The hypothesis forbids a local minimum with positive energy, so V(φ(0)) ≤ 0.
6. **Use the Friedmann constraint.** The kinetic term is zero, so 3 Mpl² H(t)² = V(φ(0)) ≤ 0. Since Mpl > 0, H(t)² ≤ 0, so H(t) = 0. Then V(φ(t)) = V(φ(0)) = 3 Mpl² · 0 = 0.

## Why the hypothesis is needed
Take the World with n = 0, V ≡ 3, φ ≡ 0, H ≡ 1 and Mpl = 1. It satisfies Klein–Gordon trivially, and Friedmann holds as 3 = 0 + 3. V is constant, so it is convex, and the trajectory is frozen. But H(0) = 1 ≠ 0, so Result fails. This World breaks the hypothesis, because its frozen point is a local minimum with V = 3 > 0.

```lean
/-- In a world whose potential is convex, any equilibrium (frozen-field) cosmological
solution is exactly Minkowski: the Hubble rate vanishes and the vacuum energy is zero. -/
def Result (w : World) : Prop :=
  ConvexOn ℝ Set.univ w.V →
    (∀ t, w.φ t = w.φ 0) →
    ∀ t, w.H t = 0 ∧ w.V (w.φ t) = 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English says what Result says. If V is convex and the fields stay frozen, then H(t) = 0 and V(φ(t)) = 0 for every t. One sentence goes a bit far: "A frozen-field universe can therefore never expand." Read in context it is still conditioned on convexity, so I accept the match. The title correctly says "with a convex potential".
- **FROM_WILD:** The hypothesis is only used in a direct, instantiated way. Strip out the textbook parts and the argument is short:
  - Frozen fields plus the Klein–Gordon equation give a critical point. That is a modelling assumption.
  - A convex function's critical point is a global minimum. That is standard maths.
  - The Friedmann constraint forces V ≥ 0 at a static point, since 3Mpl²H² ≥ 0. That is also a modelling assumption.
  - The only thing the hypothesis adds is "this minimum does not have V > 0". The hypothesis says exactly that.
  
  So Result is the hypothesis applied to one point: "no dS minimum" becomes "no static dS solution sitting at a minimum". Convexity is only there so that the frozen point counts as a minimum. Without it, a frozen field at a positive-energy saddle or maximum would not be ruled out, because the Lean hypothesis forbids only minima. The weakest part of the conjecture is excluding metastable dS in real string compactifications, and the proof never touches it. It is never tested against the DESI evolving-dark-energy evidence either. The "why the hypothesis is needed" example (V ≡ 3) just shows a world that breaks the hypothesis directly. That makes the hypothesis decorative, not load-bearing in any interesting way.
- **NOVELTY:** Known. Andriot, arXiv:1806.10999, states that the dS swampland criterion implies V ≤ 0 at any extremum. That means only Minkowski or AdS maximally symmetric solutions are allowed. The Result here is weaker still, because it covers minima only, and it adds a standard convexity lemma. Convexity and dS-conjecture questions are also discussed in arXiv:1901.08137. One search (swampland dS conjecture + convex potential + critical point + static/Minkowski) found no new content.
- **Verdict:** Not worth keeping. It restates the hypothesis at a single point, padded with textbook convex analysis and Friedmann bookkeeping.

Sources:
- [On the de Sitter swampland criterion (1806.10999)](https://arxiv.org/pdf/1806.10999)
- [A brief remark on convexity of effective potentials and de Sitter Swampland conjectures (1901.08137)](https://arxiv.org/pdf/1901.08137)
- [Distance and de Sitter Conjectures on the Swampland (1810.05506)](https://arxiv.org/pdf/1810.05506)
- [Racetrack Potentials and the de Sitter Swampland Conjectures (1811.05463)](https://arxiv.org/pdf/1811.05463)
