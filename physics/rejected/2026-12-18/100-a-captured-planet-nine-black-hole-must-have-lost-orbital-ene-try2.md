# A captured Planet Nine black hole must have lost orbital energy to forces other than the Sun

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [100-a-captured-planet-nine-black-hole-must-have-lost-orbital-ene-try2.lean](100-a-captured-planet-nine-black-hole-must-have-lost-orbital-ene-try2.lean)

## Result
Suppose the body shaping the distant orbits was captured. Then at some moment between the Sun's birth and now, the forces on it other than its Kepler attraction to the Sun did strictly negative work on it.

Those other forces are the known field (planets, stars, Galaxy) plus the pulls of the other unseen bodies, both direct and indirect. Call their sum the perturbing acceleration P. The Kepler attraction uses μ = G(M_sun + m). "Negative work" means the instantaneous power v·P was below zero at some time t with sunBirth < t < now.

So the Sun alone cannot capture a primordial black hole. There had to be a moment when a third agent was actively draining its heliocentric orbital energy.

## How it follows from the hypothesis
1. **Split the acceleration (`acc_split`).** Newton's law for body j (`BodiesObey`) gives a heliocentric acceleration of the form −G(M_sun + m)·x/|x|³ + P(t). The indirect term −G m x/|x|³ combines with the solar term into the two-body Kepler term.
2. **The body never sits at the Sun.** The Sun's place is always occupied and the body never is, so |x(t)| > 0 on [sunBirth, now]. This makes E = |v|²/2 − μ/|x| differentiable.
3. **The energy changes only through P (`energy_hasDeriv`).** We have d|v|²/dt = 2 v·a, and 1/|x| is differentiated by writing |x| = √(|x|²). The Kepler parts cancel exactly, leaving dE/dt = v·P.
4. **Capture gives a sign change.** `Captured` provides times sunBirth ≤ s < tc ≤ now with E(s) > 0 and E(tc) < 0.
5. **Mean value theorem.** E is continuous on [s, tc] and differentiable inside, so some c in (s, tc) has v·P = (E(tc) − E(s)) / (tc − s) < 0. Also c lies in (sunBirth, now).
6. **Conclusion.** The body that does this is the one that shapes the outer orbits (`Shapes`), so `Result` holds.

## Why the hypothesis is needed
`Result` claims that a body shaping the outer orbits exists, and that it was decelerated at some time by non-solar forces. In a Solar System with no unseen bodies, the first part already fails (`needs`).

The capture clause is what forces the energy loss. A body that stays forever on an unperturbed bound orbit keeps its Kepler energy constant, so it never has v·P < 0. The negative work therefore comes from the claim that the black hole arrived unbound and was then captured.

```lean
/-- Acceleration of unseen body `j` beyond its two-body Kepler pull toward the Sun:
the known field plus the direct and indirect pulls of the other unseen bodies. -/
def Setting.pert (S : Setting) (h : History S.k S.n) (j : Fin S.k) (t : ℝ) : E3 :=
  S.known t (h.bpos j t) +
    ∑ i ∈ Finset.univ.erase j,
      (S.G * S.mass i) • (pull (h.bpos i t - h.bpos j t) - pull (h.bpos i t))

/-- Some body shapes the outer orbits, and at some moment between the Sun's birth and now
the non-solar forces on it did strictly negative work (drained its Kepler energy). -/
def Result (w : World) : Prop :=
  ∃ j, Shapes w j ∧ ∃ t ∈ Set.Ioo w.S.sunBirth w.S.now,
    inner ℝ (w.actual.bvel j t) (w.S.pert w.actual j t) < 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** `Result` says that some body j shapes the outer orbits, and that at some time t in (sunBirth, now), v_j·P_j < 0. Here P_j is the known field plus the direct and indirect pulls of the other unseen bodies. The English says the same. Two things in the English go slightly beyond the formal statement, but neither adds a theorem-level claim:
  - It says "the body" where `Result` says "some body". Uniqueness is in the hypothesis, not in `Result`.
  - The line "the Sun alone cannot capture a primordial black hole" is interpretation.
- **FROM_WILD.** The wild part plays no role:
  - The proof uses only `Shapes`, which is passed through unchanged, and `Captured`.
  - It never uses `IsBlackHole`, `IsPrimordial`, `FewEarthMasses` or uniqueness. The same result holds for any captured body of any mass or nature: a rock, an ordinary planet, a brown dwarf.
  - The content is a textbook fact. In the two-body problem the Kepler energy with μ = G(M+m) is conserved, so dE/dt = v·P. Going from E > 0 to E < 0 then forces v·P < 0 at some moment, by the mean value theorem. "Gravitational capture is impossible in the pure two-body problem; a third body or dissipation is needed" is classical celestial mechanics.
  - The "captured" premise is only a sign change in E, so the conclusion is a restatement of that premise plus energy conservation. Nothing in it is specific to primordial black holes or Planet Nine. It also says nothing about how large the drain was or what caused it, so physically it has no content.
- **NOVELTY.** The principle is standard. The PBH-capture paper below states it explicitly: pure two-body PBH–star gravity cannot produce permanent capture, and three-body or dissipative routes are required. The Jacobi-capture and chaotic few-body literature says the same. Planet Nine capture scenarios assume encounters in the birth cluster for exactly this reason. Searched for "Planet Nine capture requires third body energy dissipation two-body capture impossible".
- **Verdict.** Not worth keeping. It is a trivial corollary of energy conservation, and it is independent of the hypothesis.

Sources:
- [The Life and Death of Stars That Capture Primordial Black Holes (arXiv:2606.02700)](https://arxiv.org/pdf/2606.02700)
- [Jacobi capture / dissipation of orbital energy (arXiv:1007.1418)](https://arxiv.org/pdf/1007.1418)
- [Implementing Tidal and GW Energy Losses in Few-body Codes (arXiv:1803.08215)](https://arxiv.org/pdf/1803.08215)
- [Planet Nine capture in the birth cluster (arXiv:1603.07247)](https://arxiv.org/pdf/1603.07247v2)
