# The body shaping the outer orbits lost orbital energy to third-body forces

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-12-11
- Status: REJECTED
- Lean: [100-the-body-shaping-the-outer-orbits-lost-orbital-energy-to-thi-try3.lean](100-the-body-shaping-the-outer-orbits-lost-orbital-energy-to-thi-try3.lean)

## Result

Take any World in which the hypothesis holds. Let j be the body that shapes the outer orbits. Then at some moment strictly between the Sun's birth and now, the forces on j from sources other than the Sun did negative work on it. Those forces are the known field (known planets, stars, the Galaxy) plus the pulls of the other unseen bodies, with their indirect terms. Negative work means the power `⟨v_j, a_pert⟩` is strictly below zero.

In physical terms, the Sun alone cannot have captured Planet Nine. In the two-body problem the Kepler energy with μ = G(M_sun + m) is exactly conserved, so a body that arrives unbound stays unbound. If the captured-PBH picture is right, then some outside agent had to actively drain the body's orbital energy at some point after the Sun formed. The candidates are the birth cluster, the Galaxy, the known planets or other unseen bodies.

## How it follows from the hypothesis

1. From `Hypothesis` we take the body j, the fact that it shapes the orbits (`Shapes w j`), and the capture data `Captured w j`. That data gives times s < tc with sunBirth ≤ s and tc ≤ now, positive two-body energy at s, and negative energy at tc.
2. Newton's law for the bodies (`bodies_obey`) gives the body's acceleration. Splitting it algebraically, it equals `-(G(M+m_j)) • pull x + pertAcc`. The Sun's direct pull and the body's indirect term (its pull on the Sun) combine into exactly the Kepler term whose μ is the one in `Captured`.
3. The body is never at the Sun's position (it avoids `occupied`, which contains 0). So |x| is differentiable along the path. Using the inner-product derivative, the square-root rule and the inverse rule, the energy `|v|²/2 - μ/|x|` has derivative `⟨v,a⟩ + μ⟨x,v⟩/|x|³`. After substituting step 2 this equals `⟨v, pertAcc⟩`: the Kepler part cancels exactly. This is lemma `energy_hasDeriv`.
4. The energy is therefore differentiable, and so continuous, on `[sunBirth, now]`. The mean value theorem on `[s, tc]` gives a time c in `(s, tc)` where `⟨v, pertAcc⟩ = (E(tc) - E(s))/(tc - s)`.
5. E(tc) < 0 < E(s) and tc > s, so this slope is negative. Also c lies in `(sunBirth, now)`.

## Why the hypothesis is needed

Without the hypothesis there need not be any body that shapes the orbits. The world `eW` from the frozen file has no unseen bodies, so `Result` fails there (`needs`). The content that does the work is the capture clause, together with Newton's law for the body. A body that arrives unbound and ends up bound forces a time of negative perturbing power. The shaping clause picks out which body this is said of.

```lean
/-- Acceleration of unseen body `j` from everything except the Sun-body Kepler pair:
the known field plus the direct and indirect pulls of the other unseen bodies. -/
def pertAcc (w : World) (j : Fin w.S.k) (t : ℝ) : E3 :=
  w.S.known t (w.actual.bpos j t) +
    ∑ i ∈ (Finset.univ : Finset (Fin w.S.k)).erase j,
      (w.S.G * w.S.mass i) •
        (pull (w.actual.bpos i t - w.actual.bpos j t) - pull (w.actual.bpos i t))

/-- The body shaping the outer orbits had its orbital energy drained by non-solar forces:
at some time after the Sun's birth the perturbing power on it was negative. -/
def Result (w : World) : Prop :=
  ∃ j : Fin w.S.k, Shapes w j ∧
    ∃ t ∈ Set.Ioo w.S.sunBirth w.S.now,
      inner ℝ (w.actual.bvel j t) (pertAcc w j t) < 0
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English "Result" section says what `Result` says: there is a shaping body j, and at some time t in (sunBirth, now) the power from the non-Kepler forces, ⟨v_j, pertAcc⟩, is below zero. Those forces are the known field plus the other unseen bodies' direct and indirect pulls. The title "lost orbital energy" is a bit stronger than "negative power at one instant." But the Result section states the instantaneous version exactly, and the mean value theorem step gives a net loss anyway. The physical gloss ("the Sun alone cannot have captured it") is commentary, not part of the formal claim. I count it as a match.
- **FROM_WILD.** Only two pieces of the hypothesis do any work. One is `Captured`: positive two-body energy at some time s, negative energy at a later tc. The other is Newton's law from the `World` structure. Everything else is unused:
  - `IsBlackHole`, `IsPrimordial` and `FewEarthMasses` play no role.
  - `Shapes` only labels which body is meant. The uniqueness clause isn't used either.
  
  What is left is the textbook fact that the Kepler energy with μ = G(M+m) is conserved in the two-body problem. So going from unbound to bound needs negative perturbing work somewhere, by the mean value theorem. That fact holds for any captured body: a planet, a rock or a PBH. "Captured" is a modelling assumption added to the Scholtz–Unwin proposal, not the PBH part, which is the wild part. This is a special case of standard celestial mechanics, and the hypothesis is used only decoratively.
- **NOVELTY.** That two-body capture is impossible, so capture needs a third body or dissipation, is classical (Chazy/Hopf-era results, in standard textbooks). For Planet Nine specifically, the capture literature already assumes energy removal by close stellar encounters in the birth cluster: Li & Adams 2016, Mustill et al. 2016, Batygin et al. 2019 review, Siraj & Loeb 2020 on binary-assisted capture. I found no source that states it as a formal lemma, but the content is standard. Verdict: discard.

Sources:
- [Mustill, Raymond & Davies 2016, arXiv:1603.07247](https://arxiv.org/abs/1603.07247v1)
- [Batygin et al., The Planet Nine Hypothesis, arXiv:1902.10103](https://arxiv.org/pdf/1902.10103)
- [Siraj & Loeb 2020, arXiv:2007.10339](https://www.arxiv.org/pdf/2007.10339)
- [Li & Adams 2016, interaction cross sections, ar5iv 1602.08496](https://ar5iv.arxiv.org/html/1602.08496)
- [NASA NTRS 20230001210](https://ntrs.nasa.gov/citations/20230001210)
