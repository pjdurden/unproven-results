# A few-Earth-mass black hole perturber implies a third-party brake on a super-escape-speed body that is now slow, ultradense and turns a distant perihelion

- Hypothesis: #100 Planet Nine is a primordial black hole ([file](../../hypotheses/100-planet-nine-is-a-primordial-black-hole.md), [Lean](../../formal/H100.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [100-a-few-earth-mass-black-hole-perturber-implies-a-third-party-try1.lean](100-a-few-earth-mass-black-hole-perturber-implies-a-third-party-try1.lean)

## Result

In any world where the hypothesis holds, there is one unseen body with all of these properties:

1. **Density floor.** Its mean density is at least 3c⁶ / (12800 π G³ M_E²), where M_E is the Earth mass.
2. **A third-party brake.** At some time t after the Sun's birth it moved faster than the escape speed from the Sun and itself. At that same time, something other than the Sun-body attraction was removing its energy. Either the field of the known bodies had negative power on it, or one specific other unseen body did.
3. **A speed ceiling since then.** From some later time tc up to the present its speed satisfies |v|² < 2G(M_sun + 20 M_E)/r_Neptune.
4. **A visible imprint.** There is a history without this body, started from the same state, in which some individual distant object has a different perihelion direction today.

The hypothesis says only that the body was first unbound and later bound. It does not mention a brake, its source, or the body being above escape speed while braked.

## How it follows from the hypothesis

1. `en_deriv`: for motion with acceleration -μ x/|x|³ + p, the energy |v|²/2 - μ/|x| changes at rate v·p. The Newtonian terms cancel exactly.
2. `acc_split`: the body's full equation of motion has this form with μ = G(M_sun + m). Here p is the known field plus the direct and indirect pulls of the other unseen bodies. The body never sits at the Sun, so step 1 applies at all times.
3. `brake`: the energy is positive at s and negative at tc. By compactness there is a first time T at which it is not positive. The mean value theorem on [s, T] gives a time with negative power while the energy is still positive, so the body is still above escape speed.
4. `split_brake`: the negative power is a finite sum, so the known field or one particular unseen body contributes a negative term.
5. After capture the energy is negative and the body lies beyond Neptune. With the mass bound this gives the speed ceiling.
6. `dens`: the black hole condition R ≤ 2Gm/c² and m ≤ 20 M_E give the density floor.
7. If every perihelion direction agreed with the history lacking the body, the mean resultant lengths would agree too. That contradicts the body's shaping role, so some direction differs.

## Why the hypothesis is needed

Capture gives the change of sign of the energy, and hence the brake. The black hole condition together with the mass range gives the density floor. The mass range and capture together give the speed ceiling. The shaping role gives the perihelion change. The result fails in a Solar System with no unseen body, which `needs` proves.

```lean
/-- Heliocentric acceleration (direct and indirect) that unseen body `i` gives body `j`. -/
def bodyPush (w : World) (j i : Fin w.S.k) (t : ℝ) : E3 :=
  (w.S.G * w.S.mass i) •
    (pull (w.actual.bpos i t - w.actual.bpos j t) - pull (w.actual.bpos i t))

/-- An ultradense unseen body was braked by a third party while above escape speed, has been
slow ever since some later time, and turns the perihelion of some distant object. -/
def Result (w : World) : Prop :=
  ∃ j : Fin w.S.k,
    3 * w.S.c ^ 6 / (12800 * Real.pi * w.S.G ^ 3 * w.S.earthMass ^ 2) ≤
      w.S.mass j / (4 / 3 * Real.pi * w.S.radius j ^ 3) ∧
    (∃ t tc : ℝ, w.S.sunBirth < t ∧ t < tc ∧ tc ≤ w.S.now ∧
      2 * (w.S.G * (w.S.sunMass + w.S.mass j) / ‖w.actual.bpos j t‖) <
        ‖w.actual.bvel j t‖ ^ 2 ∧
      (inner ℝ (w.actual.bvel j t) (w.S.known t (w.actual.bpos j t)) < 0 ∨
        ∃ i, i ≠ j ∧ inner ℝ (w.actual.bvel j t) (bodyPush w j i t) < 0) ∧
      ∀ u ∈ Set.Icc tc w.S.now, ‖w.actual.bvel j u‖ ^ 2 <
        2 * (w.S.G * (w.S.sunMass + 20 * w.S.earthMass) / w.S.neptune)) ∧
    ∃ h : History w.S.k w.S.n, Without w j h ∧ ∃ i : Fin w.S.n,
      apsis (w.S.G * w.S.sunMass) (w.actual.tpos i w.S.now) (w.actual.tvel i w.S.now) ≠
        apsis (w.S.G * w.S.sunMass) (h.tpos i w.S.now) (h.tvel i w.S.now)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** Items 1–3 agree with the Lean: the density floor, the brake by the known field or one unseen body, and the speed ceiling. I checked the constant: (3/32π)/20² gives 3/(12800π). Item 4 and the headline say more than Result does.
- Item 4 says some object "has a different perihelion direction today", and the title and docstring say "turns the perihelion". Result only says two `apsis` vectors differ.
- `apsis` is set to 0 for a circular orbit, so Result also holds when one orbit has no perihelion direction at all. The submission's own witness does this: the actual `apsis` is a unit vector, while the counterfactual orbit has `eccVec = 0` at `now`. Nothing is turned there; a direction is merely undefined in one history.
- The English never mentions this case.
- A smaller point: the title's "a third-party brake" suggests the brake caused the capture. Result asserts negative power from one contributor at one instant. It does not say that contributor did the net work, or that total power was negative at that instant. Item 2's "was removing its energy" is fair for a single contributor, but not as the cause of capture.

**FROM_WILD.** Result is a conjunction of three separate facts, each close to the definitions. No consequence needs "captured", "black hole" and "shaping" together.
- **Density.** This is R ≤ 2Gm/c² with m ≤ 20 M_E put into m/(4πR³/3). It restates `IsBlackHole` plus `FewEarthMasses`, and it is the only place the black hole is used.
- **Brake.** This is the two-body energy theorem, dE/dt = v·p, plus the mean value theorem. `Captured` assumes E > 0 and later E < 0, and the Newtonian equations of motion are built into `World`. The conclusion holds for any captured body, such as a planet or comet. "Above escape speed" is E > 0 rewritten.
- **Speed ceiling.** This is E < 0, r > r_Neptune and m ≤ 20 M_E rewritten. It would hold for an ordinary planet.
- **Imprint.** `Shapes` already supplies the history without j and the change in clustering. Result just notes that a function of unequal outputs had unequal inputs, so it weakens an assumption.
- **Unused parts.** `IsPrimordial` plays no role in the listed derivation, and neither does uniqueness of the shaping body. Dropping both leaves Result intact.
- **`needs`.** Failure in a world with no unseen body only shows that Result has an existential over j. It does not show that the wild content carries any weight.

**NOVELTY.** I found no source with this exact conjunction, but each substantive part is standard. I worked from search results and did not read the papers in full.
- **Capture needs energy removal, usually by a third body.** The search summaries report that capture is impossible unless some mechanism slows the body, and that three-body interactions with planets are the best-studied route. They also report Jupiter as the capturer and capture as the inverse slingshot. Relevant hits: https://arxiv.org/pdf/2206.08535 , https://arxiv.org/html/2509.05905v1 , https://arxiv.org/pdf/2102.08488 , https://ar5iv.labs.arxiv.org/html/2112.07468 , https://articles.adsabs.harvard.edu/pdf/1986AJ.....92..171T , https://arxiv.org/pdf/2407.09560v1
- **Capture of a PBH as Planet Nine, compared with a free-floating planet.** https://arxiv.org/abs/1909.11090v1 , https://ar5iv.arxiv.org/html/1909.11090 . The paper argues that PBH capture is about as probable as planet capture, which supports the point that the brake is not specific to a black hole.
- **Mean black hole density scales as 1/M².** This is a textbook result; a search hit on the topic is https://bigthink.com/starts-with-a-bang/ask-ethan-how-dense-is-a-black-hole/
- **Perihelion clustering due to the perturber.** This is the premise of the Planet Nine hypothesis itself.

Searches run:
- Planet Nine PBH capture with third-body energy loss
- Third-body requirement for capturing interstellar objects or PBHs
- Schwarzschild mean density against mass

Verdict: not worth keeping.
