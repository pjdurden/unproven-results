# An ordinary-looking star with a power shortfall that weighs its core holes, and an old hole that the core gained on by more than its horizon growth

- Hypothesis: #46 Some stars have black holes in their cores ([file](../../hypotheses/046-some-stars-have-black-holes-in-their-cores.md), [Lean](../../formal/H046.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [046-an-ordinary-looking-star-with-a-power-shortfall-that-weighs-try2.lean](046-an-ordinary-looking-star-with-a-power-shortfall-that-weighs-try2.lean)

## Result

Write Δ = L − Lnuc − Lgrav for the part of a star's light supplied neither by nuclear burning nor by its thermal and gravitational reservoir. In principle, photons and neutrinos together with a structure model constrain Δ. Let N be the number of holes in the core at the time in question. Define the depth of a hole as the core radius minus the hole's distance from the stellar centre, and its horizon radius as 2Gm/c².

There is a star, a hole and a time t in the star's life such that:

1. **Hidden shortfall.** The star looks ordinary at t, yet Δ > 0. Its nuclear and reservoir power together are strictly below the main sequence ceiling (1+tol) Lms.
2. **The shortfall weighs the core.** The holes in the core at t have total mass at least κΔ/(4πGc).
3. **The shortfall bounds the size, with G cancelled.** κΔ < 2πc³ N coreR and κΔ < 2πc³ N (1+tol) Rms. In particular N > 0.
4. **The hole is older than every star, and the core gained on it.** The hole formed before any star's cloud collapsed. At every moment of the star's life, its depth exceeds its depth at the onset of collapse by strictly more than its horizon has grown since then, and that growth is never negative. From t onward the growth is strictly positive.

Item 4 says that growth of the hole cannot account for its being swallowed, since growth works against fitting inside the core. The hole must move inward relative to the core boundary, or the core must expand around it, by more than everything the hole gains in radius.

## How it follows from the hypothesis

1. Energy balance identifies Δ with the summed accretion power of all holes in the core (`shortfall_eq`). Every term is nonnegative and the captured hole's term is positive, so Δ > 0. The luminosity half of "ordinary-looking" then puts the remaining power strictly below (1+tol) Lms.
2. Summing the Eddington bound over the core holes gives the mass bound in item 2.
3. Each core hole has its horizon inside the core. Since 4πGcm = 2πc³(2Gm/c²), G and m drop out of the Eddington bound. Summing strictly over the core holes gives both bounds in item 3 (`size_bound`). The second also uses core radius < R and the radius half of "ordinary-looking".
4. A primordial hole exists before collapse starts, so the growth law holds throughout and its mass never falls (`mass_mono`).
5. Positive accretion power at t gives the mass a positive derivative there. If the mass at t did not exceed the mass at onset, monotonicity would make it constant on the whole interval from onset to t. Its one-sided derivative at t would then be zero, a contradiction (`mass_strict`).
6. Because the hole already exists at onset, being outside the core then means depth ≤ horizon radius. From birth to the end, being inside means depth > horizon radius. Subtracting gives the strict inequality in item 4, and steps 4 and 5 give the sign of the growth.

## Why the hypothesis is needed

- **Accretion power** makes Δ positive and the horizon growth strict.
- **Ordinary appearance** turns the shortfall into bounds in terms of main sequence relations.
- **Primordial origin** is used because a hole formed after onset would be outside the core at onset merely by not existing. No depth gain would follow.
- **Capture** supplies the change from outside to inside that gives the depth gain.

The proof does not use the upper bound Lacc < L. In the toy world with zero accretion, Δ = 0 at all times, so Result fails (`needs`).

```lean
/-- Sum of a quantity over the holes lying in the core of the star at time t. -/
def coreSum (D : StellarData) (s : Fin D.nS) (t : ℝ) (f : Fin D.nH → ℝ) : ℝ :=
  ∑ b, Set.indicator {b | D.InCore s b t} f b

/-- Number of holes in the core. -/
def coreCount (D : StellarData) (s : Fin D.nS) (t : ℝ) : ℝ :=
  coreSum D s t (fun _ => 1)

/-- Luminosity supplied neither by nuclear burning nor by the thermal and
gravitational reservoir. -/
def shortfall (D : StellarData) (s : Fin D.nS) (t : ℝ) : ℝ :=
  D.L s t - D.Lnuc s t - D.Lgrav s t

/-- Horizon radius of a hole. -/
def horizon (D : StellarData) (b : Fin D.nH) (t : ℝ) : ℝ :=
  2 * D.G * D.m b t / D.c ^ 2

/-- Depth of the hole below the core boundary. -/
def depth (D : StellarData) (s : Fin D.nS) (b : Fin D.nH) (t : ℝ) : ℝ :=
  D.coreR s t - sep (D.pos b t) (D.centre s t)

def Result (w : World) : Prop :=
  ∃ (s : Fin w.D.nS) (b : Fin w.D.nH) (t : ℝ),
    t ∈ Set.Icc (w.D.birth s) (w.D.stop s) ∧
    w.D.OrdinaryLooking s t ∧
    0 < shortfall w.D s t ∧
    w.D.Lnuc s t + w.D.Lgrav s t < (1 + w.D.tol) * w.D.Lms (w.D.M s t) ∧
    w.D.kappa * shortfall w.D s t
      ≤ 4 * Real.pi * w.D.G * w.D.c * coreSum w.D s t (fun b' => w.D.m b' t) ∧
    w.D.kappa * shortfall w.D s t
      < 2 * Real.pi * w.D.c ^ 3 * w.D.coreR s t * coreCount w.D s t ∧
    w.D.kappa * shortfall w.D s t
      < 2 * Real.pi * w.D.c ^ 3 * ((1 + w.D.tol) * w.D.Rms (w.D.M s t))
        * coreCount w.D s t ∧
    (∀ s', w.D.formed b < w.D.onset s') ∧
    (∀ x ∈ Set.Icc (w.D.birth s) (w.D.stop s),
      0 ≤ horizon w.D b x - horizon w.D b (w.D.onset s) ∧
      horizon w.D b x - horizon w.D b (w.D.onset s)
        < depth w.D s b x - depth w.D s b (w.D.onset s)) ∧
    (∀ x ∈ Set.Icc t (w.D.stop s),
      0 < horizon w.D b x - horizon w.D b (w.D.onset s))
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**MATCH.** The quantified parts of items 1–4 transcribe Result correctly, but the surrounding claim says more. I treat this as a close call, resolved to NO by the "if unsure" rule.
- **Swallowing:** The claim says growth "cannot account for its being swallowed". Result never says that hole b is outside the core at onset, inside it later, or captured. It only compares changes in depth and in horizon radius, which a hole that never enters the core, or never leaves it, could satisfy.
- **Link between the parts:** Result does not say that b is in the core at t, or that b's accretion contributes to Δ. The shortfall and the old hole are joined only by sharing s and t, while the title and framing suggest one mechanism.
- **"Weighs":** Result gives only a lower bound on the total core-hole mass. A bound is not a weighing.
- **Photon/neutrino remark:** Nothing in the Lean supports it.
- **Depth at onset:** `coreR` before birth is unconstrained in World and may even be negative. "Depth at onset", and so "the core gained on it", has little physical content there.

**FROM_WILD.** Result does fail in the zero-accretion toy world, so it is not a theorem of World alone. However, the hypothesis enters only by restatement, and the remaining content is modelling assumption.
- **Item 1:** By the `energy` field, Δ is identically the summed `Lacc` of the core holes. So Δ > 0 is "some core hole accretes", which is the hypothesis' own clause moved across an equation. The bound Lnuc + Lgrav < (1+tol)Lms is the luminosity half of `OrdinaryLooking` with that positive term subtracted.
- **Item 2:** This is the `eddington` field summed over core holes. It holds in every World, for every star and time in its life, without the hypothesis.
- **Item 3:** This is item 2 plus the definition of `InCore`, `core_lt` and `OrdinaryLooking`. Non-strictly, the coreR bound holds in every World. The Rms bound needs only `OrdinaryLooking`. The hypothesis supplies only N > 0, hence strictness.
- **Item 4, older than every star:** This is `Primordial` plus the field `early`.
- **Item 4, depth gain:** This is the definition of `CapturedAtBirth` (depth ≤ horizon at onset, depth > horizon later) with the two inequalities subtracted. It is weaker than the capture clause it came from.
- **Item 4, horizon growth:** Monotonicity is the `growth` field. Strictness is "`Lacc` > 0 at t implies positive mass derivative".
- **Unused part:** The proof does not use Lacc < L.
- **No new consequence:** Result reaches nothing about abnormal evolution, lifetime, fuel saving, or collapse to a sub-solar black hole. `fuel`, `therm`, `M_anti` and `m_lt` play no role in the described argument. It is a conjunction of rewritten hypothesis clauses and generic bounds, and is not worth keeping as a discovery.

**NOVELTY.** I did not find the exact conjunction, the G-free bound κΔ < 2πc³·N·coreR in this setting, or the depth-versus-horizon statement. This rests on three standard web searches and two abstract pages; I read no full paper. The ingredients are known or immediate:
- **Accretion supplying part of a star's luminosity:** Hawking 1971, as described in https://arxiv.org/abs/2312.06782 (Bellinger et al.) and https://arxiv.org/abs/2312.07647 (Caplan et al.).
- **Non-nuclear luminosity attributed to a central hole:** The search summary credits Clayton et al. 1975 with explaining the solar neutrino deficit this way. This is the idea behind items 1–2.
- **Eddington limit on the hole, L = 4πcGM/κ with core opacity:** Reported in the search results that include https://arxiv.org/pdf/2312.07647. Item 2 is this formula inverted.
- **Capture at star formation:** Proposed in the abstract of https://arxiv.org/abs/2312.07647.
- **G cancellation:** A one-line consequence of the Eddington limit and r = 2GM/c². No source found, but no depth either.

Searches:
1. Hawking star accretion luminosity, Eddington limit, nuclear deficit and solar neutrinos.
2. Primordial black hole capture during star formation, sinking to the core, Eddington-limited growth.
3. G-independent bound κL < 2πc³R from the horizon radius and Eddington limit.

Sources:
- [Is there a black hole in the center of the Sun?](https://arxiv.org/abs/2312.07647) (abstract; [PDF](https://arxiv.org/pdf/2312.07647) via search summary)
- [Solar evolution models with a central black hole](https://arxiv.org/abs/2312.06782) (abstract)
- [Formation of Sub-Chandrasekhar Mass Black Holes and Red Stragglers via Hawking Stars](https://arxiv.org/pdf/2406.17052) (search result only)
- [The Life and Death of Stars That Capture Primordial Black Holes](https://arxiv.org/pdf/2606.02700) (search result only)
- [Accretion of Primordial Black Holes in Stellar Interiors](https://arxiv.org/pdf/2606.02726) (search result only)
- [Primordial black holes capture by stars and induced collapse](https://arxiv.org/pdf/2205.13003) (search result only)
- [Eddington luminosity](https://en.wikipedia.org/wiki/Eddington_luminosity) (search result only)
