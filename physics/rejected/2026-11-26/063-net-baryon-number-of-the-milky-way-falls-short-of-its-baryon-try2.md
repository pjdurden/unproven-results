# Net baryon number of the Milky Way falls short of its baryon content, and the galaxy glows in annihilation gamma rays whenever all its stars accrete

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-11-26
- Status: REJECTED
- Lean: [063-net-baryon-number-of-the-milky-way-falls-short-of-its-baryon-try2.lean](063-net-baryon-number-of-the-milky-way-falls-short-of-its-baryon-try2.lean)

## Result
Consider all sources inside the Milky Way together. Two things hold.

1. Their net baryon number ∑ B_s is strictly smaller than their total baryon content ∑ |B_s|. So the galaxy as a whole is not made of one kind of matter. The gap (∑|B_s| − ∑B_s)/2 counts the antibaryons locked in antistars. These are available to annihilate with ordinary matter.
2. Suppose every source in the Milky Way accretes ordinary interstellar matter at a nonzero rate. Then the combined annihilation gamma-ray luminosity of the galaxy, ∑ L_γ,s, is strictly positive. This does not depend on how small the accretion rates are or how small the gamma fraction f is.

Part 1 is equivalent to the hypothesis. The converse is proved as `reverse`.

## How it follows from the hypothesis
1. The hypothesis gives a source s inside the Milky Way with B_s < 0 (and η of its birth domain < 0). Being inside the galaxy puts s in the filtered set of Milky Way sources.
2. Every source satisfies B ≤ |B|.
3. For the antistar, B_s < 0 ≤ |B_s|, so the inequality is strict there. Summing over the galaxy with one strict term gives ∑ B < ∑ |B|.
4. The annihilation law gives every source L_γ ≥ 0. It is either 0, or 2·f·Ṁ·c² with f > 0 and Ṁ ≥ 0.
5. For the antistar, the `if` takes its antimatter branch. With Ṁ_s > 0, f > 0 and c > 0, this gives L_γ,s = 2fṀ_s c² > 0.
6. A sum of nonnegative terms with at least one positive term is positive, so the galactic total is positive.
7. (Converse.) If ∑ B < ∑ |B| over the galaxy, some Milky Way source has B_s < |B_s|, which forces B_s < 0. Baryon-number inheritance then gives η < 0 for its birth domain. That is exactly the hypothesis.

## Why the hypothesis is needed
In `plainWorld`, the only star is ordinary (B = 1) and inside the galaxy. There ∑ B = ∑ |B| = 1, so part 1 fails. More generally, in any galaxy made only of matter, B = |B| for every star, so the net and total baryon numbers are equal. Every L_γ is also identically 0, however much matter falls in. Both parts need a star with negative baryon number, and the converse shows that part 1 says exactly that such a star exists.

```lean
/-- The sources lying inside the Milky Way. -/
def mwSet (w : World) : Finset (Fin w.nSrc) :=
  Finset.univ.filter (fun s => ‖w.pos s‖ ≤ w.galRadius)

/-- The Milky Way's net baryon number is strictly less than its total (anti)baryon content,
and if every source in it accretes, its total annihilation gamma-ray luminosity is positive. -/
def Result (w : World) : Prop :=
  ((∑ s ∈ mwSet w, w.baryonNumber s) < (∑ s ∈ mwSet w, |w.baryonNumber s|)) ∧
  ((∀ s ∈ mwSet w, 0 < w.accretion s) → 0 < (∑ s ∈ mwSet w, w.gammaLum s))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English "Result" section says the same two things the Lean `Result` does: (1) ∑B < ∑|B| over the Milky Way sources, and (2) if every one of them accretes, then ∑L_γ > 0. Calling (∑|B|−∑B)/2 "the antibaryons in antistars" is just arithmetic. "Not made of one kind of matter" follows from (1). The one extra is the sentence about a `reverse` theorem proving the converse. That claim is not part of `Result`, but it describes the proof and doesn't make `Result` say more. Strictly speaking it is an add-on, but the content matches.
- **FROM_WILD: NO. This is a restatement plus a modelling assumption.**
  - Part 1 is a disguised restatement of the hypothesis. ∑B < ∑|B| is just another way of saying some B_s < 0 in the set. The authors admit this themselves when they say Part 1 is *equivalent* to the hypothesis. The η < 0 conjunct, which is the "survived from the Big Bang" part, adds nothing here: the `inherit` axiom makes it automatic from B_s < 0.
  - Part 2 is the `annihilation` field of the structure applied to the antistar. The model defines L_γ = 2fṀc² for B < 0, with f > 0. So "Ṁ > 0 ⇒ L > 0" is built in by definition, and summing nonnegative terms is routine maths.
  - Nothing physical is derived. The result is the hypothesis rewritten as a sum, plus one hard-coded model rule.
- **NOVELTY: KNOWN.** The idea that antistars accreting ordinary interstellar matter would glow in annihilation gamma rays is not new. It is the founding assumption of the Fermi-LAT antistar search (Dupourqué, Tibaldo & von Ballmoos, PRD 103, 083016 (2021)). That search looked for point sources with a spectrum peaking near 70 MeV and cut off near the proton mass, found 14 candidates, and set an upper limit of about 2.5 antistars per million stars near the Sun. The "net baryon number less than total content" statement is trivial bookkeeping and not a result anyone would publish. One standard search was run: "antistars accretion interstellar matter annihilation gamma-ray luminosity Fermi candidates Dupourque".
- **Verdict: not worth keeping.** It is a restatement of the hypothesis plus one modelling axiom, and the physics behind it is textbook.

Sources:
- [arXiv:2103.10073](https://arxiv.org/abs/2103.10073)
- [APS Physics synopsis](https://physics.aps.org/articles/pdf/10.1103/Physics.14.s50)
- [NASA HEASARC HEAPOW: antistars in Fermi](https://heasarc.gsfc.nasa.gov/docs/objects/heapow/archive/stars/antistars_fermi.html)
- [Physics World](https://physicsworld.com/?p=94541)
- [Science News Explores](https://www.snexplores.org/article/stars-antimatter-galaxy-milky-way-space-antistar)
