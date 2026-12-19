# A finite one-electron universe has net charge no larger than one particle's charge

- Hypothesis: #30 One-electron universe ([file](../../hypotheses/030-one-electron-universe.md), [Lean](../../formal/H030.lean))
- Date: 2026-12-19
- Status: REJECTED
- Lean: [030-a-finite-one-electron-universe-has-net-charge-no-larger-than-try1.lean](030-a-finite-one-electron-universe-has-net-charge-no-larger-than-try1.lean)

## Result

Take any universe of electrons and positrons with finitely many particles, and suppose it is a one-electron universe. Then the absolute value of its total electric charge is at most the absolute value of the charge of any single particle in it. The net charge is therefore zero or one elementary charge, whatever the number of particles. The World structure assumes nothing about particles having a common charge magnitude, so the bound comes from the zigzag alone.

## How it follows from the hypothesis

1. **Closed line** (segments indexed by `ZMod n`). Each joining step reverses the charge, so `charge(e(i+1)) = -charge(e i)`. Moving the index along by one is a bijection of `ZMod n`, so the sum of `charge(e(i+1))` equals the sum of `charge(e i)`. The first fact makes the same sum equal to minus the total. So the total charge is 0. The sum over the finite particle set is moved onto `ZMod n` through the bijection `e` (`closed_case`).
2. **Open line** (segments indexed by an order-connected `I ⊆ ℤ`). Since `I ≃ particles` and the particle set is finite, `I` is finite and nonempty. It therefore has a least element `a` and a greatest element `b`, and order-connectedness gives `I = [a, b]`. Write `b - a = m`.
3. Define `d k` as the charge of segment `a + k`. Each joining step reverses the charge, so `d(k+1) = -d k` for `k + 1 < m + 1`.
4. A pure lemma on sequences (`alt_aux`): if each term is the negative of the one before, then by induction the partial sums alternate between `0` and `d 0`, and every term equals `±d 0`. So `|Σ_{k ≤ m} d k| ≤ |d 0|` (`alt_sum`), and every particle has `|charge| = |d 0|`.
5. `k ↦ e(a+k)` is a bijection from `{0,…,m}` onto the particle set. So the total charge equals `Σ d k`, and any particle `p` is some segment `a + k` with `|charge p| = |d k| = |d 0|`. Together these give `|total| ≤ |charge p|`.

## Why the hypothesis is needed

The world `twoElectrons` has two eternal electrons at rest, each with charge -1. Its net charge is -2, and `|-2| = 2 > 1 = |charge of either electron|`, so Result fails. A general World can hold any number of same-sign charges, of any sizes. Only the single zigzagging line forces the signs to alternate and the magnitudes to match.

```lean
/-- If the particle set is the finite set `s`, the net charge is bounded by the charge of any
single particle. -/
def Result (w : World) : Prop :=
  ∀ s : Finset ℕ, (↑s : Set ℕ) = w.particles →
    ∀ p ∈ w.particles, |∑ q ∈ s, w.charge q| ≤ |w.charge p|
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English goes further than `Result`. `Result` only says |Σ charge| ≤ |charge p| for every particle p. The English adds that "the net charge is therefore zero or one elementary charge, whatever the number of particles." That does not follow from the bound. A bound |S| ≤ |c| allows any S in [−|c|, |c|]. The "zero or ±d₀" fact appears only inside the proof (`alt_aux`) and is never stated in `Result`. The World structure also has no "elementary charge", so that wording brings in a unit the model doesn't have. The claim that every particle has the same |charge| is likewise a proof step, not part of `Result`.
- **FROM_WILD.** The bound comes from a sign-flip rule that is built into the definition of `Joined`: `charge q = −charge p` holds at every step. With that rule, the bound is just the fact that an alternating sequence ±c has partial sums in {0, c}, closed or open. The physical content of the hypothesis is barely used. The world-line timelike conditions, the meeting at a creation or annihilation point (`MeetFuture`/`MeetPast`), and locally_finite play no part. So this is close to restating "charges alternate along the line" as "the sum of alternating terms is bounded", and it is mostly decorative. The point that "the zigzag alone forces matching magnitudes" also comes from the definition: `Joined` sets both mass and charge magnitude equal by fiat.
- **NOVELTY.** This is the standard objection to the idea, and the hypothesis text itself already says it: a single zigzag line means equal numbers of electrons and positrons on each time slice, so the net charge is about zero. Feynman's Nobel lecture records that he raised this with Wheeler ("there aren't as many positrons as electrons"), and Wheeler suggested the positrons might be hidden in protons. The Wikipedia article ( https://en.wikipedia.org/wiki/One-electron_universe ) describes the same exchange. Turning it into "|net| ≤ one charge for a finite world" is a trivial formal repackaging, not a new result.
- **Verdict:** not worth keeping.
