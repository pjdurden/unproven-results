# A finite one-electron universe carries net charge of at most one particle's charge

- Hypothesis: #30 One-electron universe ([file](../../hypotheses/030-one-electron-universe.md), [Lean](../../formal/H030.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [030-a-finite-one-electron-universe-carries-net-charge-of-at-most-try3.lean](030-a-finite-one-electron-universe-carries-net-charge-of-at-most-try3.lean)

## Result

Take a one-electron universe that contains only finitely many electron and positron segments. The magnitude of its total electric charge is at most the magnitude of the charge of any single particle in it. So the whole universe is either neutral or carries one elementary charge, however many particles it contains.

The result does not assume that the particles share a charge magnitude. That fact comes out of the argument too.

## How it follows from the hypothesis

1. **Moving the sum to the line's own index.** The bijection `e` between the segment index and the particles lets the total charge over the finite particle set be rewritten as a sum over the index set (`sum_reindex`).
2. **Closed line.** The index set is `ZMod n` with `n ≠ 0`. Every link reverses the apparent charge: `charge (e (i+1)) = -charge (e i)`. Shifting the index by 1 permutes `ZMod n`, so the shifted sum equals the original sum. The shifted sum is also the negative of the original sum. So the total charge Q satisfies Q = -Q, which gives Q = 0.
3. **Open line, finite.** The index set I is finite because the particles are finite. It is also nonempty and order-connected in ℤ, so it is an integer interval [a, b] (`interval_of_finite`). Write m = b - a + 1.
4. **Reindexing by ℕ.** Let G(k) be the charge of segment a + k for k < m. The total charge is then the sum of G(k) for k < m (`hsum`).
5. **Alternation.** For k + 1 < m, `Joined` gives G(k+1) = -G(k). By induction, G(k) = (-1)^k G(0) (`alt_pow`). So every particle's charge has magnitude |G(0)|.
6. **Summing the alternating series.** The sum of (-1)^k for k < m equals (1 - (-1)^m)/2, which is 0 or 1 (`geom_alt`). So the total charge is 0 or G(0), and its magnitude is at most |G(0)|. By step 5, |G(0)| equals the charge magnitude of any chosen particle (`alt_bound`).

## Why the hypothesis is needed

The bound comes from the wild part of Wheeler's picture. An electron and a positron are the same object traversed in opposite time directions, so the apparent charge flips at every link of the line. Ordinary physics, or a connected network of QED vertices, puts no such limit on charge. Two eternal electrons at rest (`twoElectrons`) make a valid world with total charge -2. That is more than the magnitude 1 of either particle's charge, so `Result` fails there.

This also makes the known objection precise. The observed universe has far more electrons than positrons, so its net lepton charge is enormous compared with one elementary charge. A finite one-electron universe cannot have that.

```lean
/-- If the particle set is finite (enumerated by the finset `s`), the magnitude of the total
electric charge is at most the magnitude of the charge of any single particle. -/
def Result (w : World) : Prop :=
  ∀ s : Finset ℕ, (s : Set ℕ) = w.particles →
    ∀ p ∈ w.particles, |∑ q ∈ s, w.charge q| ≤ |w.charge p|
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH (NO).** Result says only this: for a finite particle set, |total charge| ≤ |charge p| for every particle p. The English claims more than that.
  - It says the universe "is either neutral or carries one elementary charge". Result does not say Q ∈ {0, ±q}. It also never mentions an elementary charge, and the model fixes no charge unit.
  - It says the shared charge magnitude "comes out of the argument too". That is a lemma inside the proof (`alt_pow`), not part of Result. Result alone does not force every particle to have the same |charge|.
  - It treats the twoElectrons counterexample and the claim that "ordinary physics puts no such limit" as findings. Both are commentary, not part of the theorem.
- **FROM_WILD (NO).** The bound is put in by the definitions, not derived from the physics.
  - `Joined` requires `charge q = -charge p` at each link. The total is then an alternating sum along a chain: 0 for a closed line, and 0 or the first segment's charge for an open finite one. That is a one-line telescoping or parity fact.
  - The "wild" content, that particles are traversed backward in time and meet at shared spacetime events, plays no part. The proof uses only the sign flip and the bijection with an interval or ZMod n. Timelike world lines, MeetPast/MeetFuture, mass and local finiteness are all decorative.
  - The result restates the standard consequence of the hypothesis, that electron and positron numbers must be equal up to one, in terms of charge.
- **NOVELTY (KNOWN).** This is Feynman's original objection to Wheeler: the picture needs as many positrons as electrons, and the universe doesn't have that. Wheeler answered that the positrons might be hidden in protons. Feynman recounted the exchange in his 1965 Nobel lecture, and the Wikipedia article given as the hypothesis's own source states the same objection. The finite open/closed line version is only a tidier statement of that count. Search: "one-electron universe Feynman objection equal numbers electrons positrons Wheeler".
- **Verdict:** Not worth keeping. It is a tautological restatement of the textbook objection, and the English overstates what the theorem says.

Sources:
- [One-electron universe (Wikipedia)](https://en.wikipedia.org/wiki/One-electron_universe)
- [Science Focus: This bizarre theory says there's only one electron in the Universe](https://www.sciencefocus.com/space/electrons-universe-number-theory)
- [Gizmodo: What if every electron in the universe was all the same](https://gizmodo.com/what-if-every-electron-in-the-universe-was-all-the-same-5876966)
- [PBS: The One Electron Universe](https://www.pbs.org/video/the-one-electron-universe-i1nqof)
- [Physics Forums thread](https://www.physicsforums.com/posts/7311534/)
