# A finite one-electron universe has electron and positron counts differing by at most one

- Hypothesis: #30 One-electron universe ([file](../../hypotheses/030-one-electron-universe.md), [Lean](../../formal/H030.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [030-a-finite-one-electron-universe-has-electron-and-positron-cou-try1.lean](030-a-finite-one-electron-universe-has-electron-and-positron-cou-try1.lean)

## Result

Take a universe with finitely many particles. Count its electrons (negative charge) and its positrons (positive charge). The two numbers differ by at most one. The model does not assume that particles are created or annihilated in pairs, and it says nothing about how charge is distributed. A universe made mostly of electrons, which is what we see, is still a valid `World` in this model. But it cannot be a finite one-electron universe.

## How it follows from the hypothesis

1. **A successor relation.** From the single zigzag world line, define the relation "`q` is the next segment after `p`". On an open line this means the index of `q` is the index of `p` plus 1 in an interval of integers. On a closed line it means plus 1 in `ZMod n`. Three facts follow (lemma `exists_succ`):
   - (a) If `q` follows `p`, then `q` is a particle and `Joined w p q` holds.
   - (b) Two segments are never followed by the same `q`, because `i + 1 = j + 1` forces `i = j`.
   - (c) At most one particle has no successor. On an open line, suppose two indices `i < j` both had no successor. Order-connectedness of the index set would put `i + 1` in it, a contradiction. On a closed line every segment has a successor.
2. **Joining reverses charge.** `Joined` includes `charge q = -charge p`. So the successor of an electron is a positron, and the successor of a positron is an electron.
3. **Choosing a successor map.** Pick a function `σ` that sends each particle with a successor to that successor (`choose!`). By (b), `σ` is injective on the particles that have a successor.
4. **Counting (lemma `count_le`).** Split the electrons into those with a successor and the rest. By step 2, `σ` maps the first group injectively into the positrons, so that group has at most #positrons members. By (c), the rest has at most one member. Hence #electrons ≤ #positrons + 1.
5. Swapping the roles of electrons and positrons gives #positrons ≤ #electrons + 1.

## Why the hypothesis is needed

Without the single world line nothing links different particles. The model allows any charges. The world `twoElectrons` from the frozen statement has two eternal static electrons and no positrons: 2 electrons, 0 positrons, so the counts differ by 2 and the Result fails. Only the zigzag structure, a chain or cycle in which every link flips the charge sign, forces electrons and positrons to alternate and so balance.

```lean
/-- The electrons: existing particles with negative charge. -/
def electrons (w : World) : Set ℕ := {p | p ∈ w.particles ∧ w.charge p < 0}

/-- The positrons: existing particles with positive charge. -/
def positrons (w : World) : Set ℕ := {p | p ∈ w.particles ∧ 0 < w.charge p}

/-- In a universe with finitely many particles, the numbers of electrons and positrons
differ by at most one. -/
def Result (w : World) : Prop :=
  w.particles.Finite →
    (electrons w).ncard ≤ (positrons w).ncard + 1 ∧
      (positrons w).ncard ≤ (electrons w).ncard + 1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English headline ("a finite one-electron universe has electron and positron counts differing by at most one") says what `Result` says, conditional on `w.particles.Finite`. The prose adds that an electron-dominated universe "cannot be a finite one-electron universe". That is the contrapositive under Hypothesis, so it claims nothing extra. One wording problem: "The model does not assume that particles are created or annihilated in pairs" is true of `World` but false of `Hypothesis`. `Joined` requires MeetFuture/MeetPast with opposite charge, so `Hypothesis` does assume pairing. This is not a mismatch with `Result`, but the framing oversells it.
- **FROM_WILD: NO.**
  1. **The key step is put in by hand.** The step that matters is the sign flip from one segment to the next, `charge q = -charge p` in `Joined`. That is not derived from the zigzag world line; the definition of the hypothesis writes it in directly. Once the hypothesis says "chain or cycle with alternating signs", the result is the basic fact that an alternating finite sequence has counts differing by at most 1, and in a cycle they are exactly equal. That is known mathematics applied to a definition, so it counts as a restatement or special case.
  2. **The hypothesis entry already states it.** The entry's own Status line says "equal numbers of electrons and positrons are needed on each time slice". The Lean result is a weaker version of that consequence. It counts totals over all time, not per time slice, which is the version that clashes with observation. So it repackages a consequence the hypothesis already declares.
  3. **It says nothing new about physics.** The mass equality, timelike trajectories and local finiteness do no work. Only the ±1 charge alternation matters. The finiteness assumption also rules out the physically interesting case of an infinite open zigzag, where the count argument is the actual debate.
- **NOVELTY: KNOWN.** This is Feynman's 1940 objection to Wheeler: "there aren't as many positrons as electrons". Wheeler replied that the positrons might be hidden in protons. Feynman tells this in his Nobel lecture, and the Wikipedia entry, which is the hypothesis's own source, states the equal-numbers consequence. Search: "one-electron universe Feynman objection as many positrons as electrons". Sources:
  - [Wikipedia: One-electron universe](https://en.wikipedia.org/wiki/One-electron_universe)
  - [Science Focus](https://www.sciencefocus.com/space/electrons-universe-number-theory)
  - [IFLScience](https://www.iflscience.com/the-strange-theory-that-there-is-only-one-electron-in-the-universe-73818)
  - [Interesting Engineering](https://interestingengineering.com/science/could-every-electron-in-the-universe-be-the-same-one)
- **Verdict:** Don't keep it. It's a correct but trivial formalization of the well-known 1940 objection, and it adds nothing to it.
