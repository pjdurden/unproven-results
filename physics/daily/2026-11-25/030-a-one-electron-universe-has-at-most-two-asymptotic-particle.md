# A one-electron universe has at most two asymptotic particle legs, and two legs force a finite history with fixed parity

- Hypothesis: #30 One-electron universe ([file](../../hypotheses/030-one-electron-universe.md), [Lean](../../formal/H030.lean))
- Date: 2026-11-25
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); Lean also proves a world where the result fails, so the modelling assumptions alone do not give it; not reviewed by a human; rebuilt and re-read at 9pm
- Lean: [030-a-one-electron-universe-has-at-most-two-asymptotic-particle.lean](030-a-one-electron-universe-has-at-most-two-asymptotic-particle.lean)
- Paper (preprint): [030-a-one-electron-universe-has-at-most-two-asymptotic-particle.pdf](030-a-one-electron-universe-has-at-most-two-asymptotic-particle.pdf) ([LaTeX source](030-a-one-electron-universe-has-at-most-two-asymptotic-particle.tex)), DOI [10.5281/zenodo.25552424](https://doi.org/10.5281/zenodo.25552424)

## Result
Call a particle incoming if it was never created (it comes from the infinite past) and outgoing if it is never annihilated. Each such end at infinity is a leg, and an immortal particle has two legs. If all electrons and positrons are one zigzagging world line, then:

1. The whole universe has at most two legs.
2. If some particle is incoming and some particle is outgoing, they have the same charge and mass. Only finitely many particles exist in all of history, and their total number is odd. If the two are the same immortal particle, nothing else ever exists.
3. If two distinct particles are both incoming, or both outgoing, they have opposite charge and equal mass. Only finitely many particles exist in all of history, and their total number is even.

So two asymptotic observations fix the parity of all pairings in history and rule out an infinite history. The definition of `World` allows infinitely many particles and any number of legs.

## How it follows from the hypothesis
1. Sort legs by the direction of the line. An incoming electron or an outgoing positron is a start (`Start`). An outgoing electron or an incoming positron is a stop (`Stop`).
2. A joint occurs at a finite time, so no segment precedes a start and none follows a stop (`no_into`, `no_out`). A closed line therefore has neither.
3. On an open line, the interval property of the index set makes a start the least index and a stop the greatest (`start_first`, `stop_last`). Starts and stops are thus unique (`start_unique`, `stop_unique`).
4. Each leg is a start or a stop, and within each type the charge sign determines whether it lies in the past or the future. Of any three legs, two share a type and so coincide. This gives part 1.
5. With both a start and a stop, the index set is a bounded integer interval. An explicit bijection with `Fin (N+1)` counts every particle in history (`core`).
6. Induction along the line gives last charge = (-1)^N times first charge, with equal masses (`chain`).
7. The sign of the charges at the two ends then fixes the parity of N (`same_sign`, `opp_sign`). This gives parts 2 and 3.

## Why the hypothesis is needed
Two eternal electrons at rest form a legitimate `World` with two distinct incoming particles of equal charge, which violates part 3. Without the single line, nothing relates different particles, limits the number of legs, or makes the total number of particles finite.

```lean
/-- The particle comes from the infinite past. -/
def Incoming (w : World) (p : ℕ) : Prop := p ∈ w.particles ∧ w.birth p = ⊥

/-- The particle survives forever. -/
def Outgoing (w : World) (p : ℕ) : Prop := p ∈ w.particles ∧ w.death p = ⊤

/-- An end at infinity: `(p, false)` in the past, `(p, true)` in the future. -/
def IsLeg (w : World) (x : ℕ × Bool) : Prop :=
  (x.2 = false ∧ Incoming w x.1) ∨ (x.2 = true ∧ Outgoing w x.1)

/-- At most two legs; two legs force a finite history with definite parity. -/
def Result (w : World) : Prop :=
  (∀ x y z : ℕ × Bool, IsLeg w x → IsLeg w y → IsLeg w z → x = y ∨ y = z ∨ x = z) ∧
  (∀ p q : ℕ, Incoming w p → Outgoing w q →
    w.charge q = w.charge p ∧ w.mass q = w.mass p ∧ Finite w.particles ∧
      Odd (Nat.card w.particles) ∧ (p = q → Nat.card w.particles = 1)) ∧
  (∀ p q : ℕ, p ≠ q →
    ((Incoming w p ∧ Incoming w q) ∨ (Outgoing w p ∧ Outgoing w q)) →
    w.charge q = -w.charge p ∧ w.mass q = w.mass p ∧ Finite w.particles ∧
      Even (Nat.card w.particles))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES:

**Match.**
- Part 1 is the first conjunct of `Result`: any three legs contain a coincidence, so there are at most two. An immortal particle counts as two legs through the Bool tag.
- Part 2 is the second conjunct: equal charge and mass, finite, odd, and p = q gives cardinality 1.
- Part 3 is the third conjunct: distinct p and q, both incoming or both outgoing, gives opposite charge, equal mass, finite and even.
- "Never created" is `birth = ⊥` and "never annihilated" is `death = ⊤`. `birth_lt_death` rules out the degenerate cases (birth = ⊤, death = ⊥).
- "Parity of all pairings" is loose. `Result` gives the parity of the particle number N. On the open line the number of joints is N − 1, so its parity follows.
- The remarks about what `World` permits are commentary. The two-static-electrons counterexample is correct and is `twoElectrons`. `World` imposes no relation between particles and no bound on legs.

**From the wild part.**
- `World` alone assumes no pairing, common mass, common charge or finiteness. `twoElectrons` violates the third conjunct.
- The single line is what is used. Weakening it to several zigzag lines that each obey `Joined` breaks the global leg bound, the total parity, and the finiteness of all history (for example, a two-leg line plus an unrelated closed or infinite line). "Every particle is on the same line" is therefore needed in full and is not instantiated on one pair.
- Charge reversal and mass equality at a joint sit inside `Joined`, so they belong to the hypothesis (same particle, reversed in time), not to the background.
- The conclusion concerns asymptotic particles and total particle number, neither of which appears in the hypothesis, so it is not a restatement.

**Strongest objections, which did not change the verdict.**
- The mathematical core is elementary: a path has at most two ends, an integer interval with a least and a greatest element is finite, and signs alternate along it.
- Timelike motion, spatial positions and local finiteness seem to play no role in the described proof. The spacetime structure enters mainly through joints occurring at finite coordinate times.
- Finiteness uses the choice to index segments by an integer interval. This is a fair formalization of one connected line, since a line reaching infinity does not come back.
- The result is shallow but is a real consequence of the hypothesis.
- The result is physically remote. The observed universe, with its many electrons and few positrons, already conflicts with the hypothesis.

**Novelty.**
- I ran two web searches: one on the single zigzag world line with electron-minus-positron count, endpoints at infinity and parity of segments, and one on asymptotic incoming/outgoing particles, net charge and finite pair creations. I also queried the Wikipedia article.
- They returned the standard account (equal electron and positron numbers on a time slice, the missing-positron objection, "hidden within protons"). They also returned Stueckelberg-type pair-creation world lines and Kassandrov-type single-worldline algebraic dynamics.
- None of the search summaries stated the two-leg bound, finiteness from two legs, or the odd/even total count. I did not read the arXiv papers in full.
- The known slice statement (roughly equal numbers of electrons and positrons) is a close relative but concerns counts at one time, not all of history. The search was limited, and an argument this simple could be folklore.

Sources:
- [One-electron universe (Wikipedia)](https://en.wikipedia.org/wiki/One-electron_universe)
- [PBS: The One Electron Universe](https://www.pbs.org/video/the-one-electron-universe-i1nqof)
- [Pair production in classical Stueckelberg-Horwitz-Piron electrodynamics](https://arxiv.org/pdf/1604.01625)
- [Algebraic roots of Newtonian mechanics: correlated dynamics of particles on a unique worldline](https://arxiv.org/pdf/1211.7002)
- [Algebraic dynamics on a single worldline: Vieta formulas and conservation laws](https://arxiv.org/pdf/1402.6158)
- [Physics Forums: The One Electron Universe suggested by Wheeler](https://www.physicsforums.com/posts/7311534/)

## 9pm verification (clean Lean rebuild + separate agent)
Clean rebuild, axiom gate and kernel replay passed.

Blind reading:
I read this by hand and did not compile it. Imports, `open`s and any needed `noncomputable` markers are not shown.

**Headline points**
- The only theorems proved are `static_not_joined`, `sat` and `notAlways`. `Result` is only a definition. **Nothing here states or proves `Hypothesis w → Result w`.**
- The closed disjunct of `Hypothesis` is logically redundant.
- An "open" line may start or stop at finite events, with no partner there.
- `subluminal` does not force speed < 1. It permits motion at light speed along curved paths.

## `Space3`
ℝ³ with the Euclidean norm. "c = 1" enters only through `subluminal`.

## `World`
A world consists of the following data.

- **`particles`**: a nonempty set of naturals, finite or infinite. `charge`, `mass`, `birth`, `death` and `pos` are total functions on ℕ. Their values at non-members are arbitrary, so two worlds differing only there are different terms.
- **`charge`**: a nonzero real for each member. Nothing in the structure says "electron" or "positron"; that is just the sign. Magnitudes may vary.
- **`mass`**: a strictly positive real for each member, and may vary.
- **`birth`, `death`**: extended reals with `birth p < death p` for each member.
  - So for members `birth ≠ ⊤` and `death ≠ ⊥`.
  - All four combinations of finite or infinite ends are allowed. Zero lifetimes are excluded.
- **`pos`**: defined for all real times, but constrained only on the closed lifetime {t ∈ ℝ : birth ≤ t ≤ death}. Infinite bounds impose nothing.
- **`subluminal`**: for each member and all distinct real s, t in its closed lifetime, ‖pos s − pos t‖ < |s − t|.
  - It is a condition on chords. It implies 1-Lipschitz, hence continuous, on the closed lifetime.
  - It does not bound instantaneous speed strictly below 1. Circular motion at speed exactly 1 satisfies it, because a chord is shorter than its arc. So "timelike" is inaccurate as a pointwise claim; what holds is that any two points on the line are timelike separated.
  - There is no uniform speed bound and no differentiability.
- **`locally_finite`**: for every real R, only finitely many members have some real t in their closed lifetime with |t| ≤ R and ‖pos p t‖ ≤ R.
  - For R < 0 the set is empty, so this is trivial. For R = 0 it concerns only the spacetime origin.
  - Infinitely many particles in total are allowed.

**Not required:**
- Charge conservation.
- Creation or annihilation in pairs: a particle may appear or vanish alone.
- Vertices having at most two particles.
- World lines being disjoint: distinct labels may even have identical trajectories.
- Maximality: an electron may be cut into two labels, one dying at the event where the other is born. The docstring's "maximal pieces" is not enforced.

## `MeetFuture w p q`, `MeetPast w p q`
`MeetFuture`: there is a real t with death p = death q = t and equal positions at t. `MeetPast`: the same with birth.

- Infinite endpoints never meet.
- Both relations are symmetric.
- p = q is allowed: `MeetFuture w p p` holds iff death p is a finite real, and similarly for `MeetPast` and birth.
- Membership in `particles` is not required, so junk data can satisfy them.

## `Joined w p q`
All three conditions hold:
1. charge q = −charge p
2. mass q = mass p
3. Either charge p < 0 and they share a finite death event, or charge p > 0 and they share a finite birth event.

- It is false if charge p = 0. Hence `Joined w p p` is always false.
- It is directed, not symmetric. For members, both directions hold iff charges are opposite, masses are equal, and they share both the birth and the death event.
- Membership is not required here; `Hypothesis` supplies it.
- It does not exclude other particles at the same event.

## `Hypothesis w`
At least one of the following holds.

1. **Open**: there exist I ⊆ ℤ without gaps and a bijection e : I → particles such that for all i, j ∈ I with j = i+1, Joined(e i, e j).
   - I may be finite, half-infinite either way, or all of ℤ. I = ∅ meets the interval condition but cannot biject with a nonempty set.
   - If |I| = 1 the condition is vacuous. So *every* one-particle world satisfies `Hypothesis`, including one whose particle is born and dies alone at finite times.
   - Nothing is required at the endpoints of I. A terminal segment need not reach infinity.
2. **Closed**: there exist n ≠ 0 and a bijection e : ZMod n → particles with Joined(e i, e(i+1)) for all i.
   - n = 0, where ZMod 0 = ℤ, is excluded explicitly.
   - n = 1 is impossible, since it needs a self-join. Odd n is impossible, since signs alternate. So n is even and ≥ 2.
   - n = 2 is an opposite-charge pair sharing both birth and death events.

**(2) implies (1)**: cut the cycle and index by {0,…,n−1}. So `Hypothesis` is equivalent to (1) alone, and the cases are not exclusive.

Consequences: all members have the same mass and the same |charge|, and charge signs alternate along the index. The ordering is only asserted to exist. It need not be unique, and e need not respect time or label order.

## `static S` and the two examples
For any nonempty finite S ⊆ ℕ, this is the world with particles S. *Every* natural, member or not, has charge −1, mass 1, birth ⊥, death ⊤ and constant position (p, 0, 0). Distinct labels give distinct points. `oneElectron` is S = {0} and `twoElectrons` is S = {0, 1}.

## Theorems
- **`static_not_joined`**: for every such S and *all* naturals p, q (members or not, equal or not), `Joined` fails. The reason is only that −1 ≠ 1.
- **`sat`**: at least one world satisfies `Hypothesis`. The witness is `oneElectron` with I = {0}, where the joining condition is vacuous. It exhibits no join.
- **`notAlways`**: at least one world fails `Hypothesis`. The witness is `twoElectrons`.

Together these say only that `Hypothesis` is neither unsatisfiable nor always true.

## `Incoming`, `Outgoing`, `IsLeg`
`Incoming p`: p is a member with birth ⊥. `Outgoing p`: p is a member with death ⊤. These refer to coordinate time, not the direction of line traversal.

`IsLeg (p, false)` means `Incoming p`, and `IsLeg (p, true)` means `Outgoing p`. An eternal particle contributes **two** legs.

## `Result w`
The conjunction of:

1. **At most two legs**: among any three legs x, y, z, at least two are equal. Zero or one leg is allowed. This counts legs, not particles.
2. **For all p, q with p incoming and q outgoing**: equal charge (sign and magnitude), equal mass, finitely many particles, an odd number of them, and if p = q then exactly one.
   - p = q is allowed, so *any eternal particle forces it to be the only particle*.
   - `Finite` is redundant here: `Nat.card` of an infinite type is 0, which is not odd.
3. **For all p ≠ q, both incoming or both outgoing**: opposite charge, equal mass, finitely many particles, and an even number of them.
   - `Finite` is essential here, since an infinite type has junk cardinality 0, which is even. With p ≠ q, the number is at least 2.
   - Since charges are nonzero, "opposite" is nondegenerate.

Clauses 2 and 3 each require two distinct legs, so with zero or one leg `Result` is vacuously true. In that case it says nothing about particle number, charges or masses.

## How they relate (my check, not in the code)
- **`Hypothesis → Result` is true.** Having a predecessor makes an electron's birth, or a positron's death, finite. Having a successor makes an electron's death, or a positron's birth, finite. So each leg sits at the entry end of the minimum of I or the exit end of the maximum, at most one at each. Two legs therefore make I finite, and sign alternation gives the parity, charge and mass claims. A world satisfying the closed disjunct has no legs.
- **The converse is false.** Two unrelated particles, each with finite birth and death and never meeting, satisfy `Result` vacuously but fail `Hypothesis`.
- **`Result` is not trivial.** `twoElectrons` has four legs, violating clause 1. `oneElectron` satisfies `Result`.

Referee:
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES:

**MATCH.** Each numbered English claim matches a clause of `Result`.
- Part 1 is clause 1. It counts legs, and an immortal particle counts twice, as the English says.
- Part 2 is clause 2, including p = q giving exactly one particle.
- Part 3 is clause 3. `Finite` is stated separately, so "even" is not the `Nat.card` = 0 artefact of an infinite type.
- "Fixed parity" in the title must be read as fixed by the type of the two legs: one past and one future gives odd, two on the same side gives even. The body says this.
- "Parity of all pairings" is the parity of the number of joints, N − 1. It is a fair gloss, not an extra claim. With two legs, every finite endpoint lies at a joint.
- "Pairings" means joints of the line. The model does not enforce vertex rules independently.
- "Never created" is encoded as birth = ⊥, as the text says.
- With zero or one leg, clauses 2 and 3 are vacuous. The English does not claim otherwise.
- The side remarks hold. `World` permits infinitely many particles and any number of legs, and two static electrons violate part 3 (and parts 1 and 2).

**FROM_WILD.**
- `World` alone imposes no relation between particles, and `twoElectrons` refutes `Result`.
- The full bijection of all particles with one chain is used. Uniqueness of the first and last segments bounds the legs. Having both ends makes the whole history finite. Alternation along the line gives the charge relation and parity, and transport along it gives equal mass.
- Ordinary local pair creation and annihilation with several lines would not give these conclusions.
- Objections considered:
  - The mathematics is elementary: a path has two ends, and alternating signs give parity.
  - Part 1 is close to "a line has at most two ends".
  - ℤ-indexing helps with finiteness. It is the natural meaning of "successive segments" of one line, and local finiteness supports it: a connected compact stretch has finitely many segments.
  - The closed disjunct is redundant, and terminal segments may end at finite events. Both only weaken the hypothesis and do no harm.
- Finiteness and parity of the whole history from two asymptotic legs are consequences, not restatements. The result is modest but rests on the single line.

**NOVELTY.**
- Four searches covered: a single zigzag line with asymptotic ends, electron-minus-positron count and parity; open versus closed line and excess electrons; world-line topology, parity and finite history on arXiv; and start or end at infinity with counts differing by one.
- No source states the two-leg theorem with charge and mass matching, finite total history and odd/even total particle number.
- Closest items:
  - https://www.physicsforums.com/threads/what-happened-to-wheelers-single-electron-idea.632757/ ,  as summarised by the fetch tool, a poster says an uncut line has "either zero or two open ends". This is the germ of part 1 only; nothing on finiteness or parity was reported.
  - https://en.wikipedia.org/wiki/One-electron_universe ,  gives the electron/positron imbalance; nothing on ends, finiteness or parity.
  - https://arxiv.org/pdf/1211.7002 and https://arxiv.org/pdf/1402.6158 ,  algebraic dynamics on a unique worldline. Seen only through search summaries, which show no such theorem. Not read in full.
  - https://www.researchgate.net/publication/399952065_The_Mathematical_Universe_A_Unified_Framework_for_Cosmological_Boundary_Conditions_Riemann_Zeros_and_One-Electron_Topology ,  claims "topological stability of a one-electron worldline". The fetch returned 403, so its content is unchecked.
- NOT FOUND applies to the combined statement. The idea behind part 1 is folklore.
