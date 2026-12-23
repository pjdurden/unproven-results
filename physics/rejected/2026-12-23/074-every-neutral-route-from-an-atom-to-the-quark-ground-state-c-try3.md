# Every neutral route from an atom to the quark ground state crosses the iron energy at a strange composition

- Hypothesis: #74 Strange matter is the true ground state ([file](../../hypotheses/074-strange-matter-is-the-true-ground-state.md), [Lean](../../formal/H074.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [074-every-neutral-route-from-an-atom-to-the-quark-ground-state-c-try3.lean](074-every-neutral-route-from-an-atom-to-the-quark-ground-state-c-try3.lean)

## Result
Take any bound nucleus (Z, A). Take any continuous path of neutral bulk quark-matter compositions. It starts at the atom's own flavour content (yu, yd, ys, ye) = ((A+Z)/A, (2A−Z)/A, 0, Z/A) and ends at any composition that minimises energy over all neutral matter. Every such path passes, strictly inside its interval, through a composition with two properties:
* its energy per baryon is exactly that of ⁵⁶Fe;
* it already contains strange quarks (ys > 0).

So any continuous route of weak flavour changes that turns an atom into the bulk ground state has a break-even point that is degenerate with iron. That point is never reached by two-flavour matter: strangeness has to be present before conversion becomes favourable compared with iron. The statement says nothing about rates or lifetimes.

## How it follows from the hypothesis
1. The hypothesis gives a neutral composition q with energy E(q) < E_Fe.
2. The path ends at a neutral minimiser m, so E(m) ≤ E(q) < E_Fe.
3. The path starts at the atom's composition. By `fe_min` and `atom_stable`, E_Fe ≤ E(Z,A) < E(atom composition).
4. E along the path is continuous, because `quarkE` is continuous and so is the path. By the intermediate value theorem some t in [0,1] has E(γ(t)) = E_Fe.
5. t ≠ 0 because the start is strictly above iron, and t ≠ 1 because the end is strictly below it. So t lies in (0,1).
6. If γ(t) had ys = 0, it would be neutral two-flavour matter, and `ud_unstable` would put it strictly above E_Fe. That contradicts step 4, so ys > 0 there.

## Why the hypothesis is needed
Take the World where all quark matter has energy 940 MeV and all nuclei have 930 MeV. This World satisfies every background axiom. Every composition is a minimiser, so the constant path that stays at the ⁵⁶Fe atom composition is allowed. Along it the energy is always 940 and never equals 930, so the Result fails. The Result is a universal statement about minimisers and does not name any state. It still fails here because the minimum of neutral quark matter is not below iron. Only the wild claim puts it below iron.

```lean
/-- Energy per baryon of quark matter at a packed composition `(yu, yd, ys, ye)`. -/
def Q (w : World) (p : ℝ × ℝ × ℝ × ℝ) : ℝ := w.quarkE p.1 p.2.1 p.2.2.1 p.2.2.2

/-- A packed composition is electrically neutral. -/
def NeutralP (p : ℝ × ℝ × ℝ × ℝ) : Prop := Neutral p.1 p.2.1 p.2.2.1 p.2.2.2

/-- Flavour content of the neutral atom `(Z, A)`. -/
def atomPt (Z A : ℕ) : ℝ × ℝ × ℝ × ℝ :=
  (((A:ℝ) + Z) / A, (2 * (A:ℝ) - Z) / A, 0, (Z:ℝ) / A)

/-- `m` is a ground state of neutral bulk quark matter: it is neutral and minimises the energy
over all neutral compositions. -/
def IsGround (w : World) (m : ℝ × ℝ × ℝ × ℝ) : Prop :=
  NeutralP m ∧ ∀ q, NeutralP q → Q w m ≤ Q w q

/-- Every continuous neutral path from an atom's flavour content to a ground state of neutral
quark matter passes, strictly inside, through a composition with strange quarks whose energy
per baryon equals that of ⁵⁶Fe. -/
def Result (w : World) : Prop :=
  ∀ Z A, w.bound Z A → ∀ γ : ℝ → ℝ × ℝ × ℝ × ℝ,
    ContinuousOn γ (Set.Icc (0:ℝ) 1) →
    (∀ t ∈ Set.Icc (0:ℝ) 1, NeutralP (γ t)) →
    γ 0 = atomPt Z A → IsGround w (γ 1) →
    ∃ t ∈ Set.Ioo (0:ℝ) 1, Q w (γ t) = w.nucE 26 56 ∧ 0 < (γ t).2.2.1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The English matches Result: every continuous neutral path in composition space, from atomPt Z A to a neutral minimiser, has an interior t where Q = E_Fe and ys > 0. The extra framing ("route of weak flavour changes", "break-even point") is interpretation, but it doesn't claim more than Result states.

**FROM_WILD: NO.** The wild part is used once, as a single fact, and the rest is a textbook argument. Hypothesis is used only to say that the minimum energy is below E_Fe. After that:
- The intermediate value theorem on the path, with the start above iron (from `fe_min` and `atom_stable`), gives the iron crossing. Any continuous function going from above E_Fe to below it does this.
- The "contains strange quarks" part comes entirely from the background axiom `ud_unstable`. That axiom says no neutral matter with ys = 0 is at or below E_Fe, so any point with Q = E_Fe has ys > 0. That's an axiom you put in, not a consequence of Bodmer–Witten.

So Result is just "the minimum is below iron" plus the intermediate value theorem plus `ud_unstable`. It's a restatement of the endpoint condition, not something new derived from the wild claim. The notAlways counterexample only shows the hypothesis isn't decorative. It doesn't show it's used in any deep way.

There's also a physics problem. A continuous path through bulk (A → ∞, zero-pressure) compositions is not a physical process. Real conversion needs about A weak decays happening at once or in a row, through finite, non-bulk states. So "break-even point degenerate with iron" has no dynamical meaning, and the authors admit it says nothing about rates.

**NOVELTY: KNOWN.** In substance this is the standard Bodmer/Witten/Farhi–Jaffe (1984) argument:
- Two-flavour quark matter is unstable, so nuclei can't convert by strong interactions alone.
- Strangeness has to be built up by weak interactions before conversion pays off.
- So nuclei are metastable and effectively stable, because the decay needs many simultaneous or high-order weak processes.

Searched for: Farhi Jaffe 1984, strange matter, nuclei metastable, simultaneous weak interactions. The Farhi–Jaffe paper is Phys. Rev. D 30, 2379 (1984). I couldn't read its text, so the many-simultaneous-decays point is confirmed only by the secondary sources below. The specific intermediate-value-theorem phrasing in composition space wasn't in anything I found, but it's a trivial reformulation, not a new result.

Sources:
- [Strangelet (Wikipedia)](https://en.wikipedia.org/wiki/Strangelet)
- [Strangeness in nuclear physics, arXiv:1605.00557](https://arxiv.org/pdf/1605.00557)
- [hep-ph/9810529](https://arxiv.org/pdf/hep-ph/9810529v1)
- [Fermilab Pub-88-058-A](https://lss.fnal.gov/archive/1988/pub/Pub-88-058-A.pdf)
- [Fermilab Conf-91-349-A](https://lss.fnal.gov/archive/1991/conf/Conf-91-349-A.pdf)
- [nucl-th/9611052](https://web3.arxiv.org/pdf/nucl-th/9611052)

Verdict: don't keep it.
