# Every enclosed valley at a positive energy level bottoms out at a vacuum of zero or negative energy

- Hypothesis: #18 Stable dark energy is forbidden ([file](../../hypotheses/018-stable-dark-energy-is-forbidden.md), [Lean](../../formal/H018.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [018-every-enclosed-valley-at-a-positive-energy-level-bottoms-out-try1.lean](018-every-enclosed-valley-at-a-positive-energy-level-bottoms-out-try1.lean)

## Result

Take any energy level E > 0 and any field configuration p with V(p) ≤ E. The *valley* of p is everything reachable from p through field space without the potential ever exceeding E. Formally, it is the connected component of {V ≤ E} containing p.

**Claim.** If the valley is bounded (its walls enclose a finite region of field space), then it contains a point q such that:
- q is a lowest point of the whole valley,
- q is a genuine local minimum of V on the full field space,
- V(q) ≤ 0, so q is a Minkowski or anti-de Sitter type vacuum, never a de Sitter one.

In other words, potential walls can confine scalar fields at positive energy only if the same valley also holds a vacuum of zero or negative energy. That vacuum can be reached without crossing the walls. If a valley has no such vacuum, it is not enclosed and extends to infinite field distance.

The hypothesis speaks only about individual points. The result is a global statement about the shape of the landscape: it produces a vacuum, places it in the same connected valley, and fixes the sign of its energy.

## How it follows from the hypothesis

1. **Clopen separation.** In a compact Hausdorff space, the component of a point is the intersection of the clopen sets containing that point. By compactness, any open set containing the component also contains a clopen set around the point (`clopen_nhd`).
2. **Assume the opposite.** Let C be a bounded valley and suppose V > 0 on all of C. Choose a ball strictly containing C, and let K be the part of {V ≤ E} inside the closed ball. K is compact.
3. **Isolate the valley.** The component of p inside K lies in C, so it lies in the open region where V > 0 and the point is strictly inside the ball. Step 1 gives a clopen piece Z of K around p inside that region.
4. **Find a forbidden vacuum.** V attains a minimum over the compact set Z at some m, with V(m) > 0. Points near m with V ≤ E lie in Z, so their energy is at least V(m). Points near m with V > E are higher because V(m) ≤ E. So m is a local minimum of V with positive energy.
5. **Use the hypothesis.** Such an m is forbidden. Hence C contains a point with V ≤ 0 (`exists_nonpos`).
6. **Locate the floor.** C is closed and bounded, hence compact, so V attains its minimum over C at some q. By step 5, V(q) ≤ 0 < E.
7. **The floor is a true vacuum.** Since V(q) < E, a small ball around q stays below E. The ball is connected and meets C at q, so it lies in C. Hence q is a local minimum of V on the whole field space (`floor_exists`).

Steps 2 to 5 need the clopen piece Z because the component C need not be isolated from other pieces of {V ≤ E}. Minimizing over C alone would not give a contradiction.

## Why the hypothesis is needed

Consider one scalar field with V(x) = 3 + x², Mpl = 1, the field at rest at x = 0, and H = 1. This solves the Klein-Gordon and Friedmann equations and describes an eternal de Sitter universe. At level E = 3 the valley of x = 0 is the single point {0}, which is bounded, yet V ≥ 3 everywhere. No vacuum of zero or negative energy exists, so the result fails. The theorem `needs` proves this.

```lean
/-- The valley of `p` at energy level `E`: all field values that can be connected to `p`
inside the region where the potential does not exceed `E`. -/
def valley {n : ℕ} (V : (Fin n → ℝ) → ℝ) (E : ℝ) (p : Fin n → ℝ) : Set (Fin n → ℝ) :=
  connectedComponentIn {x | V x ≤ E} p

/-- Every bounded valley with positive energy level contains a lowest point, which is a
local minimum of the potential on all of field space and has nonpositive vacuum energy. -/
def EnclosedValleysHaveNonposFloor (n : ℕ) (V : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (E : ℝ) (p : Fin n → ℝ), 0 < E → V p ≤ E →
    Bornology.IsBounded (valley V E p) →
    ∃ q, q ∈ valley V E p ∧ (∀ x ∈ valley V E p, V q ≤ V x) ∧ IsLocalMin V q ∧ V q ≤ 0

def Result (w : World) : Prop := EnclosedValleysHaveNonposFloor w.n w.V
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**Verdict:** Not worth keeping. It is a near-restatement of the hypothesis plus textbook topology.

**MATCH**
- The English and the Lean agree on the valley (the connected component of {V ≤ E} containing p), E > 0, V(p) ≤ E and boundedness. They also agree that q is the valley's lowest point, a local minimum on all of field space, and has V(q) ≤ 0.
- "If a valley has no such vacuum, it extends to infinite field distance" is just the contrapositive.
- Two phrases are loose but not disqualifying:
  - "Walls can confine scalar fields" is static. Nothing about dynamics or tunnelling is proved.
  - "Minkowski or anti-de Sitter type vacuum" means only a local minimum with V ≤ 0.

**FROM_WILD**
- The hypothesis is logically needed, since V = 3 + x² breaks the Result without it. The Result still adds almost nothing to it.
- **Generic case is one instantiation.** A bounded valley is compact, so V has a minimum q on it.
  - If V(q) < E, q is automatically a local minimum on the full space. This is standard analysis.
  - The hypothesis applied at that one point gives V(q) ≤ 0.
  - The "produced" vacuum and its location come from the extreme value theorem. The hypothesis supplies only the sign.
- **The clopen argument covers only a degenerate case.** It is needed only when V is constant and equal to E on the whole valley. That is a technical edge case, not new physics.
- **The Result gives the hypothesis back for strict minima.**
  - Let m be a strict local minimum with V(m) > 0, and take E = V(m) and p = m.
  - Near m, {V ≤ E} is only {m}, so the valley is {m}, which is bounded.
  - The Result then forces V(m) ≤ 0, a contradiction.
  - So the Result already forbids every strict positive-energy minimum, including every vacuum with all scalar masses positive. Only non-strict (flat-direction) minima escape.
  - It is therefore the hypothesis again, slightly weakened, and not an independent "global" consequence.
- **The physics is unused.** Gravity, Mpl, the Klein–Gordon equations, the Friedmann constraint, φ(t) and H(t) play no role in the Result. It holds for any C² (indeed continuous) function with no positive local minimum. It says nothing about evolving dark energy or any observable.

**NOVELTY**
- I ran three web searches and one abstract fetch. They covered the de Sitter conjecture with bounded sublevel sets, with Morse theory/mountain pass, and the pure-mathematics lemma on compact sublevel components. I worked from search summaries and the abstract, not full papers.
- I did not find this exact statement. That is weak evidence of novelty, because the ingredients are standard:
  - https://arxiv.org/abs/1806.08362: the original conjecture, |∇V| ≥ cV, which forbids de Sitter vacua.
  - https://arxiv.org/pdf/1903.06239: a swampland review that came up in the search. The search summary reports that reviews read the conjecture as forbidding positive local minima.
  - https://arxiv.org/pdf/2303.03536: per the search summary, it shows that when a continuous function's sublevel set has finitely many components, each is a strict setwise local minimum. It also uses "valley" for a path-connected component of a sublevel set. This is close to the mathematics here.
  - https://arxiv.org/pdf/1902.03270: uses connected components of sublevel sets attached to local minima, in work on metastability.
- The absence of an exact match more likely reflects that the statement is an easy corollary than that it is a discovery.
