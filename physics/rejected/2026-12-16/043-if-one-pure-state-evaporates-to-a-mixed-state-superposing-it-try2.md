# If one pure state evaporates to a mixed state, superposing it into any state leaves at most two superpositions that stay pure

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-16
- Status: REJECTED
- Lean: [043-if-one-pure-state-evaporates-to-a-mixed-state-superposing-it-try2.lean](043-if-one-pure-state-evaporates-to-a-mixed-state-superposing-it-try2.lean)

## Result

Setting: the state space has finite dimension n, the same before collapse and after evaporation. Evaporation is any linear map on density matrices that preserves trace and positivity.

Claim: there is a normalised infalling state χ such that, for every vector φ, all the superpositions φ + tχ with t real come out mixed, except for at most two values of t. The bound of two does not depend on the dimension, on φ, or on the details of the evaporation. Away from the two exceptional values the superposition is nonzero, and the conclusion holds for every choice of normalisation and phase.

Information loss therefore cannot be confined to a few special infalling states. Take any state φ that survives as a pure state. Adding χ to it with any sufficiently small nonzero real amplitude gives a state that comes out mixed. States that stay pure can exist, but none of them is stable against a small admixture of χ.

The number two cannot be lowered in general. This is a hand check, not part of the Lean proof. Let a qubit lose its off-diagonal entries, and take χ = (1,1)/√2 and φ = (1,-1)/√2. The line φ + tχ then contains exactly two states that stay pure, at t = 1 and t = -1.

## How it follows from the hypothesis

1. For an output matrix M, define the defect D(M) = (Tr M)² - Tr(M²), taking the real part. On a normalised input, trace preservation gives D = 1 - purity (`defect_normalised`).
2. If M is positive semidefinite, every 2 by 2 principal minor M_ii M_jj - M_ij M_ji is nonnegative. Summing over all i and j gives D(M) ≥ 0 (`defect_nonneg`).
3. The density matrix of φ + tχ is quadratic in t. By linearity the output is also quadratic in t, so its defect is a real polynomial of degree at most 4 (`pure_line`, `lin_line`, `defect_expand`).
4. The coefficient of t⁴ is the defect of the output of χ. Let χ be the state supplied by the hypothesis. Then this coefficient is 1 - purity, which is strictly positive. This is where the wild claim enters.
5. A quartic that is nonnegative everywhere and has positive leading coefficient has at most two distinct real zeros. Suppose it had three, x < y < z. It would factor as (t-x)(t-y)(t-z)L(t), with L linear and increasing. Nonnegativity at the midpoint of x and y forces L ≥ 0 there, and nonnegativity at the midpoint of y and z forces L ≤ 0 there. This contradicts L increasing (`no_three_sorted`, `two_exceptions`).
6. Away from the two zeros the defect is strictly positive. The vector is then nonzero, and rescaling it by c multiplies the defect by |c|⁴, so every normalised version has output purity below 1 (`ne_zero_of_defect`, `mixed_of_defect`).

## Why the hypothesis is needed

Linearity, trace preservation and positivity give only a nonnegative quartic, which may vanish identically. Under unitary evolution it does vanish identically, and every superposition stays pure. The theorem `needs` exhibits a world where the Result fails.

The Result depends on pure states becoming mixed, not merely on evolution being non-unitary. A map sending every state to one fixed pure state is non-unitary for n ≥ 2, yet it violates the Result because no output is ever mixed.

The theorem `reverse` shows that the Result in turn implies that some pure state becomes mixed. So a single instance of information loss already forces the whole pattern of at most two exceptions per line.

```lean
open Matrix
open scoped ComplexOrder

/-- There is a normalised infalling state `χ` such that, for every vector `φ`, all real
superpositions `φ + t χ` evaporate to mixed states, with at most two exceptional values of `t`.
The scalar `c` ranges over all ways of normalising the superposition. -/
def Result (w : World) : Prop :=
  ∃ χ : Fin w.n → ℂ, star χ ⬝ᵥ χ = 1 ∧
    ∀ φ : Fin w.n → ℂ, ∃ a b : ℝ, ∀ t : ℝ, t ≠ a → t ≠ b →
      φ + (t : ℂ) • χ ≠ 0 ∧
      ∀ c : ℂ, star (c • (φ + (t : ℂ) • χ)) ⬝ᵥ (c • (φ + (t : ℂ) • χ)) = 1 →
        purity (w.evap (pureState (c • (φ + (t : ℂ) • χ)))) < 1
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES:

**MATCH. The headline overclaims; the body does not.**
- The title says superposing the state "into any state leaves at most two superpositions that stay pure". `Result` only covers the real line φ + tχ, t ∈ ℝ, for each fixed φ. Quantum superpositions have complex coefficients, and the title does not say "real".
- With complex coefficients the title is false inside the author's own model. This is my hand check, not a Lean proof:
  - Take the qubit map that acts on Bloch vectors as (x,y,z) → (x,y,0). It is linear, trace-preserving and positive, so it is an allowed `World`. It is not completely positive, but the model does not require that.
  - Let χ = e0. Its output is I/2, so the Hypothesis holds. Let φ = e1.
  - Every φ + zχ with |z| = 1 lies on the equator and comes out pure. That is infinitely many pure superpositions, not two.
  - The real line contains only t = ±1, so `Result` itself is not contradicted.
- The "Claim" paragraph does match `Result`: real t, two exceptions, nonzero vector, any normalisation and phase. The small-amplitude remark also follows from it.
- The sharpness example (dephasing, t = ±1) is correct and is labelled as outside Lean.
- Minor: the title identifies χ with the given mixed-output state. `Result` only says some χ exists; the identification comes from the proof.
- Suggested title: "If one pure state evaporates to a mixed state, then on every real line φ + tχ through it at most two states stay pure." With that change I would answer YES.

**FROM_WILD. Yes, with reservations.**
- The modelling assumptions alone give only a nonnegative quartic, which can vanish identically. `Result` fails for unitary evolution.
- The pure-to-mixed assumption supplies the strictly positive t⁴ coefficient, and the argument collapses without it. One mixed output is turned into a statement about every φ, so this is not an instantiation or a special case.
- Reservation 1: by `reverse`, `Result` is logically equivalent to the Hypothesis in this model. It is a stronger-looking form of the same assumption, not an independent consequence. I do not call it a restatement, because the two-exception bound takes a real argument.
- Reservation 2: nothing is specific to black holes. The same statement holds for any noisy channel with equal input and output dimension, such as ordinary decoherence. The mathematics is elementary: a nonnegative quartic with positive leading coefficient has at most two distinct real zeros.

**NOVELTY. I did not find this statement, but close relatives exist.** I ran six searches, covering:
- pure inputs with pure outputs
- superscattering and purity
- linear maps preserving pure states
- the number of pure outputs of qubit channels
- generic inputs becoming mixed in general dimension
- Unruh–Wald and which states stay pure

Nearest prior work, read from search excerpts only (my one attempt to open a paper, 1306.0495, returned unreadable PDF data):
- https://arxiv.org/abs/1306.0495: for qubit channels, the pure-output set is reported as empty, one state, two states, or all states (unitary case only), with circles excluded. This is the closest match, and it covers much of the qubit, completely positive case. It is not the per-line bound in dimension n for merely positive maps.
- https://arxiv.org/abs/1511.05532: describes a qubit channel where only a specific pair of pure states stays pure and every other input comes out mixed.
- https://arxiv.org/abs/math-ph/0611057: covers channels that map all pure states to pure states.
- https://arxiv.org/abs/1703.02140 (Unruh–Wald) and https://arxiv.org/abs/hep-th/9305040 (Page): general background on pure-to-mixed evolution. No such theorem appeared in the excerpts.

NOT FOUND is therefore weak evidence of novelty. A specialist would probably call this an easy exercise or folklore.

**Verdict:** do not keep it as worded. It is worth keeping as a modest lemma once the title is restricted to real lines and the text says it applies to any pure-to-mixed positive map.
