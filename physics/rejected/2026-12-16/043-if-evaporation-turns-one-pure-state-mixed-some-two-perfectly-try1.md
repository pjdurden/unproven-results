# If evaporation turns one pure state mixed, some two perfectly distinguishable infalling states become impossible to tell apart with certainty

- Hypothesis: #43 Black holes really destroy information ([file](../../hypotheses/043-black-holes-really-destroy-information.md), [Lean](../../formal/H043.lean))
- Date: 2026-12-16
- Status: REJECTED
- Lean: [043-if-evaporation-turns-one-pure-state-mixed-some-two-perfectly-try1.lean](043-if-evaporation-turns-one-pure-state-mixed-some-two-perfectly-try1.lean)

## Result

Consider any world where collapse plus evaporation is linear, conserves probability and sends states to states. Suppose that in this world at least one pure state comes out mixed. Then there are two normalised, orthogonal infalling states ψ and φ such that:

- Before collapse, a yes/no measurement tells ψ from φ with zero error.
- After evaporation, no yes/no measurement on the radiation tells them apart with zero error. This covers general measurements with operators M and N satisfying M†M + N†N = 1 and any number of output dimensions, not only projective ones.

The hypothesis concerns a single input and the purity of its output. The conclusion concerns a pair of inputs and every possible measurement on their outputs. The pair need not contain the state that became mixed. For example, in dimension 3, e0 can be sent to an even mixture on two levels while e1 and e2 are both sent to the third level. The output of e0 is then perfectly distinguishable from that of every state orthogonal to e0, and the confusable pair is e1 and e2.

## How it follows from the hypothesis

1. Assume the conclusion fails, so every orthogonal pair of infalling states stays perfectly distinguishable after evaporation.
2. Let A be a positive matrix with Tr(M A M†) = 0. Positivity of Tr(X A X†) at X = M - t M A, for all real t, forces Tr(M A (M A)†) ≤ 0, so M A = 0 (`real_aux`, `expand`, `mul_eq_zero_of_trace`).
3. If M, N distinguish outputs ρ and σ without error, step 2 gives N ρ = 0 and M σ = 0. Inserting M†M + N†N = 1 between them gives ρ σ = 0 (`orth_of_dist`).
4. Take the state ψ from the hypothesis and extend it to an orthonormal basis of the n-dimensional space (`extend`). By steps 1 and 3, the n output states have pairwise zero products.
5. Each output has trace 1, so it has a nonzero column. These n columns are mutually orthogonal and nonzero, so they form an invertible n by n matrix V (`purity_of_orth`).
6. The output of ψ annihilates every column of V except its own, so it has the form a(i) b(j). Its trace is 1, so the trace of its square is also 1.
7. The purity of the output of ψ is therefore 1, contradicting the hypothesis that it is less than 1 (`main`).

The mechanism is a lack of room. A mixed output occupies at least two dimensions, so n outputs cannot all fit into n dimensions without overlapping.

## Why the hypothesis is needed

The other assumptions (linearity, probability conservation, positivity) do not give the result. In the qubit world with trivial evolution, they all hold and every distinguishable pair stays distinguishable, so Result fails. This is `needs`. In the proof, the wild claim enters in step 7: without an output of purity below 1 there is no contradiction.

The converse is not claimed. A map sending every state to one fixed pure state also makes states confusable, yet it produces no mixed output from a normalised pure input.

```lean
open Matrix
open scoped ComplexOrder

/-- Two states can be told apart with zero error by a single yes/no measurement.
The measurement has operators `M` (yes) and `N` (no) with `M†M + N†N = 1`, and the
probability of yes on a state `τ` is `Tr(M τ M†)`. Zero error means that "no" never
occurs on `ρ` and "yes" never occurs on `σ`. -/
def Distinguishable {n : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ (m : ℕ) (M N : Matrix (Fin m) (Fin n) ℂ),
    Mᴴ * M + Nᴴ * N = 1 ∧ (N * ρ * Nᴴ).trace = 0 ∧ (M * σ * Mᴴ).trace = 0

/-- Some two orthogonal pure states are perfectly distinguishable before collapse, but
no measurement on the final radiation distinguishes them perfectly. -/
def Result (w : World) : Prop :=
  ∃ ψ φ : Fin w.n → ℂ,
    star ψ ⬝ᵥ ψ = 1 ∧ star φ ⬝ᵥ φ = 1 ∧ star ψ ⬝ᵥ φ = 0 ∧
    Distinguishable (pureState ψ) (pureState φ) ∧
    ¬ Distinguishable (w.evap (pureState ψ)) (w.evap (pureState φ))
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH**
- The core sentence agrees with `Result`: a normalised orthogonal pair, distinguishable before collapse, with no zero-error yes/no measurement afterwards, for any M, N and any m.
- The stated scope is too wide. The claim covers "any world where collapse plus evaporation is linear, conserves probability and sends states to states". "Why the hypothesis is needed" again lists only linearity, probability conservation and positivity.
- The assumption that carries the proof is missing from both lists: input and output spaces have the same finite dimension n. It shows up only in the proof sketch ("n outputs cannot all fit into n dimensions").
- Without it the claim is false. The map ρ ↦ ρ ⊗ I/2 is linear, trace-preserving and positive, and it sends every pure state to a mixed one. Yet it keeps every orthogonal pair perfectly distinguishable.
- The same counterexample works on a single infinite-dimensional space, using H ⊗ C² ≅ H. That matters because real black-hole asymptotic state spaces are infinite-dimensional.
- This can be fixed by stating the equal finite dimension in the headline and the assumptions. As written, the English says more than Lean proves.

**FROM_WILD** (a judgement call, and the closest of the three)
- In favour of YES: the hypothesis is formally needed. `unitaryWorld` satisfies the modelling assumptions and violates `Result`. The purity condition is used in the contradiction, and the confusable pair need not include the state that became mixed.
- Against: in this model, `Result` amounts to "the evolution is neither unitary nor antiunitary".
  - If `Result` fails, all orthogonal pairs stay orthogonal, so every pure input has a pure output.
  - By the standard classification, the map is then unitary, antiunitary or constant, and a constant map is excluded for n ≥ 2. The converse is immediate.
- The hypothesis already says "so quantum evolution is not unitary", under the title "really destroy information". `Result` restates that in the language of distinguishability.
- Purity below 1 only serves to rule out unitarity. Any other non-unitary map, such as a constant pure output for n ≥ 2, gives the same conclusion. Nothing specific to pure-to-mixed evolution, or to black holes, survives in it.
- The rest is a general theorem about positive maps. Under the "if unsure, answer NO" rule, this is NO.

**NOVELTY**
- **Direct hit:** "Flatness-Preserving Operations", https://arxiv.org/html/2608.30697
  - It defines orthogonality-preserving channels by ρσ = 0 ⇒ E(ρ)E(σ) = 0, in finite dimension.
  - Theorem 2 says they all have the form E(ρ) = V(ρ ⊗ σ)V†. It then remarks that when H₁ = H₂ "the only OPOs are the set of unitary operations".
  - The contrapositive is essentially this result: a channel with a mixed output from a pure input is not unitary, so it breaks some orthogonal pair. The ρ ⊗ σ form is also the counterexample used above.
  - It cites Winter and Zacharias (2009), "Completely positive maps of order zero", as a possible more general route.
- **Remaining difference:** that theorem is for completely positive maps, while the submission assumes only positivity. This is a small technical extension with an elementary dimension count.
- **Related work, seen only in search summaries:** https://arxiv.org/pdf/1602.04968 and https://pdf.arxiv.org/pdf/1303.6624, on positive trace-preserving maps, orthogonality preservation and unitary or antiunitary form. I could not read the theorem text of 1602.04968.
- **Black-hole literature:** I found no paper stating this exact corollary for evaporation. The source, https://arxiv.org/abs/1703.02140, reviews pure-to-mixed evolution, but I could not extract its full text to check for a distinguishability remark. Relabelling a known channel theorem as "evaporation" does not make it new.

**Searches run**
- Positive trace-preserving maps preserving orthogonality, and unitary or antiunitary form.
- Orthogonality-preserving or zero-error channels with equal input and output dimension.
- Black-hole information loss, the superscattering operator and loss of distinguishability.
- Unruh–Wald with retrodiction and distinguishability.

**Verdict:** not worth keeping as a discovery. It is a correct, tidy formalisation of a known fact about quantum channels, and its physical reading depends on an equal-finite-dimension assumption that the English leaves out.
