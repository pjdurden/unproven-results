# Precision certifies a minimum number of yes/no acts

- Hypothesis: #84 It from bit ([file](../../hypotheses/084-it-from-bit.md))
- Date: 2026-11-24
- Status: REJECTED by the AI check
- Novelty: see check

## Hypothesis assumed

I fix this formulation of "it from bit":

- **H1 (binary).** The determinate content of any physical quantity is a function of a finite list of registered yes/no answers. An event with more than two outcomes is not primitive: it is a tree of successive yes/no answers.
- **H2 (nothing behind the answers).** No sharper value lies behind the list. The smallest error with which the list fixes a quantity is therefore the indeterminacy of that quantity itself, not an observer's ignorance.

## Result

Let an experiment involve M identically prepared, separately questioned systems. Each is described by D independent real parameters θ, with invertible single-copy quantum Fisher matrix F_Q(θ). Let each system yield at most m answers. Questions may depend adaptively on all earlier answers. Let V be the covariance matrix of any locally unbiased reading of θ from the answers, and define the dimensionless indeterminacy

W = Tr(F_Q V).

Then

**W ≥ D² / [ M min(2^m − 1, D) ].**  (1)

Inverted, for W > D/M (at equality, m ≥ log2(1 + D)):

**m ≥ log2( 1 + D²/(M W) ).**  (2)

Three consequences follow.

- **One answer per system (m = 1).** W ≥ D²/M, whatever the Hilbert-space dimension. For pure d-level states D = 2(d − 1), so W ≥ 4(d − 1)²/M. This is tight locally (step 7).
- **Hidden-bit witness.** Ordinary measurements in randomly chosen d-outcome bases reach W = 4(d − 1)/M on pure states. By (2), each such event must contain at least log2 d answers, so at least ceil(log2 d) in a fixed-depth description. This follows from precision alone, without inspecting the detector.
- **Birth of parameters.** If M(2^m − 1) < D, not all D parameters can be locally determinate. With m = 1, each answer brings at most one new independent continuous parameter into determinacy.

## Why it matters

Under H, "how many bits made this fact?" should have an operational answer. Equation (2) gives a lower bound computed from observed precision. It also shows that splitting the world into one-answer events has a definite price: the m = 1 floor for pure d-level states is d − 1 times the precision reached with d-outcome events.

Concrete test: a four-level system has D = 6.

| Description of each event | W |
|---|---|
| One answer (floor) | 36/M |
| Random four-outcome bases (attained) | 12/M |
| Quantum Cramér-Rao bound, any number of answers | 6/M |

If unbiased estimation reaches 12/M, any claim that each event registered only one bit is refuted. A minimum of two bits is certified.

## Logic

1. **Answer tree.** By H1, questioning one system with at most m answers is a binary tree with K ≤ 2^m leaves. Quantum mechanics assigns each leaf x a POVM element E_x, with p_x = Tr(ρ_θ E_x).

2. **Rank bound.** The Fisher matrix of one system's answers is F = Σ_x (∇p_x)(∇p_x)^T / p_x. Since Σ_x p_x = 1, we have Σ_x ∇p_x = 0. The K gradients therefore span at most K − 1 dimensions, so rank F ≤ min(2^m − 1, D).

3. **Size bound.** The Braunstein-Caves inequality gives F ≤ F_Q as matrices. Hence G = F_Q^(-1/2) F F_Q^(-1/2) has all eigenvalues in [0, 1].

4. **Trace bound.** A matrix with eigenvalues in [0, 1] has trace at most its rank, so Tr G ≤ min(2^m − 1, D).

5. **Many systems, with adaptivity.** The chain rule for Fisher information gives F_tot = Σ_k E[F_k | earlier answers]. The copies are independent, so conditioning only selects which tree is used on copy k. Step 4 holds for every choice, so G_tot = F_Q^(-1/2) F_tot F_Q^(-1/2) satisfies Tr G_tot ≤ M min(2^m − 1, D).

6. **Indeterminacy.** If F_tot is singular, no locally unbiased reading of all D parameters exists, which is the third consequence (rank F_tot ≤ M(2^m − 1) for a fixed set of questions). For adaptive questions, F_tot is an average over histories and may have larger rank, so there the rank statement is made along each realized history, where the sum of the M conditional matrices has rank at most M(2^m − 1). Equation (1) needs no such distinction. If F_tot is invertible, Cramér-Rao gives V ≥ F_tot^(-1), so W ≥ Tr(G_tot^(-1)). Cauchy-Schwarz gives Tr(G^(-1)) Tr(G) ≥ D². Combining this with step 5 gives (1), and (2) is algebra. By H2, W is the indeterminacy of the quantity itself.

7. **Tightness at m = 1 for pure states.** Near a reference state ψ, choose D = 2(d − 1) tangent vectors e_j orthogonal to ψ: a complex orthonormal basis of the complement of ψ, together with i times that basis. Ask "is the system in φ_j = cos α ψ + sin α e_j?" with 0 < α < π/2. For ψ_θ = cos θ ψ + sin θ e_j, p = cos²(θ − α), so the Fisher information is 4, equal to the quantum value. In the other tangent directions the first-order change of p is proportional to Re⟨e_j|δ⟩ and vanishes. Asking each question M/D times gives F_tot = (M/D) F_Q, so the local bound is W = D²/M, saturated in the usual asymptotic sense.

8. **Random d-outcome bases.** For a basis in which every p_x > 0, step 2 gives rank d − 1. A pure state measured in such a basis has G equal to a rank d − 1 projector: the real part of the suitably phased tangent amplitudes is fully registered and the imaginary part is not. Averaging over Haar-random bases is isotropic, so G averages to 1/2 times the identity, and W = D/(M/2) = 4(d − 1)/M. Inserting this in (2), D²/(MW) = d − 1 and m ≥ log2 d.

**Checks**

- *Dimensions.* F_Q has units 1/θ² and V has units θ², entry by entry. W, M, D and m are dimensionless.
- *Limit m → ∞.* Equation (1) becomes W ≥ D/M, the ordinary quantum Cramér-Rao bound.
- *Limit D = 1.* All m give W ≥ 1/M: one binary question already suffices for one parameter.
- *Qubit, d = 2.* The m = 1 and two-outcome values agree, W = 4/M, so (2) gives m ≥ 1, as it must.
- *Existing bounds.* For d-outcome events, the Gill-Massar inequality Tr G ≤ d − 1 agrees with step 4 at d = 2^m. The result lies within quantum mechanics, so it conflicts with no tomography data. It constrains only how many answers those data must contain.

## Where the hypothesis is used

- **H1** enters at step 1. It forces every event to be a finite binary tree, so precision becomes a bound on the number of yes/no acts. Without H1, a four-outcome or continuous-outcome event could be primitive: the rank inequality would survive as a statement about outcomes, but (2) would not count anything that must exist.
- **H2** enters at step 6. Without it, W bounds only an observer's knowledge. With it, parameters in unqueried directions are not merely unknown but indeterminate.

The inequality itself is standard-quantum mathematics. Its reading as a count of constitutive acts and a limit on existence is what requires the hypothesis.

## Extra inputs

- Born rule and POVM description of answers: **assumed** (compatible with H, not derived from it).
- Braunstein-Caves inequality F ≤ F_Q: **standard**.
- Classical Cramér-Rao bound and Fisher chain rule: **standard**.
- Gill-Massar inequality: **standard**, used only as a check.
- Smooth model, invertible F_Q, locally unbiased readings: **assumed** (regularity).
- M independent identical copies, questioned separately: **assumed**. Collective questioning with A answers in total gives instead W ≥ D²/[M min(2^A − 1, D)], a weaker constraint per answer.
- m is the maximum number of answers on any branch; an average-length version is not claimed: **assumed**.
- Pure states, large M and a vanishing fraction of copies spent locating the reference state: **assumed**, only for the attained values in steps 7 and 8.

## Weakest step

The weakest step is the identification in step 6 of minimal statistical error with indeterminacy of the quantity (H2). Cramér-Rao concerns repeated hypothetical answer lists at fixed θ, whereas under H the fixed θ is itself only an idealization, the parameter of the long-run answer statistics. I treat θ as that idealization and do not derive it from a single finite list. A reader who rejects this step keeps (1) as an estimation bound and, given H1, (2) as a bit-counting bound, but loses the claim about what exists.

A secondary limit is that (2) is only a lower bound. It cannot show that an event contains no further answers, and biased estimators using prior information fall outside it. I have not seen (2) stated as a witness for constitutive yes/no acts, but its ingredients are known and I have not made a literature search.

## Check report (separate AI call)
VERDICT: INVALID
NOVELTY: NOT FOUND
NOTES:

I derived everything below by hand and ran no numerical checks. Bound (1) survives as an estimation inequality. Two headline consequences are false as stated, and step 5 has a gap.

**Fatal error 1: "Birth of parameters" is false under the submission's own definitions**

- The result allows adaptive questions and defines determinacy through locally unbiased readings and W. It then claims, without restriction, that if M(2^m − 1) < D, not all D parameters can be locally determinate, and that at m = 1 each answer adds at most one parameter.
- Counterexample: a qubit ρ = (1 + r·σ)/2 near r = 0, with D = 3, F_Q = 1, M = 2 and m = 1, so M(2^m − 1) = 2 < 3.
  - Measure σ_x on copy 1, giving a = ±1. If a = +1, measure σ_y on copy 2. If a = −1, measure σ_z. Call the second answer b.
  - Then F_tot = diag(1, 1/2, 1/2), which is invertible.
  - Use the readings x̂ = a, ŷ = 2b·1[a = +1], ẑ = 2b·1[a = −1].
  - Their means are r_x, (1 + r_x) r_y and (1 − r_x) r_z. All three are locally unbiased at r = 0.
  - W = 1 + 2 + 2 = 5, which satisfies (1): W ≥ 9/2. All three parameters have finite W from two answers, so the consequence fails.
- Step 6 notices that adaptive F_tot may have larger rank, then retreats to a rank statement "along each realized history". This does not rescue the claim:
  - No Cramér-Rao bound attaches to one realized history, since nothing random remains once the history is fixed.
  - Singularity of the sum of conditional matrices along one history does not exclude the locally unbiased reading above.
  - H2 as stated uses the error of the reading, which is finite here. Replacing it with a per-history criterion changes and strengthens the hypothesis.
- The general rank limit for adaptive lists is 2^(total answers) − 1. Here that is 3, and it is saturated. The limit M(2^m − 1) holds only for a fixed set of questions.

**Fatal error 2: the witness is over-claimed**

- The submission says "By (2), each such event must contain at least log2 d answers". But m is defined as the maximum over branches, and "an average-length version is not claimed". Formula (2) therefore bounds only the longest branch.
- Counterexample: d = 3 with the tree "outcome 1?", then "outcome 2?". It has three leaves of depths 1, 2 and 2. Events ending on leaf 1 contain one answer, and 1 < log2 3 ≈ 1.585. The reading reproduces the full three-outcome data and W.
- For d = 4 with depths 1, 2, 3 and 3, some events contain one answer. So "a minimum of two bits is certified" holds only for the maximum depth, not per event. The added phrase "ceil(log2 d) in a fixed-depth description" is correct, but the unqualified sentence before it is not.
- If depth varies by copy, the trace bound constrains only the sum over copies of min(2^{m_k} − 1, D). It cannot certify any particular event.

**Step by step**

1. *Tree.* K ≤ 2^m leaves is correct. A uniform finite maximum depth, the Born rule and POVMs are additions to the hypothesis, as the submission largely states.
2. *Rank ≤ K − 1.* Correct when all p_x > 0. Outcomes with p_x = 0 need a regularity condition.
3. *F ≤ F_Q.* Braunstein-Caves exists and is applied correctly.
4. *Trace ≤ rank.* Correct.
5. *Adaptivity: gap.* The chain rule over copies, with conditioning that "only selects which tree is used on copy k", covers copies finished one after another. The statement allows dependence on all earlier answers, so copies may be interleaved (1, then 2, then 1 again). The tree on copy 1 then depends on later copies' answers, and the step does not apply.
   - Repair: score increments are martingale differences, so F_tot = Σ_k E[s_k s_kᵀ]. At fixed θ, the other copies' answers act on copy k as θ-independent randomness. By pre-sampling, the strategy on copy k is a mixture of depth-m trees, and the bound follows. The submission does not give this argument.
6. *Indeterminacy.* Cramér-Rao and Cauchy-Schwarz are correct, so (1) follows once step 5 is repaired. The inversion to (2) is correct for W > D/M. The rank consequence fails (error 1).
7. *Tightness.* Correct: p = cos²(θ − α) gives F = 4 = F_Q along e_j, and the other tangent directions have zero gradient. It requires M to be a multiple of D, or asymptotics.
8. *Random bases.* Correct: G is a rank d − 1 real projector and its Haar average is 1/2 times the identity, so W = 4(d − 1)/M asymptotically.

**Checks**

- *Dimensions:* consistent.
- *m → ∞:* gives D/M, correct.
- *D = 1:* gives 1/M, correct.
- *d = 2:* correct.
- *d = 4:* 36/M, 12/M and 6/M follow from the formulas. However, 6/M is not attainable by separate measurements, because Gill-Massar gives D²/[M(d − 1)] = 12/M. The table does not say so.
- *Collective remark:* the stated inequality is correct.

**Use of the hypothesis and triviality**

- The inequality is standard quantum mathematics, as the submission admits. The hypothesis only relabels leaves as "constitutive acts".
- A d-outcome measurement already needs maximum depth at least ceil(log2 d) by leaf counting, which is the witness's value in its worked example. The remaining content is inferring this from W. That also requires known M, a known model and F_Q, separate copies and verified local unbiasedness, so "from precision alone" is too strong.

**Extra assumptions needed, separate from the hypothesis:** Born rule and POVMs; smooth model with invertible F_Q; p_x > 0; local unbiasedness; known M independent identical copies; no collective measurement; uniform maximum depth; fixed questions (for the rank claim); fixed depth (for a per-event bit count); large M and pure states (for attainment).

**Searches:** four web searches: rank/trace Fisher bounds by number of outcomes and Gill-Massar; two-outcome tomography limits; Fisher information under b-bit constraints; "it from bit" with answers certified by estimation precision. I relied on search results and did not read the papers in full. I did not find (1) and (2) together as a bit-count witness, but the ingredients are known. Absence from four searches is weak evidence of novelty.

**Closest prior work:**
- Gill-Massar bound Tr(F_Q⁻¹F) ≤ d − 1 and trade-offs: https://arxiv.org/pdf/2504.09490 ; https://arxiv.org/pdf/1406.6898 ; https://arxiv.org/pdf/2002.05961
- Outcome counts for Fisher-symmetric pure-state measurements: https://arxiv.org/pdf/1709.06112 ; https://ar5iv.labs.arxiv.org/html/1507.06904 ; https://arxiv.org/html/2412.04555v1
- Classical analogue, Fisher information from k-bit samples, including interactive protocols: https://arxiv.org/pdf/1902.02890 ; https://arxiv.org/pdf/2402.01895
- Recent Gill-Massar-type extension: https://arxiv.org/abs/2609.23020
- Wheeler source: https://philarchive.org/archive/WHEIPQ
