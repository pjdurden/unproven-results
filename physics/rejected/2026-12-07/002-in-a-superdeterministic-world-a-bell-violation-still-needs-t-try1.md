# In a superdeterministic world, a Bell violation still needs truly different quantum measurements on each side

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [002-in-a-superdeterministic-world-a-bell-violation-still-needs-t-try1.lean](002-in-a-superdeterministic-world-a-bell-violation-still-needs-t-try1.lean)

## Result
Assume a world satisfies the superdeterminism hypothesis. Then it contains a Bell test with settings i, i' (Alice) and j, j' (Bob) that satisfy two conditions:

- **CHSH violation:** |E(i,j) + E(i,j') + E(i',j) − E(i',j')| > 2.
- **Different measurements:** the quantum observables for the two settings differ on each side, even after allowing a sign flip. That is, O_A(i') ≠ ±O_A(i) and O_B(j') ≠ ±O_B(j).

Why this matters: in a superdeterministic model the setting *labels* are correlated with the hidden variable. So a different label could, in principle, pick out a different hidden-variable population even when the apparatus is the same. One might then hope to get the violation from relabelling alone: one physical measurement under two labels, or one measurement with its outcomes swapped. The result rules this out. The violation must come from two physically different measurements on each wing.

## How it follows from the hypothesis
1. **The projections add to the identity.** proj O (+) + proj O (−) = 1, and proj(−O) x = proj O (¬x).
2. **The quantum probabilities sum to one.** `bornNum` is additive in each matrix argument, and bornNum ψ 1 1 = Σ ψ̄ψ. Its real part is Σ|ψ|², which is non-zero because ψ ≠ 0. So the four Born probabilities for a pair of settings sum to 1.
3. **Each correlation is between −1 and 1.** The actual statistics obs(i,j,x,y) are ratios of measures, so they are non-negative. By `QuantumStatistics` they equal the Born values, so the four of them sum to 1. Therefore |E(i,j)| ≤ 1.
4. **Relabelling does not change the statistics.** By `QuantumStatistics`, the statistics depend only on the observables. So:
   - if O_A(i') = O_A(i), then E(i',·) = E(i,·);
   - if O_A(i') = −O_A(i), then obs(i',j,x,y) = obs(i,j,¬x,y), so E(i',·) = −E(i,·);
   - the same holds on Bob's side.
5. **Any such coincidence keeps CHSH at or below 2.** In each of the four cases the CHSH sum becomes twice a single correlation: 2E(i,j), 2E(i,j'), 2E(i,j) or 2E(i',j). By step 3, its absolute value is at most 2.
6. **Conclusion.** The hypothesis provides a test e whose settings (i,i',j,j') violate CHSH, and in which `QuantumStatistics` holds. Step 5 then excludes each of the four coincidences.

## Why the hypothesis is needed
The result says that a Bell-violating test exists. A world with no tests at all (Exp = ∅) is a valid `World`, and the result fails there. The hypothesis supplies both the violating test and the quantum statistics that link its correlations to its observables. Without quantum statistics, steps 3 and 4 fail. A superdeterministic hidden-variable model could then show any correlations whatever under a single physical setting, because the label can select the hidden-variable population.

```lean
def Result (w : World) : Prop :=
  ∃ e : w.Exp, ∃ (i i' : Fin (w.test e).mA) (j j' : Fin (w.test e).mB),
    2 < |corr (w.test e) i j + corr (w.test e) i j' + corr (w.test e) i' j -
      corr (w.test e) i' j'| ∧
    (w.test e).OA i' ≠ (w.test e).OA i ∧ (w.test e).OA i' ≠ -(w.test e).OA i ∧
    (w.test e).OB j' ≠ (w.test e).OB j ∧ (w.test e).OB j' ≠ -(w.test e).OB j
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** The English says what Result says: some test has a CHSH violation with O_A(i') ≠ ±O_A(i) and O_B(j') ≠ ±O_B(j). The phrase "two physically different measurements" is a little more interpretive than the formal statement, but it is a fair reading.

**From the wild part.** The proof uses only two parts of the hypothesis: `QuantumStatistics` and the existential `BellViolation`. The superdeterministic parts are never touched: `LocalDeterministic`, `FixedByInitialData` and `¬SettingIndependent`. The English write-up admits this itself ("Without quantum statistics, steps 3 and 4 fail"). What remains is an elementary fact of quantum mechanics. If two observables on one side coincide up to sign, the CHSH sum collapses to 2E, and |E| ≤ 1, so the sum cannot exceed 2. The hypothesis does nothing except supply a violating test that obeys the Born rule. Nothing here depends on superdeterminism.

**Novelty.** This is a weak special case of a standard result. Landau (1987) and Tsirelson showed that a quantum CHSH violation needs non-commuting (incompatible) observable pairs on both sides. If either pair commutes, the inequality holds for every state. The result here only excludes O' = ±O, which is a trivial sub-case of commuting observables, so it is weaker than the known theorem. The model in the file even uses non-commuting Pauli-type observables, as that theorem requires. Searched for "CHSH violation requires non-commuting observables on each side Landau 1987". The search did not find Landau's paper itself; the attribution rests on secondary sources:
- [Maximal violation of Bell inequalities by position measurements](https://ar5iv.arxiv.org/html/0912.3740)
- [arXiv quant-ph/0703134](https://arxiv.org/pdf/quant-ph/0703134)
- [Self-testing of quantum systems: a review](https://arxiv.org/pdf/1904.10042)
- [When Bertlmann wears no socks](https://arxiv.org/pdf/1912.07596)

**Verdict.** Not worth keeping. It is a decorative use of a "wild" hypothesis to restate a textbook bound.
