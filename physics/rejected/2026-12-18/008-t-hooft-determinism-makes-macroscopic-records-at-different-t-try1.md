# 't Hooft determinism makes macroscopic records at different times compatible

- Hypothesis: #8 Universe as a cellular automaton ([file](../../hypotheses/008-universe-as-a-cellular-automaton.md), [Lean](../../formal/H008.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [008-t-hooft-determinism-makes-macroscopic-records-at-different-t-try1.lean](008-t-hooft-determinism-makes-macroscopic-records-at-different-t-try1.lean)

## Result
In any world that satisfies the cellular-automaton hypothesis, every pointer observable commutes with every other pointer observable after it has been evolved (Heisenberg picture) through any number of Planck ticks:

  A_k · (U^s)† A_l U^s = (U^s)† A_l U^s · A_k  for all k, l and s ≥ 0.

So any macroscopic quantity read now is compatible with any macroscopic quantity read s ticks later. Taking s = 0 shows that all pointer observables commute with each other at a single time. Measurements of classical records never disturb each other across time, and no uncertainty relation limits them. Within the classical sector, this removes the incompatibility that the Leggett-Garg and Kochen-Specker arguments depend on.

## How it follows from the hypothesis
1. **Basis-matrix lemma** (`eq_of_mulVec_basis`): put the ontological vectors b j as the columns of a matrix Q. The orthonormality relations say Q†Q = 1, so Q is unitary, and therefore QQ† = 1 as well. If M b j = N b j for every j, then MQ = NQ, so M = MQQ† = NQQ† = N.
2. **Common eigenbasis implies commuting** (`comm_of_common_eig`): suppose every b i is an eigenvector of both M and N. Then MN b i = μν b i = NM b i, and step 1 gives MN = NM.
3. **Iterated determinism** (`evolve`): by induction on s, using U b i = c b(σ i), the vector U^s b i equals d · b j for some scalar d and some ontological index j.
4. **Evolved observables stay diagonal** (`heis_eig`): U^s is unitary because the unitary group is closed under powers. So (U^s)† A_l U^s b i = (U^s)† A_l (d b j) = μ (U^s)† (d b j) = μ (U^s)† U^s b i = μ b i. The middle equality holds because b j is an eigenvector of A_l (pointer observables have definite values).
5. **Conclusion** (`main`): b i is an eigenvector of A_k by the hypothesis's definite-values clause, and of the evolved A_l by step 4. Step 2 then gives the commutation.

## Why the hypothesis is needed
Take a qubit with trivial dynamics U = 1 and two pointer observables, Pauli X and Pauli Z. This is a valid `World`: both observables are Hermitian and the state is normalised. With s = 0 the Result would require XZ = ZX. But the (0,1) entry of XZ is -1 and the (0,1) entry of ZX is 1. Ordinary quantum mechanics allows incompatible macroscopic observables. Compatibility is forced by two parts of the hypothesis together: an ontological basis that diagonalises every pointer observable, and permutation dynamics that map this basis into itself.

```lean
/-- Pointer observables, Heisenberg-evolved by any number of ticks, commute with all
pointer observables: macroscopic records at different times are compatible. -/
def Result (w : World) : Prop :=
  ∀ (k l : Fin w.m) (s : ℕ),
    w.A k * (star (w.U ^ s) * w.A l * w.U ^ s) = (star (w.U ^ s) * w.A l * w.U ^ s) * w.A k
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**MATCH.** The displayed equation matches `Result`. The English goes further than the theorem in three ways:
- "Measurements never disturb each other across time" is an operational claim about measurement. `Result` only says the matrices commute.
- "No uncertainty relation limits them" is stated as a physics conclusion, but `Result` proves nothing about it.
- "This removes the incompatibility that the Leggett-Garg and Kochen-Specker arguments depend on" is the biggest overreach. Leggett-Garg concerns non-invasive measurability and macrorealism, which commutation of the operators in a model doesn't address. Kochen-Specker needs non-commuting observables. If you assume every pointer observable is diagonal in one basis, you have only left the KS setting by assumption; you haven't removed the incompatibility.

The prompt asks for the claim "no more" than `Result`, so this fails.

**FROM_WILD.** The proof uses only clauses 1–2 of the hypothesis:
- There is one orthonormal basis in which every A_k is diagonal.
- U maps that basis to itself up to phases.

Clause 3 is never used. It says the real state ψ is never a superposition, and it is the "wild" part ("superposition never exists in reality").

What remains is standard linear algebra:
- Matrices that are all diagonal in a common basis commute.
- A unitary that permutes that basis up to phases keeps such matrices diagonal when you conjugate by it.

In other words, the hypothesis says "all pointer observables and their Heisenberg evolutions are diagonal in a common basis", and the conclusion says "they commute". That is a restatement plus a textbook fact. You could drop the ontological reading entirely and get the same theorem for any permutation-type unitary and any family of matrices diagonal in that basis. The counterexample with X and Z only shows that clauses 1–2 aren't trivially true. It doesn't show that anything wild is doing work.

**NOVELTY.** In 't Hooft's Cellular Automaton Interpretation, "beables" are defined as operators that commute with each other at all times. The ontological basis is the set of their common eigenstates, and the CAI identifies the automaton's observables with beables. So `Result` is essentially 't Hooft's own definition run backwards: start from the ontological basis plus permutation dynamics, and the operators diagonal in it commute at all times. I could only see search excerpts, not the full book chapter on beables, but the definition is stated explicitly in his CAI axioms slides.

**Verdict:** not worth keeping. The English overclaims, the proof doesn't touch the wild part of the hypothesis, and the result is a known reformulation of the definition of beables.

Sources:
- ['t Hooft, The Cellular Automaton Interpretation of QM, arXiv:1405.1548](https://www.arxiv.org/pdf/1405.1548v1)
- [CAI axioms slides, Sendai 2015 (beables commute at all times; their eigenstates are the ontic basis)](https://www.tfc.tohoku.ac.jp/wp-content/uploads/2015/04/CAI_axioms_2015_Sendai.pdf)
- [arXiv:1811.10992 (ontological states evolve by permutation)](https://arxiv.org/pdf/1811.10992)
- ['t Hooft, arXiv:2005.06374](https://www.arxiv.org/pdf/2005.06374)
- [Elze, arXiv:1711.00324](https://www.arxiv.org/pdf/1711.00324)
