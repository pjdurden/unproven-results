# If p can be turned into q by every nonempty subfamily of n+1 disjoint crossing-change sets, for every n, then p and q are isotopic

- Hypothesis: #50 Vassiliev invariants classify knots ([file](../../hypotheses/050-vassiliev-invariants-classify-knots.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [050-if-p-can-be-turned-into-q-by-every-nonempty-subfamily-of-n-1-try2.lean](050-if-p-can-be-turned-into-q-by-every-nonempty-subfamily-of-n-1-try2.lean)

## Result
Let p and q be two knots given as closed braids. Suppose that for every n there is a diagram p' of p with this property: p' has n+1 pairwise disjoint sets of crossings, and changing the crossings in any nonempty subfamily of these sets turns p' into a diagram of q. Then p and q are isotopic.

The condition is only about diagrams and mentions no invariants. In the Vassiliev literature, knots related in this way are called n-similar.

## How it follows from the hypothesis
1. Changing crossings does not change the strand permutation or the validity of a braid word. So any crossing change of a knot word is again a knot word (`flipAt_map_fst`, `strandPerm_flipAt`, `knot_flipAt`, `knot_foldr`).
2. For a list of crossing sets L = [C_1, ..., C_k], define the iterated difference `altSum`. It is v(u) for the empty list, and `altSum (C :: L) u = altSum L u - altSum L (flip C u)`. Crossing changes commute, so `altSum` does not depend on the order of the list (`flipAt_comm`, `altSum_perm`).
3. Let v be of finite type of order at most m. Then `altSum` is zero on any m+1 pairwise disjoint crossing sets (`altSum_eq_zero`). The proof is by strong induction on the total number of crossings:
   - If one set is empty, the terms cancel in pairs.
   - If some set C has at least two crossings, move it to the front and split it as {c} together with C minus c. The sum becomes two sums of the same kind with smaller total size. One of them is based at a diagram with some crossings changed.
   - If every set is a single crossing, `altSum` is exactly the cube sum in the definition of finite type (`altSum_singletons`), so it is zero.
4. If every nonempty subfamily turns p' into q, then every nonempty subfamily gives the value v(q). In that case `altSum` reduces to v(p') minus v(q) (`altSum_const`).
5. Take any finite type invariant v of order m and apply the assumption of the Result with n = m. Steps 3 and 4 give v(p') = v(q), and invariance gives v(p) = v(p'). So every finite type invariant takes the same value on p and q, and Hypothesis then says p and q are isotopic.

## Why the hypothesis is needed
Take q to be the unknot. The Result then says: if, for every n, some diagram of a knot can be unknotted by every nonempty subfamily of n+1 disjoint crossing-change sets, then the knot is trivial. No proof of this is known. Such a knot has all of its finite type invariants equal to those of the unknot. A proof of the Result without the hypothesis would therefore settle a case of the open question of whether finite type invariants detect the unknot.

The diagram p' has to be allowed to depend on n. For one fixed diagram the condition is trivial by pigeonhole: once n+1 is larger than the number of crossings, one of the sets must be empty. The finite-type cube identity is the only link from this combinatorial similarity to equal invariants. The wild claim is the only link from equal invariants to isotopy.

```lean
/-- `q` is reached from the diagram `p` by `n+1` independent crossing changes: there are
`n+1` pairwise disjoint sets of crossings of `p` such that changing the crossings of any
nonempty subfamily of them (set after set) turns `p` into a diagram of `q`. -/
def CrossingSimilar (n : ℕ) (p q : ℕ × BWord) : Prop :=
  ∃ L : List (Finset ℕ), L.length = n + 1 ∧ L.Pairwise Disjoint ∧
    (∀ C ∈ L, ∀ c ∈ C, c < p.2.length) ∧
    ∀ S : List (Finset ℕ), S.Sublist L → S ≠ [] → Isotopic (p.1, S.foldr flipAt p.2) q

/-- If for every `n` some diagram of `p` is related to `q` by `n+1` independent
crossing-change sets, then `p` and `q` are isotopic. -/
def Result : Prop :=
  ∀ p q : ℕ × BWord, IsKnotWord p → IsKnotWord q →
    (∀ n : ℕ, ∃ p' : ℕ × BWord, IsKnotWord p' ∧ Isotopic p p' ∧ CrossingSimilar n p' q) →
      Isotopic p q
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement matches the Lean `Result`. It says that for every n there is a diagram p' isotopic to p with n+1 pairwise disjoint crossing sets, and that every nonempty subfamily of them flips p' into a diagram of q. Then p and q are isotopic. It claims nothing beyond that.
- **From the wild part: NO. The Result is the Hypothesis again under another name.** `CrossingSimilar` is Taniyama's notion of n-similarity, which builds on Ohyama's n-triviality. The Goussarov–Habiro theorem (C_k-moves, k = n+1) says two knots are n-similar exactly when they agree on all Vassiliev invariants of order ≤ n.
  - The proof uses only the easy half: n-similar implies the invariants agree, by the standard cube (alternating-sum) argument.
  - With both halves, "n-similar for all n implies isotopic" is equivalent to "Vassiliev invariants classify knots." This is a well-known equivalent form of the conjecture, not a new consequence.
  - So the wild hypothesis is used in full, but only to state itself in the language of crossing changes. It counts as a restatement.
  - The note under "Why the hypothesis is needed" says the unknot case is open. That is true, but only because the case is the open conjecture itself, restated for the unknot.
- **Novelty.** n-similarity (Ohyama 1990; Taniyama 1992) and n-equivalence (Goussarov), along with the equivalence to equal invariants up to a given order (Goussarov, Habiro), are standard in the literature. The reformulation adds nothing new.
- **Verdict.** Not worth keeping.

Sources:
- [Ohyama, Vassiliev invariants and similarity of knots (Proc. AMS 1995)](https://www.ams.org/proc/1995-123-01/S0002-9939-1995-1234630-2/)
- [Ito–Sakurai, arXiv 2004.14785](https://arxiv.org/pdf/2004.14785)
- [Stoimenow, arXiv math/9909050](https://arxiv.org/pdf/math/9909050)
- [Finite Type Invariants survey, arXiv math/0408182](https://arxiv.org/pdf/math/0408182)
- [Ohyama, Kobe University lecture notes](https://da.lib.kobe-u.ac.jp/da/kernel/81001065/81001065.pdf)
