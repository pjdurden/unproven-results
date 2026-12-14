# Knots linked by every-order crossing-change families are isotopic

- Hypothesis: #50 Vassiliev invariants classify knots ([file](../../hypotheses/050-vassiliev-invariants-classify-knots.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [050-knots-linked-by-every-order-crossing-change-families-are-iso-try1.lean](050-knots-linked-by-every-order-crossing-change-families-are-iso-try1.lean)

## Result

Call a knot `p` **n-close** to a knot `q` if some braid word for `p` has `n+1` chosen crossings with this property: changing any nonempty set of those crossings gives a braid whose closure is isotopic to `q`. In other words, one diagram of `p` contains `n+1` independent switches, and flipping any one or more of them always produces `q`.

**Result.** If a knot `p` is n-close to a knot `q` for every `n`, then `p` and `q` are isotopic.

This is a purely geometric statement about crossing changes and isotopy. Neither the statement nor its conclusion mentions any invariant.

## How it follows from the hypothesis

1. **Crossing changes keep a braid closure a knot** (`map_fst_flipAt`, `strandPerm_flipAt`, `flip_knot`). Flipping crossings does not change the generator index of any letter. So the strand permutation stays the same, the word stays valid, and the closure still has one component.
2. **Alternating sum lemma** (`alt_sum`). For a nonempty finite set `S`, the sum of `(-1)^|T|` over all subsets `T ⊆ S` is `0`. The proof pairs each `T ⊆ S \ {c}` with `T ∪ {c}`.
3. Fix a finite type invariant `v` of order `≤ m`. Closeness at level `m` gives a knot word `p'`, isotopic to `p`, and a set `S` of `m+1` crossing positions. Every nonempty flip `T ⊆ S` gives a knot isotopic to `q`. By step 1 and invariance, `v(flip_T p') = v(q)` for every nonempty `T`.
4. Apply the order-`m` vanishing condition to `p'` and `S`, then split the sum:
   `0 = Σ_T (-1)^|T| v(q) + Σ_T (-1)^|T| (v(flip_T p') - v(q))`.
   By step 2 the first sum is `0`. By step 3 the second sum has only one nonzero term, the one for `T = ∅`. Since `flipAt ∅` is the identity, that term is `v(p') - v(q)`. So `v(p') = v(q)`.
5. Invariance under the isotopy `p ~ p'` gives `v(p) = v(q)`. This holds for every finite type invariant of every order, so the hypothesis gives `Isotopic p q`.

## Why the hypothesis is needed

The assumption only gives crossing-change data, one finite configuration for each order. Turning that into an actual isotopy needs a way to pass from "agrees under every finite flip pattern" to "isotopic". Without the hypothesis, no such method is known. For each fixed `n`, knots that are close to the unknot in this sense can still be knotted, so no single level of the assumption is enough. Only the claim that finite type invariants of all orders together detect isotopy closes the gap.

```lean
/-- `p` is `n`-close to `q`: some braid word for the knot `p` has `n+1` crossings such that
changing any nonempty selection of them yields a braid whose closure is isotopic to `q`. -/
def CrossClose (n : ℕ) (p q : ℕ × BWord) : Prop :=
  ∃ p' : ℕ × BWord, IsKnotWord p' ∧ Isotopic p p' ∧
    ∃ S : Finset ℕ, S.card = n + 1 ∧ (∀ j ∈ S, j < p'.2.length) ∧
      ∀ T ⊆ S, T.Nonempty → Isotopic (p'.1, flipAt T p'.2) q

/-- Knots that are `n`-close for every `n` are isotopic. -/
def Result : Prop :=
  ∀ p q : ℕ × BWord, IsKnotWord p → IsKnotWord q →
    (∀ n : ℕ, CrossClose n p q) → Isotopic p q
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English "Result" section states the Lean `Result` correctly. A knot word p' isotopic to p, with n+1 single crossing positions where every nonempty flip gives a closure isotopic to q, for every n, implies p and q are isotopic. One problem is in the "why the hypothesis is needed" commentary. It says that for each fixed n there are knotted knots that are close to the unknot "in this sense". That is proved for Ohyama's version, where you flip sets of crossings. It is not established for this single-crossing version, which is a stronger condition (see Howards–Luecke below). That claim is unsupported, but it sits outside the stated Result.
- **From wild: NO.** Result is a special case of Hypothesis. It only adds a geometric condition that forces every finite-type invariant to agree on p and q. Getting there uses the standard textbook argument: n-trivial or n-close knots agree on Vassiliev invariants of order ≤ n, via the alternating sum over flips. This is the classical reduction "Ohyama n-triviality for all n ⇒ same Vassiliev invariants" (Ohyama 1990, Goussarov, Habiro, Stanford). The hypothesis is applied directly to a narrower class of pairs, so all the depth of Result is just the hypothesis with a stronger premise.
- **Worse, part of Result is already proved unconditionally.** Take q = unknot. Then "n-close for all n" is exactly being *strongly n-trivial* for all n, in the single-crossing sense of Howards–Luecke. They prove that a nontrivial knot of genus g is not strongly n-trivial for any n ≥ 3g−1. So the unknot case of Result is a theorem and needs no Vassiliev conjecture. The general-q statement is the obvious "strongly n-equivalent" extension of that line of work. Howards–Luecke also note that the conjecture "only the unknot is n-trivial for all n" is the same as the open Vassiliev question, which is why Result looks like a repackaging.
- **Searches:** I ran one query: "Ohyama n-trivial knots crossing changes Vassiliev invariants nonempty subcollection unknot". It turned up:
  - [Howards–Luecke, Strongly n-trivial knots (arXiv math/0004183)](https://arxiv.org/pdf/math/0004183) ([ar5iv](https://ar5iv.arxiv.org/html/math/0004183))
  - [Stoimenow, Vassiliev invariants and rational knots of unknotting number one](https://arxiv.org/pdf/math/9909050)
  - [On n-trivialities of classical and virtual knots (2008.02750)](https://ar5iv.labs.arxiv.org/html/2008.02750)
  - [arXiv math.GT/9807161](https://arxiv.org/pdf/math.GT/9807161)
  - [Ohyama lecture notes, Kobe](https://da.lib.kobe-u.ac.jp/da/kernel/81001065/81001065.pdf)
  - [Intro to Vassiliev invariants (1103.5628)](https://arxiv.org/pdf/1103.5628)
- **Verdict: not worth keeping.** Result is a decorative special case of the hypothesis, and its main case (q = unknot) was proved unconditionally by Howards–Luecke.
