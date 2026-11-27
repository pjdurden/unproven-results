# If one projective plane has k times as many further points as another, the larger order is at most k(1+√(k+1))

- Hypothesis: #65 Prime power conjecture for projective planes ([file](../../hypotheses/065-prime-power-conjecture-for-projective-planes.md), [Lean](../../formal/H065.lean))
- Date: 2026-11-25
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); proof attempts without the hypothesis failed (evidence, not proof); not reviewed by a human; Lean rebuild passed at 9pm but the referee DISPUTES its meaning, origin or novelty
- Lean: [065-if-one-projective-plane-has-k-times-as-many-further-points-a.lean](065-if-one-projective-plane-has-k-times-as-many-further-points-a.lean)

## Result

Let k ≥ 2, and let two finite projective planes have v and w points, with w − 1 = k(v − 1). Then the order n of the second plane satisfies n ≤ k(1 + √(k+1)).

Here v − 1 is the number of points other than a chosen one. For each fixed k ≥ 2, only finitely many pairs of plane sizes can therefore have ratio exactly k between these counts.

Numerically the counts give n(n+1) = k·m(m+1). When k is not a square, this Pell-type equation has infinitely many positive integer solutions. For k = 2 they start (m,n) = (2,3), (14,20), (84,119). The bound for k = 2 is n ≤ 5, so every solution after the first is ruled out.

The bound is arithmetically tight at prime powers: k = 8, m = 11, n = 32 gives equality.

## How it follows from the hypothesis

1. Counting points gives n(n+1) = k·m(m+1), where m and n are the two orders. (`cardPts`)
2. The hypothesis says n = p^a. Since m and m+1 are coprime, p misses one of them. The whole of n therefore divides k·m or k·(m+1). (`split`)
3. If km = nu, cancelling n gives n+1 = u(m+1). Eliminating m gives n(k − u²) = k(u − 1). The right side forces u² < k, and then n ≤ k(u − 1). (`caseA`)
4. If k(m+1) = nu, cancelling n gives n+1 = um. Eliminating m gives n(u² − k) = k(u + 1). Put t = u² − k ≥ 1. (`caseB`)
   - If t > u, then n ≤ k.
   - If t = 1, then n = k(u+1) and u² = k+1.
   - If 2 ≤ t ≤ u, then n ≤ ku and (u−1)² ≤ k+1.
5. In every case there is an integer w ≥ 0 with w² ≤ k+1 and n ≤ k(1+w). Since w ≤ √(k+1), the bound follows. (`main`)

## Why the hypothesis is needed

Step 2 uses the prime power form of n itself. For composite n, the factors of n can be shared between m and m+1, and this is how the infinitely many Pell solutions arise.

For k = 2, the pair (84, 119) satisfies the counting equation. Since 84 ≡ 0 and 119 ≡ 3 mod 4, the Bruck-Ryser theorem says nothing about either order. Without the hypothesis, one would have to show by other means that planes of orders 84 and 119 do not both exist, and similarly along the Pell sequence.

The conclusion relates two planes and bounds sizes for every k. It does not assert that any order is a prime power.

```lean
/-- If two finite projective planes satisfy `|Q| - 1 = k (|P| - 1)` with `k ≥ 2`, then the
order of the larger plane is at most `k (1 + sqrt (k + 1))`. -/
def Result : Prop :=
  ∀ (k : ℕ), 2 ≤ k →
    ∀ (P L Q M : Type) [Membership P L] [Membership Q M]
      [Finite P] [Finite L] [Finite Q] [Finite M]
      [Configuration.ProjectivePlane P L] [Configuration.ProjectivePlane Q M],
      Nat.card Q - 1 = k * (Nat.card P - 1) →
      (Configuration.ProjectivePlane.order Q M : ℝ)
        ≤ (k : ℝ) * (1 + Real.sqrt ((k : ℝ) + 1))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES:

**Match**
- The headline and the first paragraph of "Result" say what the Lean says. For k ≥ 2 and finite planes with |Q| − 1 = k(|P| − 1), the order of Q is at most k(1+√(k+1)).
- Natural-number subtraction is harmless because planes have at least 7 points. Since k ≥ 2, Q is automatically the larger plane.
- Some statements go beyond Lean `Result`, but they are either immediate corollaries or labelled arithmetic remarks:
  - Finiteness for each fixed k follows, because n is bounded and m < n.
  - (2,3), (14,20) and (84,119) solve n(n+1) = 2m(m+1), and the k = 2 bound is 5.46.
  - k = 8, m = 11, n = 32 gives 1056 = 1056 and a bound of exactly 32. The text claims only "arithmetically" tight.
  - For non-square k, infinitude follows by acting on the trivial solution (0,0) with a Pell unit of suitable parity.
  - 84 ≡ 0 and 119 ≡ 3 mod 4, so Bruck–Ryser is silent on both, as stated.
- Small wording caveat: in step 3, "the right side forces u² < k" also needs u = 1 to be excluded. That is immediate, since u = 1 would give n(k−1) = 0.

**From the wild part**
- I found no known mathematics that gives the result unconditionally. For k = 2 it implies that planes of orders 84 and 119 do not both exist. Bruck–Ryser does not settle that, and neither do counting or the plane axioms. The next solution, (492, 696), has both orders ≡ 0 mod 4, so Bruck–Ryser is silent there too.
- Primality enters in an essential way. n = p^a is what forces all of n into k·m or k·(m+1). For general n the equation has infinitely many solutions, so the bound is false as arithmetic without this.
- It is not a restatement or a special case. It bounds sizes across a pair of planes for every k and does not assert that any order is a prime power.

**Strongest objections (weaknesses, not failures)**
- The hypothesis is used once, as a black box at the larger plane Q. The smaller plane contributes only its point count, so P could be replaced by any integer m ≥ 2.
- The result is an elementary lemma about prime powers n with n(n+1) = km(m+1), transferred to planes. No incidence geometry is used beyond |points| = n²+n+1.
- The hypothesis on counts (w − 1 a multiple of v − 1) has no strong geometric motivation.
- The proof is short, so this is worth keeping as a modest conditional consequence, not a deep one.

**Searches**

Four searches covered:
1. consequences of the prime power conjecture for two planes with n(n+1) = km(m+1);
2. the Diophantine equation q(q+1) = km(m+1) with q a prime power, and this bound (extended search);
3. x(x+1) = ky(y+1), pronic or triangular multiples with a prime power (extended search);
4. pairs of plane orders with n²+n = k(m²+m), and Pell.

None returned the bound, the pairwise statement or the arithmetic lemma. I relied on search summaries and did not read the papers in full. The lemma is elementary enough that it could exist as an unindexed exercise. The nearest results were related but different:
- Prime power conjecture background and group-action cases: https://emis.univie.ac.at/journals/AG/2-3/2_215.pdf , https://www.ams.org/journals/proc/2002-130-05/S0002-9939-01-06388-2
- Bruck–Ryser nonexistence: https://www.cambridge.org/core/services/aop-cambridge-core/content/view/2A2E0D91C8E872232A01C7519F14D705/S0008414X00028686a.pdf/div-class-title-the-nonexistence-of-certain-finite-projective-planes-div.pdf
- Surveys on planes and their existence: https://arxiv.org/pdf/math/0611492 , https://arxiv.org/pdf/1603.05333
- A different equation involving triangular numbers and a prime power condition: https://arxiv.org/html/2401.04664
- Square-triangular numbers via Pell: https://www.math.uci.edu/~ndonalds/math180b/2pell.pdf

## 9pm verification (clean Lean rebuild + separate agent)
Clean rebuild, axiom gate and kernel replay passed.

Blind reading:
# What the two Lean definitions assert

Neither definition asserts anything on its own. Each is a `def … : Prop`, so it only names a proposition. Nothing here is a theorem, and nothing is proved. The bigger issue: **`Result` does not take `Hypothesis` as an assumption.** They are two separate propositions, and `Result` is stated with no conditions at all (see the last section).

## Shared background (Mathlib's definitions)

- **Incidence.** `[Membership P L]` lets `p ∈ l` be any relation at all between a point `p : P` and a line `l : L`. `P` and `L` are any types in `Type` (universe 0). They may even be the same type. Limiting to universe 0 costs nothing, because every finite plane has a copy there.
- **`Configuration.ProjectivePlane P L`** holds when all of the following are true:
  - **Lines are determined by two points.** If two points both lie on two lines, then the points are equal or the lines are equal.
  - **No line contains every point, and no point lies on every line.**
  - **Lines meet and points connect.** Any two distinct lines share a point, and any two distinct points lie on a common line. These are given as data, `mkPoint` and `mkLine`.
  - **A fixed configuration exists.** There are points p₁, p₂, p₃ and lines l₁, l₂, l₃ with:
    - p₂ lies on l₂ and l₃;
    - p₃ lies on l₂;
    - p₁ is on neither l₂ nor l₃;
    - p₂ and p₃ are not on l₁;
    - p₃ is not on l₃.
- **Order.** `ProjectivePlane.order P L` is a natural number. It is the number of lines through one particular point chosen from that configuration, minus 1, using natural-number subtraction. In a projective plane every point lies on the same number of lines, so the choice doesn't affect the value.
- **No junk values once both types are finite.** Let n be the order of a finite plane:
  - Mathlib proves n ≥ 2 and |points| = n² + n + 1, which is at least 7.
  - So the line count is at least 3, and "minus 1" never gets cut off at 0.
  - `Nat.card` is the true size, not the value 0 it gives for infinite types.
  - Assuming `[Finite L]` separately adds nothing, since it already follows from `[Finite P]` by duality. It does no harm.

## `Hypothesis`

For every pair of types `P, L : Type`, every incidence relation, and every projective-plane structure, if `P` and `L` are finite, then the order n is a prime power. Here `IsPrimePow n` means n = pᵏ for some prime p and some k ≥ 1, which excludes 1. Since n ≥ 2 anyway, the edge cases 0 and 1 never come up.

This is the full prime power conjecture, which is still open. No cases are left out.

## `Result`

For every natural number k ≥ 2, and for every two finite projective planes (points P with lines L, and points Q with lines M, each with its own arbitrary incidence relation), the following holds.

**If** `Nat.card Q − 1 = k · (Nat.card P − 1)` in ℕ, **then** the order of the second plane, viewed as a real number, is at most k·(1 + √(k + 1)).

Unpacked, with m = the order of (Q, M) and n = the order of (P, L):
- **No truncation.** Both subtractions are true subtractions, because both point counts are at least 7. So the premise says m² + m = k(n² + n).
- **Which plane is larger.** Since k ≥ 2, Q has more points than P. That matches the docstring's phrase "the larger plane", which refers to Q.
- **The square root.** √(k+1) has a positive argument, so it is the true square root, not the 0 that `Real.sqrt` returns for negative inputs.
- **Vacuous cases.** For a value of k, the statement is trivially true if no pair of planes satisfies the premise. That happens, for example, when k(n² + n) is never of the form m² + m.
- **What it uses.** Nothing from `Hypothesis`. The planes may have any order, including orders that are not prime powers, if such planes exist.

## Why proving `Result` as written would settle open questions

Without the prime-power assumption, `Result` is not just a counting fact. It is a claim that certain planes don't exist.

Take k = 2, where the bound is 2(1 + √3) ≈ 5.46. Rewriting m² + m = 2(n² + n) gives the Pell-type equation (2m+1)² − 2(2n+1)² = −1. It has infinitely many solutions (m, n):
- **(3, 2):** both planes exist, and 3 ≤ 5.46, so the bound holds.
- **(20, 14):** no counterexample, because the Bruck–Ryser theorem rules out a plane of order 14.
- **(119, 84):** no counterexample, because Bruck–Ryser rules out order 119.
- **(696, 492):** neither 696 nor 492 is a prime power, both are divisible by 4 so Bruck–Ryser doesn't apply, and whether planes of either order exist is unknown.

So `Result` implies that planes of order 492 and order 696 cannot both exist. That is an open problem. The bound is most likely provable only under `Hypothesis`, so the intended statement is probably `Hypothesis → Result`. As written, `Result` is stated unconditionally, and neither the code nor the docstring says it depends on `Hypothesis`.

Referee:
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **Match.** The English and the Lean say the same thing. Lean requires `Nat.card Q - 1 = k * (Nat.card P - 1)` with k ≥ 2 and bounds the order of Q, the larger plane, by k(1+√(k+1)). The English says the same: w − 1 = k(v − 1), and it bounds the order of the second plane. Both point counts are at least 7, so the natural-number subtractions never get cut off at 0, and √(k+1) has a positive argument. One check of the stated numbers: k = 8, m = 11, n = 32 gives 32·33 = 1056 = 8·11·12, and the bound 8(1+3) = 32 is met exactly. The blind reader objected that `Result` does not assume `Hypothesis`. That does not matter here, because the object Lean checked is `Hypothesis → Result`.
- **Why FROM_WILD is NO.** I'm applying the "used only in an instantiated way" rule, and I'm not fully sure of the call, so the tie-break says NO. The proof applies the conjecture once, to the larger plane only, to get "n is a prime power". The only plane-theoretic fact it uses is the point count v = m²+m+1. After that, everything is an unconditional elementary lemma: if n is a prime power, m ≥ 1, and n(n+1) = k·m(m+1), then n ≤ k(1+√(k+1)). That lemma is a coprimality argument on m and m+1 followed by Pell-style elimination. The smaller plane is never assumed to have prime power order. The mathematical substance is that number-theory lemma, and the conjecture only carries it over to planes. The theorem says nothing structural about planes that a reader would want for its own sake.
- **In fairness.** The hypothesis is not removable. Without it, Result would imply that planes of orders 492 and 696 do not both exist (the k = 2 Pell solution, both ≡ 0 mod 4, so Bruck–Ryser says nothing), and that is open. So Result is not known unconditionally. Still, depending on the conjecture by plugging it into one plane is exactly the instantiated pattern. The relation "one plane has k times as many further points as another" is also contrived, and nobody studies it independently.
- **Verdict as referee.** Not worth keeping. It is a corollary of the form "plug the conjecture in, then apply a cute Diophantine lemma about prime powers". If anything here is worth keeping, it is that lemma stated on its own, with no planes.
- **Searches.** I ran two: "prime power n(n+1) = k m(m+1) projective planes number of points ratio bound order" and "\"n(n+1)\" \"k m(m+1)\" prime power Diophantine equation bound". Neither found this bound or this two-plane ratio statement. The closest hits were general background on plane orders and a forum thread on the different equation m(m+1) = k^n.

Sources:
- [Prime power conjecture (groupprops)](https://groupprops.subwiki.org/wiki/Prime_power_conjecture)
- [Finite projective planes notes (UCL)](https://www.homepages.ucl.ac.uk/~ucahbdo/FiniteProjectivePlanes.pdf)
- [arXiv math/0611492](https://www.arxiv.org/abs/math/0611492v1)
- [INTEGERS m62](https://emis.univie.ac.at/journals/INTEGERS/papers/m62/m62.pdf)
- [Physics Forums: m(m+1) = k^n](https://www.physicsforums.com/threads/can-m-m-1-equal-kn-for-natural-numbers-m-k-and-n.660674/)
- [Prime-power Diophantine tuples (arXiv 2609.03448)](https://arxiv.org/pdf/2609.03448)
- [Projective plane (Wikipedia)](https://en.wikipedia.org/wiki/Projective_plane)
