# A dense set in one imaginary quadratic field giving points on rational twists of all hyperelliptic curves branched over it

- Hypothesis: #19 A dense rational-distance set exists ([file](../../hypotheses/019-a-dense-rational-distance-set-exists.md), [Lean](../../formal/H019.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [019-a-dense-set-in-one-imaginary-quadratic-field-giving-points-o-try1.lean](019-a-dense-set-in-one-imaginary-quadratic-field-giving-points-o-try1.lean)

## Result
There are a positive rational d and a set T, dense in the complex plane and contained in the imaginary quadratic field K = Q(√(-d)), with the following property. For every finite subset F of T and every z in T, the value at z of the polynomial f_F(X) = ∏_{a in F} (X - a) is a nonzero rational number times the square of an element of K.

Equivalently, every z in T is the X-coordinate of a K-point on some twist q Y² = f_F(X) with q a nonzero rational. The same dense set T supplies both the branch points and the X-coordinates, whatever the degree (and so the genus) of the curve.

The Lean files were written without access to a compiler, so they have not been checked by machine.

## How it follows from the hypothesis
1. Move the dense rational-distance set isometrically to the complex plane (`step1`).
2. Pick two distinct points of it and send them to 0 and 1 by an affine map. Every distance is divided by one rational number, so distances stay rational and density survives (`step2`).
3. For z in the new set, |z| and |z - 1| are rational, so Re z is rational. For z, w in the set, |z - w| is also rational, so Im z · Im w is rational (`step3`).
4. By density some z0 has Im z0 > 0. Put d = (Im z0)², a positive rational. Then every Im z is a rational multiple of √d, so the whole set lies in the single field K (`step3`).
5. Use an explicit form of Hilbert 90. If t is in K, |t| = r is rational, and Re t + r ≠ 0, then (t + r)² = 2(Re t + r) t, so t is a nonzero rational times a square in K. If Re t + r = 0, then t is itself rational (`hilbert`).
6. Apply step 5 to every difference z - a. Rational multiples of squares are closed under products, so this extends to every f_F(z) (`main`).

## Why the hypothesis is needed
Taking F to be a single point already makes every difference of two points of T a rational times a square in K, and such a number has rational absolute value. So Result gives a dense rational-distance set back, as `reverse` proves. A proof of Result without the hypothesis would therefore settle the Erdős-Ulam problem. The wild content is used twice: density produces the field K (step 4) and makes T dense, and rationality of all pairwise distances makes every difference a rational times a square (step 5). The known unconditional constructions, such as dense rational subsets of a circle or a line, do not give a set dense in the plane.

```lean
/-- The imaginary quadratic field `Q(√(-d))` inside the complex numbers:
numbers `a + b √d i` with `a`, `b` rational. -/
def quadField (d : ℚ) : Set ℂ :=
  {z | ∃ a b : ℚ, z.re = (a : ℝ) ∧ z.im = (b : ℝ) * Real.sqrt (d : ℝ)}

/-- `t` is a nonzero rational number times the square of an element of `Q(√(-d))`. -/
def RatTimesSquare (d : ℚ) (t : ℂ) : Prop :=
  ∃ q : ℚ, q ≠ 0 ∧ ∃ w ∈ quadField d, t = ((q : ℝ) : ℂ) * w ^ 2

/-- One dense set `T` in an imaginary quadratic field such that every polynomial with
distinct roots in `T` takes at every point of `T` a value that is a nonzero rational
times a square of the field. -/
def Result : Prop :=
  ∃ d : ℚ, 0 < d ∧ ∃ T : Set ℂ, Dense T ∧ T ⊆ quadField d ∧
    ∀ F : Finset ℂ, (∀ a ∈ F, a ∈ T) → ∀ z ∈ T,
      RatTimesSquare d (F.prod (fun a => z - a))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:

**Match.** The "Result" paragraph says what the Lean says.
- The Lean has one positive rational d and one dense T inside Q(√-d). For every finite F ⊆ T and z ∈ T, the product is (nonzero rational)·w² with w ∈ K.
- The degenerate cases are harmless. If z ∈ F, the value is 0 = 1·0². If F is empty, the value is 1.
- The K-point phrasing on qY² = f_F(X) is a correct rewording. For z ∈ F, the point is just the branch point itself.
- "Hyperelliptic" is loose for |F| ≤ 2 (genus 0) and for |F| = 3 or 4 (genus 1). It adds no strength.

**From wild.** Result is the hypothesis in different coordinates.
- *It is equivalent to the hypothesis.* Take F = {a}. Then z − a = q·w² with w = u + v√(−d), so |z − a| = |q|(u² + d·v²), which is rational. T is therefore a dense rational-distance set. The submission proves this itself as `reverse`. The forward direction is normalisation of the set plus the identity (t + r)² = 2(Re t + r)·t.
- *The per-difference claim carries all the content.* "z − a is a rational times a square of K" is, for elements of K, the same as "|z − a| is rational".
- *The extension to all F is decorative.* Rational multiples of squares form a multiplicative class, so the statement for products follows from the singleton case in one line. The hyperelliptic twists give no information beyond pairwise distances. The twist factor q depends on both z and F and is unconstrained. No single curve or twist is shown to acquire many points, so nothing touches Faltings, Bombieri-Lang or abc.
- *Equivalence does not make it a consequence worth keeping.* The need for the hypothesis is genuine, since proving Result unconditionally would settle Erdős–Ulam. But under the stated criterion a restatement gets NO, and this one is an invertible dictionary translation.

**Novelty.** I ran two web searches and fetched one page. I did not find this exact formulation with a rational-times-square condition for all F, so I report NOT FOUND. The absence is weak evidence: the searches were brief, and only the first 100,000 of about 176,000 characters of Tao's post were read.
- The field step (steps 1–4) is known. Tao's post states that, after normalising, all points have the form (x, y√b) with x, y rational, and credits Kemnitz (1988): https://terrytao.wordpress.com/2014/12/20/the-erdos-ulam-problem-varieties-of-general-type-and-the-bombieri-lang-conjecture/
- From my own background knowledge, the Hilbert 90 step (rational norm root implies rational times square) is textbook and not new here.
- Other works that came up in the searches, whose full text I did not read: https://arxiv.org/pdf/0806.3095 (On a question of Erdős and Ulam), https://arxiv.org/pdf/1901.02616 (Erdős–Ulam, Lang's conjecture, and uniformity), https://ar5iv.arxiv.org/html/1501.00159 (a conditional proof).
- Searches: "Erdős–Ulam problem rational distance set Q(√-d) differences rational times square hyperelliptic curves twists dense set Hilbert 90"; "rational distance sets complex numbers … z - a square in imaginary quadratic field … hyperelliptic curve Solymosi de Zeeuw Shaffaf Tao Ascher Braune Turchet".
