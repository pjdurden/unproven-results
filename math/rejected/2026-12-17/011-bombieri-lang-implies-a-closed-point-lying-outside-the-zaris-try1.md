# Bombieri-Lang implies a closed point lying outside the Zariski closure of the rational points

- Hypothesis: #11 Bombieri-Lang conjecture ([file](../../hypotheses/011-bombieri-lang-conjecture.md), [Lean](../../formal/H011.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [011-bombieri-lang-implies-a-closed-point-lying-outside-the-zaris-try1.lean](011-bombieri-lang-implies-a-closed-point-lying-outside-the-zaris-try1.lean)

## Result
Let X be a smooth, proper, integral variety of general type and positive dimension over a number field K. Then X has a closed point x that does not lie in the Zariski closure of the K-rational points. In particular, x is not itself K-rational, and it has a Zariski open neighbourhood that contains no K-rational point.

## How it follows from the hypothesis
1. Bombieri-Lang, applied to X, says that the K-rational points are not Zariski dense.
2. So the closure of the rational points is a proper closed subset. Its complement U is open and nonempty.
3. X is proper over K, so X is locally of finite type over K.
4. A field is a Jacobson ring, so Spec K is a Jacobson space. A scheme locally of finite type over a Jacobson base is again Jacobson, so X is a Jacobson space.
5. In a Jacobson space, every nonempty locally closed subset contains a closed point. U is open, so it is locally closed, and it therefore contains a closed point x of X.
6. Since x is in U, it lies outside the closure of the rational points.

## Why the hypothesis is needed
Step 1 is the only place that uses arithmetic. The rest is general topology of Jacobson schemes, and it works over any field. Without step 1, nothing rules out the rational points filling a dense set, and then no open region free of rational points would exist. The Jacobson property only guarantees that closed points are dense. It cannot produce an open set that avoids the rational points. The non-density statement for varieties of general type over number fields is exactly the open arithmetic input, and the argument turns it into a concrete closed point sitting in a rational-point-free open set.

```lean
open AlgebraicGeometry CategoryTheory Topology

def Result : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)),
    AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f → IsGeneralType f →
      ∃ x : X, IsClosed ({x} : Set X) ∧ x ∉ closure (rationalPoints f)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: The English description matches the Lean Result. Lean's IsGeneralType already requires positive dimension (0 < d). The extra statements, that x is not rational and has an open neighbourhood with no rational points, follow directly from x ∉ closure(rationalPoints).

The Result is not new mathematics. It is a restatement of the hypothesis. For X of finite type over a field, "the rational points are not Zariski dense" is equivalent to "some closed point lies outside their closure":
- (⇐) is trivial. If such an x exists, the closure is not all of X.
- (⇒) is the standard fact that a scheme locally of finite type over a field is Jacobson, so the nonempty open complement contains a closed point.

So the hypothesis is used exactly once, as itself, and the rest is textbook (Stacks 01T9, EGA IV 10.4). The arithmetic content of the Result and of Bombieri–Lang is identical. Nothing beyond the conjecture is derived, so it is a decorative repackaging and not worth keeping. The proof's own section "Why the hypothesis is needed" nearly says this: step 1 does all the work.

I did not review the Lean model of "general type" (HasMaximalKodairaDim / IsRegularPluriform), since that doesn't affect this verdict.

Searches: one web search on Jacobson schemes and density of closed points. Sources:
- [Stacks 01T9](https://stacks.math.columbia.edu/tag/01T9)
- [Stacks 00FZ](https://stacks.math.columbia.edu/tag/00FZ)
- [EGA IV §10 notes](https://math.berkeley.edu/~mhaiman/math256-fall18-spring19/EGAIV-10.1-10.4.pdf)
- [Bombieri–Lang (Wikipedia)](https://en.wikipedia.org/wiki/Bombieri%E2%80%93Lang_conjecture)
