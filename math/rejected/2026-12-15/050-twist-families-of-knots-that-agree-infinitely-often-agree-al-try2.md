# Twist families of knots that agree infinitely often agree always

- Hypothesis: #50 Vassiliev invariants classify knots ([file](../../hypotheses/050-vassiliev-invariants-classify-knots.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [050-twist-families-of-knots-that-agree-infinitely-often-agree-al-try2.lean](050-twist-families-of-knots-that-agree-infinitely-often-agree-al-try2.lean)

## Result
Take a braid word α whose closure is a knot and a pure braid word β (its strand permutation is the identity) on the same strands. They give a twist family of knots K_t = closure of α β^t, for t = 0, 1, 2, ... Let K'_t = closure of α' β'^t be a second such family, possibly on a different number of strands.

**If K_t and K'_t are isotopic for infinitely many t, then they are isotopic for every t.**

So the set of coincidence times of two twist families is either finite or everything. It can never be, for example, all even t, all primes, or all t ≥ 100 only.

Special cases:
- **β' empty:** a twist family either is constant or contains each knot type only finitely often.
- **α' = αβ and β' = β:** if K_t and K_{t+1} are isotopic for infinitely many t, then all K_t are the same knot.

## How it follows from the hypothesis
1. **Extension by zero.** Given a finite type invariant v of order ≤ m, extend it by zero to braid words whose closure is not a knot. The extension respects the braid relations in every context. All its alternating sums over m+1 crossings vanish (`kv_rel`, `kv_VF`).
2. **Crossing differences lower the order.** If f has vanishing alternating sums over k+1 crossings, then w ↦ f(wσ_i) − f(wσ_i⁻¹) has vanishing alternating sums over k crossings (`VF_diff`).
3. **Pure words reduce to the empty word.** Once signs are ignored, a word with trivial permutation can be reduced to the empty word by the relations s_i² = 1, far commutation and the braid relation. This is proved from scratch with a normal form l'·(s_m s_{m-1} ... s_k) (`normal`, `cox_pure`).
4. **Appending a pure braid lowers the order.** By steps 2 and 3, w ↦ f(wβ) − f(w) has order one less than f for every pure β (`pure_VF`).
5. **Polynomial growth.** Iterating step 4, the (m+1)-st finite difference of t ↦ v(K_t) is zero. Hence v(K_t) is a polynomial in t (`PN_twist`, `PN_poly`).
6. **Comparison of the two families.** If K_t and K'_t are isotopic for infinitely many t, the polynomials for v(K_t) and v(K'_t) agree at infinitely many points, so they are equal. Thus v(K_t) = v(K'_t) for every t and every finite type v.
7. **Use of the hypothesis.** Since finite type invariants classify knots, K_t and K'_t are isotopic for every t.

## Why the hypothesis is needed
Steps 1 to 6 are unconditional, but they only show that the knots K_t and K'_t share all finite type invariants at the remaining times t. Passing from equal invariants to an actual isotopy is exactly the wild claim, and it is used at each of those times.

Isotopies at infinitely many times provide no direct construction of an isotopy at another time, because they may be unrelated to one another. Weaker separating invariants would not suffice in the same way: an invariant that grows like a sum of exponentials in t can vanish along a whole arithmetic progression without vanishing identically. The polynomial behaviour special to finite type invariants is what rules this out.

The result speaks only about isotopy of explicit families and mentions no invariants. It is not a rewording of the hypothesis, and no converse is claimed.

```lean
/-- The word `β` repeated `t` times. -/
def twist (β : BWord) : ℕ → BWord
  | 0 => []
  | t + 1 => twist β t ++ β

/-- Two twist families of knots, the closures of `α β^t` and of `α' β'^t` with `β`, `β'`
pure braids, that are isotopic for infinitely many `t` are isotopic for every `t`. -/
def Result : Prop :=
  ∀ (n n' : ℕ) (α β α' β' : BWord),
    IsKnotWord (n, α) → IsKnotWord (n', α') →
    Valid n β → Valid n' β' →
    strandPerm β = 1 → strandPerm β' = 1 →
    {t : ℕ | Isotopic (n, α ++ twist β t) (n', α' ++ twist β' t)}.Infinite →
    ∀ t : ℕ, Isotopic (n, α ++ twist β t) (n', α' ++ twist β' t)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND

NOTES:

**MATCH.**
- `Step` encodes the braid relations, conjugation and stabilization. `Isotopic` is therefore Markov equivalence, i.e. oriented isotopy.
- Validity of α and α' comes from `IsKnotWord`, purity is `strandPerm = 1`, and n and n' are independent. The conclusion covers every t ≥ 0.
- Both special cases follow: β' = [] is allowed, and (α' = αβ, β' = β) is a legal instance because β is pure.
- The "finite or everything" phrasing is just the dichotomy in Result.
- One small omission: the English Result never says that "isotopic" means oriented isotopy.

**FROM_WILD.** The Lean proof does use the hypothesis, at each remaining t. The question is whether the truth of Result needs it. In the main cases it appears not to, because standard hyperbolic geometry gives the same conclusion. What follows is my own sketch, not a cited theorem.

1. **Full-twist β on some of the strands.**
   - K_t is −1/t filling on an unknotted circle c.
   - If K∪c and K'∪c' are hyperbolic, Thurston's Dehn filling theorem makes the core of c the unique shortest geodesic for large t.
   - An isotopy K_t ≅ K'_t then gives an isometry of the two link exteriors that matches the filling slopes.
   - There are only finitely many isometries, so one of them works for infinitely many t. It therefore matches the slopes for all t, and the knots are isotopic for all t.
2. **Pseudo-Anosov β.**
   - The exterior of K_t is a filling of the mapping torus of αβ^t along the meridian of the braid axis. That meridian's length grows linearly in t.
   - So for large t, K_t is hyperbolic and the axis is its unique shortest geodesic. The same holds for the second family if β' is also pseudo-Anosov.
   - An isotopy K_t ≅ K'_t then preserves axes, which gives n = n' and makes αβ^t conjugate to α'β'^t in B_n.
   - For infinitely many t, the standard axis (WPD) argument forces gβg⁻¹ = β' and α' = β'^s(gαg⁻¹)β'^(−s) for some g and s. Exponent sums remove any central ambiguity.
   - These identities make the two braids conjugate for every t.

Neither argument uses finite type invariants. The claim that isotopies at infinitely many times "provide no direct construction" of one at another time is therefore wrong in these cases: rigidity makes one isometry or conjugator work for all t.

I have not proved the remaining cases: reducible β, non-hyperbolic or toroidal pieces, and compressible supports. They look like a job for JSJ and geometrization, not for a wild hypothesis. Since I can't confirm dependence on the wild part, the rule "if unsure, answer NO" applies.

The rest of the proof is also thin. Steps 1–5 reprove a known fact, that finite type invariants are polynomial on twist and pure-braid sequences (Trapp, Dean, Stanford, Eisermann). Steps 6–7 then use "a polynomial with infinitely many zeros is zero" and apply the hypothesis once per t.

**NOVELTY.** I searched for:
- twist sequences with Vassiliev invariants and pure braid powers
- Kouno–Motegi–Shibuya on twisting and knot types
- the exact conditional statement
- two twist families isotopic infinitely often
- braid axis filling with large twisting

No source stated Result, either conditionally or unconditionally. This is a limited negative: I worked from search summaries, and three PDFs I opened (Eisermann's paper, a Kobe University paper on twisting, and arXiv 1902.05513) came back unreadable.

Close prior work, as described in the search summaries:
- **Polynomial on twist sequences:** Trapp, [Twist sequences and Vassiliev invariants](https://worldscientific.com/doi/10.1142/S0218216594000289), and Eisermann, [geometric characterization of Vassiliev invariants](https://www.ams.org/tran/2003-355-12/S0002-9947-03-03117-9/) ([PDF](https://pnp.mathematik.uni-stuttgart.de/igt/eiserm/publications/geomchar.pdf)).
- **The "β' empty" case for twisting along an unknot:** for each m, only finitely many n have K_n isotopic to K_m. One of the results in my last search cites this as a known theorem. The summary didn't say which, but the likeliest is [Twist families of L-space knots](https://arxiv.org/pdf/1506.04455). This part is already known without the hypothesis.
- **Long meridian for braid powers, so the closure is hyperbolic:** a paper my search summary didn't clearly identify, probably one of [1902.05513](https://arxiv.org/abs/1902.05513v2) or [2203.01402](https://arxiv.org/pdf/2203.01402). See also [Cusp shape and fractional Dehn twists](https://arxiv.org/pdf/2411.08966).
- **Status of the hypothesis:** listed as an open conjecture in [Problems on invariants of knots and 3-manifolds](https://arxiv.org/pdf/math/0406190).

**Verdict:** not worth keeping as a consequence of the wild hypothesis. The statement itself is neat, and would be better pursued as an unconditional theorem via Dehn filling and JSJ.
