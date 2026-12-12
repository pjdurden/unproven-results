# Every loop of nonperturbative closed-universe overlaps is a product of norms, so no geometric phase can build up

- Hypothesis: #22 A closed universe has only one quantum state ([file](../../hypotheses/022-a-closed-universe-has-only-one-quantum-state.md), [Lean](../../formal/H022.lean))
- Date: 2026-12-12
- Status: REJECTED
- Lean: [022-every-loop-of-nonperturbative-closed-universe-overlaps-is-a-try2.lean](022-every-loop-of-nonperturbative-closed-universe-overlaps-is-a-try2.lean)

## Result
Take a prepared closed-universe state a and any finite sequence of further preparations l1, ..., ln. The Bargmann loop amplitude

G(a,l1) G(l1,l2) ... G(ln,a)

equals G(a,a) G(l1,l1) ... G(ln,ln), so it is always a nonnegative real number.

Physically, overlaps around any cycle of prepared states never pick up a Pancharatnam/Berry geometric phase or a sign, for cycles of every length. Perturbatively the same preparations span an infinite-dimensional space, and nothing in the semiclassical description forces this.

## How it follows from the hypothesis
1. Fix three preparations x, y, z. By clause (ii), their 3×3 nonperturbative Gram matrix has rank at most 1. Multiply it on the left by a matrix that keeps rows x and y, and on the right by a matrix that keeps columns y and z. The result is the off-diagonal 2×2 minor [[G(x,y), G(x,z)], [G(y,y), G(y,z)]], whose rank is still at most 1.
2. A 2×2 matrix with nonzero determinant is invertible and so has rank 2. Hence this minor's determinant vanishes, which gives the three-state collapse identity G(x,y) G(y,z) = G(x,z) G(y,y).
3. Induction on the chain length uses step 2 to remove one middle state at a time: G(x,y1) G(y1,y2) ... G(yn,z) = G(y1,y1) ... G(yn,yn) G(x,z). Setting z = x gives the loop formula.
4. Each G(a,a) is nonnegative because the path integral gives a positive semidefinite 1×1 Gram matrix. A product of nonnegative reals is nonnegative, so every loop amplitude is ≥ 0.

## Why the hypothesis is needed
Without the collapse to one dimension, loops can be negative. Keep the orthonormal perturbative product deltaK, and let the nonperturbative product come from three-component feature vectors, which makes it positive semidefinite automatically:

- v0 = (1,1,0)
- v1 = (0,1,1)
- v2 = (1,0,-1)

Then G(0,1) = 1, G(1,2) = -1 and G(2,0) = 1, so the loop 0 → 1 → 2 → 0 has amplitude -1. Every axiom of `World` holds in this world, yet both the loop formula and nonnegativity fail.

```lean
open scoped ComplexOrder

/-- Product of overlaps along an open chain of preparations:
  `K x0 x1 * K x1 x2 * ... * K x_{n-1} x_n`. -/
def chainProd (K : ℕ → ℕ → ℂ) : List ℕ → ℂ
  | [] => 1
  | [_] => 1
  | x :: y :: rest => K x y * chainProd K (y :: rest)

/-- Bargmann loop amplitude `K a l1 * K l1 l2 * ... * K ln a`. -/
def loopProd (K : ℕ → ℕ → ℂ) (a : ℕ) (l : List ℕ) : ℂ :=
  chainProd K (a :: (l ++ [a]))

/-- Product of the norms of the states in a list. -/
def diagProd (K : ℕ → ℕ → ℂ) (l : List ℕ) : ℂ :=
  (l.map fun y => K y y).prod

/-- No geometric phase: every closed loop of nonperturbative overlaps equals the
  product of the norms of the states visited, hence is a nonnegative real number. -/
def Result (w : World) : Prop :=
  ∀ (a : ℕ) (l : List ℕ),
    loopProd w.G a l = w.G a a * diagProd w.G l ∧ 0 ≤ loopProd w.G a l
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says the loop G(a,l1)…G(ln,a) equals G(a,a)·∏G(li,li) and that it is a nonnegative real. That is exactly what `Result` says, and the empty-list case also checks out. Two small problems. First, G(y,y) is a squared norm, not a "norm." Second, the sentence "nothing in the semiclassical description forces this" is commentary that `Result` doesn't contain. Neither changes what is being claimed.
- **From the wild part: no.** The result only uses clause (ii), Gram rank ≤ 1, plus the modelling axiom `G_psd`. Clause (iii), the "real" part, is never used. Clause (i) is only decoration. Once you have rank ≤ 1 and PSD, the kernel factors as G(x,y) = v_x·conj(v_y) with scalar v. Every loop product is then ∏|v_i|², which is real and nonnegative. Put physically: in a one-dimensional Hilbert space every nonzero state lies on the same ray. Ray space is a single point, so Bargmann invariants and Pancharatnam/Berry phases have to be trivial. The result restates "dim ≤ 1" in the language of geometric phase and adds no physics. The counterexample showing the hypothesis is "needed" only shows that rank > 1 allows nontrivial loops, which is standard. A loop of −1 is just the real (sign) case of a nontrivial Bargmann invariant.
- **Novelty.** The fact itself is elementary linear algebra and a classical part of the Bargmann-invariant literature. Bargmann invariants depend only on rays, and what values they can take depends on dimension and Gram rank. I found no paper that applies it specifically to the Harlow–Usatyuk–Zhao closed universe. It is too trivial to count as new, though: anyone who accepts the HUZ one-dimensional Hilbert space gets "no geometric phase" for free. Not worth keeping.
- **Searches.** I ran one search: "Bargmann invariant one-dimensional Hilbert space trivial geometric phase rank one Gram matrix". It returned no source stating the rank-one case outright; the factorisation argument above is mine. Relevant sources:
  - [Mukunda et al., Bargmann invariants and off-diagonal geometric phases (quant-ph/0107006)](https://arxiv.org/pdf/quant-ph/0107006)
  - [Bargmann Invariants and Geometric Phases – a Generalised Connection (quant-ph/9907080)](https://arxiv.org/pdf/quant-ph/9907080)
  - [An Elementary Characterization of Bargmann Invariants (2506.17132)](https://arxiv.org/pdf/2506.17132)
  - [A Survey of Bargmann Invariants (2601.01858)](https://arxiv.org/html/2601.01858v1)
  - [HUZ source, 2501.02359](https://arxiv.org/abs/2501.02359)
