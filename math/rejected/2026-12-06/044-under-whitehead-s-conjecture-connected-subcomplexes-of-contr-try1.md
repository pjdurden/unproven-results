# Under Whitehead's conjecture, connected subcomplexes of contractible 2-complexes have no higher homotopy

- Hypothesis: #44 Whitehead asphericity conjecture ([file](../../hypotheses/044-whitehead-asphericity-conjecture.md), [Lean](../../formal/H044.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [044-under-whitehead-s-conjecture-connected-subcomplexes-of-contr-try1.lean](044-under-whitehead-s-conjecture-connected-subcomplexes-of-contr-try1.lean)

## Result
Let `C` be a nonempty CW complex of dimension at most 2 that contracts onto each of its points, with that point held fixed throughout. For CW complexes this is the same as being contractible. Then every connected subcomplex `E` of `C` is aspherical: `π_n(E, e)` is trivial for every `n ≥ 2` and every basepoint `e`.

Example: take any finite contractible 2-complex, such as the dunce hat or Bing's house. Delete any set of open cells that leaves a connected subcomplex. That subcomplex can never contain an essential 2-sphere or any other nontrivial higher homotopy class.

## How it follows from the hypothesis
1. **Contractible implies connected** (`isConnected_of_pc`). Fix a point `c` and a contraction `H` onto it. Each point `a` is joined to `c` by the path `t ↦ H(t, a)`. So `C` is path-connected, hence connected, and `IsConnected C` holds as a subset of `X`.
2. **Contractible to each point implies aspherical** (`aspherical_of_pc`). Fix `n ≥ 2` and a basepoint `y`, and let `H` contract `C` onto `y` while fixing `y`. Let `p : I^n → C` be a map that sends the boundary of the cube to `y`. Set `F(t, s) = H(t, p(s))`. This is a homotopy from `p` to the constant map at `y`. It keeps the boundary of the cube fixed: on the boundary `p(s) = y`, so `F(t, s) = H(t, y) = y = p(s)`. So every class in `π_n(C, y)` equals the class of the constant map, and `π_n(C, y)` has at most one element.
3. **Apply the hypothesis.** `C` has dimension at most 2, is connected by step 1, and is aspherical by step 2. Whitehead's conjecture then makes every connected subcomplex `E` aspherical.

## Why the hypothesis is needed
Steps 1 and 2 are about the ambient complex `C` only. They say nothing about a subcomplex `E`. Deleting cells breaks the contraction, and a subcomplex of a contractible 2-complex can have a very complicated fundamental group. Showing that `π_2(E)` vanishes is exactly what Whitehead's question asks. Even for subcomplexes of finite contractible 2-complexes this is open: no known argument rules out an essential 2-sphere appearing after cells are deleted. The conclusion about `E` comes only from the conjecture.

```lean
open Topology Topology.RelCWComplex

/-- `Y` contracts onto each of its points by a homotopy fixing that point throughout. -/
def PointedContractible (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∀ y : Y, ∃ H : C(unitInterval × Y, Y),
    (∀ p, H (0, p) = p) ∧ (∀ p, H (1, p) = y) ∧ ∀ t, H (t, y) = y

/-- Every connected subcomplex of a nonempty contractible CW complex of dimension
at most 2 is aspherical. -/
def Result : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
    (∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)) →
    C.Nonempty → PointedContractible C →
    ∀ E : Subcomplex C, IsConnected E.carrier → IsAsphericalSpace E.carrier
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** The English matches the Lean Result. `PointedContractible` asks that C contract onto each of its points while holding that point fixed. For CW complexes this is the same as ordinary contractibility, because CW complexes are well-pointed, so the English is entitled to call it "contractible". Both versions ask for a nonempty C of dimension at most 2 and conclude that every connected subcomplex is aspherical, with π_n trivial for every n ≥ 2 and every basepoint. The headline overstates nothing.

**Not from the wild part.** The Result is just the Hypothesis applied to a special case:
- Steps 1 and 2 are routine: a contractible C is connected and aspherical.
- Step 3 then plugs C directly into the conjecture.
- The hypothesis supplies the entire conclusion, and only by this direct substitution. Nothing new is derived from it.

The Result is also the textbook equivalent form of the conjecture. A subcomplex of an aspherical 2-complex X lifts to a subcomplex of its universal cover, which is a contractible 2-complex. So "connected subcomplexes of contractible 2-complexes are aspherical" is equivalent to Whitehead's conjecture, not a consequence of it. The write-up's own "Why the hypothesis is needed" section admits that this case is exactly Whitehead's question. The extra fixed-point condition in `PointedContractible` only narrows the class of C without adding anything. The Result is a restatement or special case of the hypothesis and is not worth keeping.

**Known.** The search "Whitehead asphericity conjecture subcomplex of contractible 2-complex equivalent formulation Howie" turned up:
- Gersten states that the conjecture is equivalent to asking whether a connected subcomplex of a contractible 2-complex is aspherical. He also notes that such subcomplexes have H_2 = 0 ,  https://arxiv.org/pdf/1501.06875
- Fisher, *Contractible complexes and non-positive immersions*, works throughout in the subcomplex-of-a-contractible-2-complex setting, including Howie's question ,  https://arxiv.org/pdf/2210.02304
- Cerdeiro–Minian discuss Howie's reductions of the conjecture ,  https://arxiv.org/pdf/1203.5348
- Related analogs of the conjecture ,  https://arxiv.org/pdf/2105.00281
- A 2023 preprint by Kawauchi claims a full proof. It is unverified and does not affect this verdict ,  https://arxiv.org/pdf/2303.04368v1
- Background: https://en.wikipedia.org/wiki/Whitehead_conjecture
