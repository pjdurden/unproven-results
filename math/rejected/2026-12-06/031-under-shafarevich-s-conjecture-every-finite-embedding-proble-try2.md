# Under Shafarevich's conjecture, every finite embedding problem over ℚ^ab has a proper solution

- Hypothesis: #31 Shafarevich freeness conjecture ([file](../../hypotheses/031-shafarevich-freeness-conjecture.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [031-under-shafarevich-s-conjecture-every-finite-embedding-proble-try2.lean](031-under-shafarevich-s-conjecture-every-finite-embedding-proble-try2.lean)

## Result

Let G = Gal(ℚ̄/ℚ^ab) with its Krull topology. The result assumes one arithmetic premise: ℚ^ab has infinitely many quadratic extensions. Formally, there are infinitely many continuous homomorphisms G → ℤ/2. Under this premise the conclusion is as follows. Let π : E → H be any surjection of finite groups. Let φ : G → H be any continuous surjection, that is, any Galois extension L/ℚ^ab with group H. Then there is a continuous **surjection** ψ : G → E with π ∘ ψ = φ. In Galois terms, L sits inside a Galois extension M/ℚ^ab with Gal(M/ℚ^ab) ≅ E, and restriction from M to L matches π.

The premise is true by Kummer theory, but it is not formalized here; it appears in the statement as an explicit assumption. Take H trivial: then every finite group E is a Galois group over ℚ^ab. The result is stronger than that. Every such realization can also be arranged to extend any given extension along any given quotient map.

## How it follows from the hypothesis

1. Unpack the hypothesis. We get a set X, a map ι : X → G converging to 1, and the universal property: every finitely supported f : X → K into a finite group K extends to exactly one continuous homomorphism.
2. **X is infinite.** If X were finite, then χ ↦ χ ∘ ι would map continuous homomorphisms G → ℤ/2 into the finite set of functions X → ℤ/2. By the uniqueness half of the universal property, this map is injective. That would bound the number of quadratic extensions, contradicting the premise.
3. φ is continuous, so ker φ is an open subgroup. The convergence condition then says S = {x : φ(ι x) ≠ 1} is finite.
4. X is infinite and S is finite, so X \ S is infinite. Choose an injective map j : ker π → X \ S. This uses a bijection with some Fin n followed by an embedding of ℕ into X \ S.
5. Fix a lift L : H → E with π ∘ L = id and L(1) = 1. Define f : X → E by f(j k) = k and f(x) = L(φ(ι x)) for every other x. The support of f lies inside range(j) ∪ S, so it is finite. The universal property gives a continuous ψ with ψ ∘ ι = f.
6. Check that π ∘ ψ is continuous: each of its fibres is a finite union of fibres of ψ. Check π ∘ ψ = φ on ι: on range(j) both sides equal 1, because k ∈ ker π and j avoids S; elsewhere π ∘ L = id. Uniqueness in the universal property for H then gives π ∘ ψ = φ.
7. **ψ is surjective.** Its image contains ker π, since ψ(ι(j k)) = k. Its image also maps onto H, because π ∘ ψ = φ is surjective. So for any e ∈ E, pick g with π(ψ g) = π(e). Then (ψ g)⁻¹e lies in ker π, so it equals ψ(g′) for some g′, and e = ψ(g g′).

## Why the hypothesis is needed

The conclusion implies that every finite group is a Galois group over ℚ^ab. Whether that holds is open. No unconditional route is known for nonsolvable groups, while the prosolvable case is covered by Iwasawa's theorem. The previously rejected result, projectivity, only gives weak solutions, where ψ need not be onto. That is the known "cd ≤ 1" half. Proper solutions are exactly where freeness of infinite rank is used, in steps 2, 4 and 7.

Freeness of finite rank would not be enough either. For example, ℤ̂ is free of rank 1 and maps onto ℤ/2. The embedding problem ℤ/2 × ℤ/2 → ℤ/2 has no proper solution, because ℤ̂ has no quotient isomorphic to (ℤ/2)². The argument therefore combines the full universal property, including its uniqueness clause, with arithmetic input that forces infinite rank.

```lean
/-- A homomorphism into a finite discrete group is continuous iff all fibres are open. -/
def FibresOpen {G K : Type} [Group G] [TopologicalSpace G] [Group K] (φ : G →* K) : Prop :=
  ∀ k : K, IsOpen ((φ : G → K) ⁻¹' {k})

/-- If `ℚ^ab` has infinitely many quadratic extensions, then every finite embedding problem
for its absolute Galois group has a proper (surjective) solution. -/
def Result : Prop :=
  Set.Infinite {χ : GalQAb →* Multiplicative (ZMod 2) | FibresOpen χ} →
  ∀ (H E : Type) [Group H] [Finite H] [Group E] [Finite E] (π : E →* H),
    Function.Surjective π → ∀ φ : GalQAb →* H, FibresOpen φ → Function.Surjective φ →
      ∃ ψ : GalQAb →* E, FibresOpen ψ ∧ Function.Surjective ψ ∧ π.comp ψ = φ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Not worth keeping. The Result is a textbook half of Iwasawa's criterion, used here as a restatement of the hypothesis.

- **Match.** The English matches the Lean statement. FibresOpen means continuous into a discrete finite group. The quadratic-extension premise is an explicit assumption in both. φ is a continuous surjection and ψ is a continuous surjection with π∘ψ = φ. The English adds commentary, such as the ℤ̂ example and the claim that the premise holds by Kummer theory, but it does not add claims to the statement.
- **Why FROM_WILD is NO:**
  - Iwasawa's criterion (Iwasawa 1953; Fried–Jarden, Cor. 24.2) says a profinite group of countable rank is free if and only if every finite embedding problem has a proper solution. G_{ℚ^ab} has countable rank, so Shafarevich's conjecture is *equivalent* to "every finite embedding problem for G_{ℚ^ab} has a proper solution."
  - The Result is the easy direction of that equivalence: free of infinite rank ⇒ embedding problems are properly solvable. The proof (send the generators to the kernel, then use the universal property) is the standard textbook argument.
  - The premise "infinitely many quadratic extensions" only rules out finite rank, which is also standard.
  - So the Result restates the hypothesis through a known equivalence. It adds no new mathematical content.
- **Framing.** The "previously rejected projectivity" framing does not help: projectivity of G_{ℚ^ab} (cd ≤ 1) is known. The proper-solvability statement is the conjecture itself in the form Iwasawa gave it.
- **Novelty.** Search: "Iwasawa criterion free profinite group countable rank embedding problems proper solution Shafarevich conjecture Q^ab". The equivalence is stated explicitly in the sources below, including Encyclopedia of Math's Shafarevich conjecture entry, Harbater's survey, and Jarden's papers. Those sources also note that the solvable-kernel case is already proved unconditionally (Iwasawa).
- Sources:
  - [Encyclopedia of Math – Shafarevich conjecture](https://encyclopediaofmath.org/wiki/Shafarevich_conjecture)
  - [Harbater, freegal.pdf](https://www2.math.upenn.edu/~harbater/freegal.pdf)
  - [Harbater, sc1.pdf](https://www2.math.upenn.edu/~harbater/sc1.pdf)
  - [Harbater, semifree.pdf](https://www2.math.upenn.edu/~harbater/semifree.pdf)
  - [Jarden, paper61](https://www.tau.ac.il/~jarden/Articles/paper61.pdf)
  - [Jarden, paper99](https://www.tau.ac.il/~jarden/Articles/paper99.pdf)
  - [arXiv math/0608584](https://arxiv.org/pdf/math/0608584)
  - [arXiv 0907.3082](https://arxiv.org/pdf/0907.3082)
  - [arXiv 0810.0845](https://arxiv.org/pdf/0810.0845.pdf)
  - [arXiv 1501.01227](https://arxiv.org/pdf/1501.01227)
