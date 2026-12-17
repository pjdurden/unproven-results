# Under Shafarevich's conjecture, Gal(Q̄/Q^ab) is trivial or maps continuously onto every finite cyclic group

- Hypothesis: #31 Shafarevich freeness conjecture ([file](../../hypotheses/031-shafarevich-freeness-conjecture.md), [Lean](../../formal/H031.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [031-under-shafarevich-s-conjecture-gal-q-q-ab-is-trivial-or-maps-try1.lean](031-under-shafarevich-s-conjecture-gal-q-q-ab-is-trivial-or-maps-try1.lean)

## Result
Let G be the absolute Galois group of Q^ab with its Krull topology. Then one of two things holds:
1. G is trivial, so Q^ab is algebraically closed.
2. For every n ≥ 1 there is a continuous surjective homomorphism from G onto the cyclic group Z/n. Continuous here means every fibre is open.

A consequence is that G is never a finite nontrivial group, so the degree [Q̄ : Q^ab] is either 1 or infinite.

## How it follows from the hypothesis
1. Take apart the freeness data. G is Hausdorff, and there is a map ι : X → G whose image topologically generates G. Every finite group H, with every almost-everywhere-trivial map f : X → H, gives a unique continuous homomorphism G → H extending f.
2. Case X empty. The range of ι is empty, so the subgroup it generates is the trivial subgroup {1}. In a Hausdorff (so T1) space, {1} is closed. The density condition then reads {1} = G, so every element of G is 1.
3. Case X nonempty: pick a point x₀ ∈ X. Fix n and take H = Z/(n+1), written multiplicatively. Let f send x₀ to the generator 1 and every other point to the identity. This f is nontrivial at only one point, so freeness gives a continuous φ : G → Z/(n+1) with φ(ι x₀) = 1.
4. φ is surjective. For a ∈ Z/(n+1), φ(ι x₀^{val a}) = val(a) · 1 = a.

## Why the hypothesis is needed
Proving this without the hypothesis means showing that Q^ab is either algebraically closed or has cyclic extensions of every degree. That requires real arithmetic input, for example:
- Kummer theory over Q^ab, which contains all roots of unity, together with a proof that 2^{1/n} has degree n over Q^ab;
- or an Artin–Schreier-type argument combined with a proof that Q^ab ≠ Q̄.

Neither is in Mathlib. The hypothesis supplies exactly the structure that rules out a finite nontrivial G: no relations among the generators, so any single generator can be sent onto a generator of any cyclic group.

```lean
/-- Either the absolute Galois group of `ℚ^ab` is trivial, or it surjects continuously
(open fibres) onto every finite cyclic group `ℤ/(n+1)`. -/
def Result : Prop :=
  (∀ g : GalQAb, g = 1) ∨
  ∀ n : ℕ, ∃ φ : GalQAb →* Multiplicative (ZMod (n + 1)),
    (∀ h : Multiplicative (ZMod (n + 1)),
      IsOpen ((φ : GalQAb → Multiplicative (ZMod (n + 1))) ⁻¹' {h})) ∧
    Function.Surjective φ
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The English statement says the same thing as the Lean `Result`. "Z/n for n ≥ 1" is the same as the Lean form `ZMod (n+1)` over all n : ℕ. "Continuous" is defined as "every fibre is open", which is exactly what the Lean code requires. Two pieces of the English go slightly past the Lean, but both are harmless glosses:
- "G trivial ⇔ Q^ab algebraically closed" is an interpretation. The Lean only says every automorphism is 1.
- The remark that [Q̄ : Q^ab] is 1 or infinite is presented as a consequence, not as part of `Result`.

**From the wild part: no.** The proof uses freeness in the most trivial way possible.
- **It is a special case of the hypothesis.** If you apply the universal property once, to a single generator, you get a surjection onto one finite cyclic group. That is a small piece of the conjecture's own stated consequence, "every finite group is a Galois group over Q^ab". Shafarevich's real content is that G_{Q^ab} has no relations and is free of countable rank. That content is never used.
- **The result is already known to be true without the conjecture.** G_{Q^ab} is not trivial and has continuous surjections onto every Z/n. Two standard arguments show this:
  - Kuyk's theorem says abelian extensions of Hilbertian fields are Hilbertian, so Q^ab is Hilbertian. A Hilbertian field has Galois extensions with every finite abelian group, and in particular every cyclic group. Q^ab also contains all roots of unity, so Kummer theory gives cyclic extensions of every degree directly.
  - Iwasawa's theorem says the maximal prosolvable quotient of G_{Q^ab} is free prosolvable of countable rank. So every finite solvable group, cyclic groups included, is a Galois group over Q^ab. That is unconditional.
- **One branch is empty.** The first disjunct ("G is trivial") never actually happens.
- **The "why the hypothesis is needed" section is misleading.** "Not in Mathlib" is a gap in the library, not an open mathematical problem.

**Novelty: known.** One web search found Harbater's notes, which state that by Iwasawa's theorem every finite solvable group occurs over Q^ab. It also found Kuyk–Lenstra on abelian extensions of Hilbertian fields. The search did not turn up a page saying in one line "Q^ab is Hilbertian". That step follows from Kuyk's theorem plus the fact that Q is Hilbertian, and I'm relying on background knowledge for it.

**Verdict:** not worth keeping. The result is a trivial special case of the hypothesis, and it is already a known unconditional theorem.

Sources:
- [Harbater, notes on Galois groups / Shafarevich conjecture (sc1.pdf)](https://www2.math.upenn.edu/~harbater/sc1.pdf)
- [Kuyk–Lenstra, Abelian extensions of arbitrary fields](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1975c/art.pdf)
- [A group theoretical version of Hilbert's theorem 90 (arXiv 1502.01146)](https://arxiv.org/pdf/1502.01146)
- [Hilbertian fields and Hilbert's irreducibility theorem (arXiv 1809.10977)](https://arxiv.org/pdf/1809.10977)
