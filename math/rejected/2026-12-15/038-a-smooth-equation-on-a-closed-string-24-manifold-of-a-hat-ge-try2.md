# A smooth equation on a closed string 24-manifold of A-hat genus 1 whose smooth solutions number exactly the order of the Monster and form a simple group

- Hypothesis: #38 Monster manifold ([file](../../hypotheses/038-monster-manifold.md), [Lean](../../formal/H038.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [038-a-smooth-equation-on-a-closed-string-24-manifold-of-a-hat-ge-try2.lean](038-a-smooth-equation-on-a-closed-string-24-manifold-of-a-hat-ge-try2.lean)

## Result

There is a closed connected smooth string 24-manifold M, with A-hat genus 1 and vanishing A-hat genus twisted by TM, together with one smooth function D : M × M → ℝ. Consider the equation

D(p, h(p)) = 0 for all p in M,

where the unknown h : M → M is any smooth map, not assumed injective, surjective or of finite order. Then:

1. The equation has exactly 808017424794512875886459904961710757005754368000000000 smooth solutions.
2. Every zero (p, q) of D lies on the graph of a solution.
3. Solutions are closed under composition, and each one is a diffeomorphism whose inverse is also a solution.
4. Two solutions that agree on some nonempty open set, however small, are equal.
5. Suppose a family of solutions contains a solution other than the identity, and is closed under composition and under conjugation by solutions. Then it contains every solution.

So a single scalar equation has a finite solution set of exactly Monster order, and that set is a simple group under composition.

## How it follows from the hypothesis

1. **The equation.** Let G be the Monster acting on M, and let f : M → ℝ^N be the smooth injective map from the hypothesis. Put D(p, q) = ∏_g ∑_i (f(q)_i − f(g·p)_i)², the product over g of the squared distances from f(q) to f(g·p). This is smooth, and it vanishes exactly when q lies in the orbit of p (`smoothD_gen`, `zeroD`).
2. **Solutions agree with a group element somewhere.** If h solves the equation, M is the union of the finitely many closed sets {h = g·}. By Baire, one of them has interior. Then k = g⁻¹·h is a smooth map that is the identity on a nonempty open set and sends each point into its own orbit (`solution_is`).
3. **Iterates stabilise.** With r = |G|!, pigeonhole on orbits gives k^(2r) = k^r, although k is not known to be invertible (`iter_stable`).
4. **Derivative estimate.** Let p be in the closure of the interior of the fixed set of k. In a chart at p, every iterate of k has derivative the identity at p. So for nearby points x and y, each iterate changes the difference x − y by at most half its length (`near_id`).
5. **Averaging.** The sum of the chart values of k^r, ..., k^(2r−1) is unchanged when q is replaced by k(q), by step 3. Step 4 then forces k(q) = q near p (`sum_aux`, `rigid`).
6. **Connectedness.** The interior of the fixed set of k is open, closed and nonempty, so k is the identity and h = g.
7. **Counting.** Solutions are therefore exactly the elements of G. Faithfulness makes the correspondence bijective, which gives the count (`sol_iff`, `sol_card`).
8. **Simplicity.** A family as in item 5 of the Result corresponds to a nontrivial normal subgroup of G, since inverses are positive powers in a finite group. Hence it is everything (`sol_simple`).

## Why the hypothesis is needed

The count and the simplicity both come from the Monster action. Conversely, the solutions of such an equation would themselves form a simple group of Monster order acting faithfully and smoothly on M. So the Result cannot be reached without settling the open part of the claim.

- **What is general.** Steps 2 to 6 work for any finite group acting smoothly on a closed connected manifold.
- **What the genera do.** The string condition and the two genus values are carried over from the hypothesis to the same M. They are not used in the rigidity argument.
- **Conditional status.** The Result is conditional on the hypothesis. The review quoted in the request reports a preprint claiming that no such Monster action exists. If that is right, the implication holds only vacuously.

```lean
/-- `h` is a smooth solution of the equation `D (p, h p) = 0`. No invertibility is assumed. -/
def IsSolution {M : Type} [TopologicalSpace M] [ChartedSpace E24 M]
    (D : M × M → ℝ) (h : M → M) : Prop :=
  ContMDiff I24 I24 ((⊤ : ℕ∞) : WithTop ℕ∞) h ∧ ∀ p, D (p, h p) = 0

/-- There is a closed connected smooth string 24-manifold with A-hat genus 1 and vanishing
twisted genus, and one smooth function `D` on `M × M`, such that the equation `D (p, h p) = 0`
has exactly as many smooth solutions `h : M → M` as the Monster has elements. The solutions
pass through every zero of `D`, are closed under composition, are invertible, are determined
by their values on any nonempty open set, and form a simple group. -/
def Result : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace E24 M)
    (_ : IsManifold I24 ((⊤ : ℕ∞) : WithTop ℕ∞) M) (_ : IsManifold I24 1 M)
    (_ : T2Space M) (_ : CompactSpace M) (_ : ConnectedSpace M),
    IsStringManifold M ∧
    (∃ (N : ℕ) (f : M → EuclideanSpace ℝ (Fin N))
      (v : (p : M) → Fin 24 → TangentSpace I24 p),
      ContMDiff I24 (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N)))
        ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
      Function.Injective f ∧
      IsOrientedFrame f v ∧
      ahatGenus f v = 1 ∧
      ahatGenusTwisted f v = 0) ∧
    ∃ D : M × M → ℝ,
      ContMDiff (I24.prod I24) (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) D ∧
      Nat.card {h : M → M // IsSolution D h} = monsterOrder ∧
      (∀ p q : M, D (p, q) = 0 → ∃ h : M → M, IsSolution D h ∧ h p = q) ∧
      (∀ a b : M → M, IsSolution D a → IsSolution D b → IsSolution D (a ∘ b)) ∧
      (∀ a : M → M, IsSolution D a → ∃ b : M → M, IsSolution D b ∧ b ∘ a = id ∧ a ∘ b = id) ∧
      (∀ a b : M → M, IsSolution D a → IsSolution D b →
        (∃ W : Set M, IsOpen W ∧ W.Nonempty ∧ ∀ p ∈ W, a p = b p) → a = b) ∧
      (∀ T : Set (M → M), (∀ a ∈ T, IsSolution D a) → (∃ a ∈ T, a ≠ id) →
        (∀ a ∈ T, ∀ b ∈ T, a ∘ b ∈ T) →
        (∀ a ∈ T, ∀ s s' : M → M, IsSolution D s → IsSolution D s' → s ∘ s' = id →
          s ∘ a ∘ s' ∈ T) →
        ∀ h : M → M, IsSolution D h → h ∈ T)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND

NOTES:

**Verdict:** not worth keeping as a consequence of the wild hypothesis. It is the hypothesis rewritten as an equation, plus a general lemma about finite group actions.

**MATCH**
- Each English clause has a counterpart in `Result`:
  - M is closed, connected, smooth and string, with genus 1 and twisted genus 0, and D is smooth.
  - The number of solutions is `monsterOrder`, and the decimal given is the correct Monster order.
  - Every zero of D lies on the graph of a solution.
  - Solutions are closed under composition and have two-sided inverses that are also solutions.
  - Two solutions that agree on a nonempty open set are equal.
  - Any family closed under composition and conjugation that contains a non-identity solution contains every solution.
- `IsSolution` assumes only smoothness, as the English says.
- I spot-checked the string and genus definitions (the A-hat logarithm, the Chern character, signs and normalisation) and found no mismatch.
- "The Result cannot be reached without settling the open part" is commentary, not part of `Result`. I did not count it against MATCH.

**FROM_WILD**
- **It is a restatement.** `Result` gives the hypothesis straight back. The solutions form a finite simple group of Monster order under composition. They act faithfully and smoothly on the same M, with the same string and genus data. The author's own text concedes this. So `Result` is equivalent to `Hypothesis`, with "G acts on M" recoded as "G is the solution set of D(p, h(p)) = 0". Your criteria make a restatement a NO.
- **The Monster is only plugged in.** Let any finite group G act smoothly and faithfully on a closed connected manifold that has a smooth injective map f to ℝ^N. Then D(p,q) = ∏_g |f(q) − f(g·p)|² has exactly G as its smooth solutions. The proof uses nothing specific to the Monster: `monsterOrder` and simplicity go in and come out unchanged.
- **The special geometry is decorative.** The string condition, A-hat genus 1, the vanishing twisted genus and dimension 24 are copied across and never used. The author admits this too. Nothing about moonshine, elliptic genera or the topology of M is derived.
- **What is left is ordinary mathematics.** The only real content is the rigidity lemma: a smooth map sending each point into its own G-orbit is a single group element. That holds whether or not the hypothesis does.

**NOVELTY**
- I found no source stating this "equation with exactly Monster-many solutions" result. NOT FOUND applies to that packaged statement only.
- The rigidity lemma has close relatives, so I would not call it new:
  - "On the structure of a class of equivariant maps" (Bull. Austral. Math. Soc.). According to the search summary, its Lemma 2 says that an orbit-preserving homeomorphism of a compact G-manifold, G finite, that equals g at one suitable point equals g everywhere. I did not read the paper itself. https://resolve.cambridge.org/core/services/aop-cambridge-core/content/view/D10861F20B61C41BBB362109BD41F118/S0004972700005682a.pdf/on-the-structure-of-a-class-of-equivariant-maps.pdf
  - From memory, not confirmed by search: Moerdijk–Mrčun, *Introduction to Foliations and Lie Groupoids*, Lemma 2.11, and an appendix lemma in Moerdijk–Pronk. Both give the version for diffeomorphisms or embeddings on connected open sets.
  - Orbifold papers on lifts of the identity look relevant, but their PDFs came back unreadable, so I could not check their hypotheses: https://arxiv.org/pdf/0810.1070, https://arxiv.org/pdf/math/0608526, https://arxiv.org/pdf/1001.0668
- Dropping invertibility of h may be a small extension. I did not find that exact version.

**Status of the hypothesis**
- The sources found say that M exists and the Monster action is open: https://arxiv.org/pdf/1911.10534, https://arxiv.org/pdf/2103.11413, https://arxiv.org/pdf/2110.11022
- I could not find the preprint claiming that no such action exists. If it is right, both `Hypothesis` and `Result` are false and the implication is vacuous.

**Searches run**
- Orbit-preserving maps equal to a group element (two searches, one for the non-invertible case).
- Monster action on a 24-dimensional string manifold (two searches, one aimed at nonexistence).
- Smooth equations whose solution set is a finite simple group or the Monster.
