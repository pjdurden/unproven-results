# Under the hypothesis, a twist family of knots whose knot type repeats periodically never changes knot type

- Hypothesis: #50 Vassiliev invariants classify knots ([file](../../hypotheses/050-vassiliev-invariants-classify-knots.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [050-under-the-hypothesis-a-twist-family-of-knots-whose-knot-type-try1.lean](050-under-the-hypothesis-a-twist-family-of-knots-whose-knot-type-try1.lean)

## Result
Take a braid word β on n strands whose closure is a knot, and a generator σ_i with i+1 < n. For each k, let K_k be the closure of σ_i^(2k) β, which is K_0 with k extra full twists added at the crossing σ_i. Suppose the knot type of K_k is periodic in k: for some p ≥ 1, K_{k+p} is isotopic to K_k for every k. Then every K_k is isotopic to K_0.

## How it follows from the hypothesis
1. Each K_k is a knot. A full twist σ_i² acts trivially on the strands, so K_k induces the same strand permutation as K_0 (`perm_twist`, `twist_knot`). Changing crossings keeps the permutation as well (`flipAt_fst`, `perm_flipAt`).
2. Untwisting lemma (`twist_isotopic`). Start from σ_i^(R+q) β and change any set T of crossings among its last q letters, with q ≤ R. The result is Markov equivalent to σ_i^(R+q-2|T|) β. The proof is by induction on q, using free cancellation of σ_i σ_i⁻¹ (`flipAt_append_cons`, `flipAt_congr`).
3. Finite type gives polynomial behaviour. Let v be a finite type invariant of order m and set u(k) = v(K_k). Apply the finite type condition to K_{y+m+1}, with S the last m+1 crossings of its twist block. By step 2, the term for T is u(y + m + 1 - |T|). A powerset induction (`alt_sum`) shows that the alternating sum equals the (m+1)-th forward difference of u at y. So that difference is zero for every y (`twist_fd`).
4. Periodic polynomials are constant. Isotopy invariance and the periodicity assumption give u(k+p) = u(k). If a sequence is periodic and its (m+1)-th difference is zero, then its first difference is zero. Induct on m. The base fact is that a periodic sequence with constant first difference d has d·p = u(p) - u(0) = 0, so d = 0 (`key_period`, `periodic_const`). Hence u is constant (`fd_const`).
5. So every finite type invariant takes the same value on K_k and K_0, and the hypothesis gives that K_k and K_0 are isotopic (`main`).

## Why the hypothesis is needed
Every premise of the Result is a statement that some knots are isotopic, and the conclusion asks for new isotopies. Without the hypothesis, the only way to prove that the K_k are all isotopic is to build explicit Markov moves between them, and periodicity of the family gives no such moves. Ruling out a nontrivial periodic twist family by other means would need deep 3-manifold topology that Mathlib does not have. The hypothesis supplies the missing step: knots that agree on every finite type invariant are isotopic. Finite type invariants grow polynomially in the number of twists, so periodicity forces them to agree on the whole family.

```lean
/-- `K_k`: the closure of `σ_i^(2k) β`, i.e. the knot `(n, β)` with `k` extra full twists
inserted at the crossing `σ_i`. -/
def twistKnot (n i : ℕ) (w : BWord) (k : ℕ) : ℕ × BWord :=
  (n, List.replicate (2 * k) (i, true) ++ w)

/-- A twist family whose knot type is periodic in the number of twists is constant. -/
def Result : Prop :=
  ∀ (n i : ℕ) (w : BWord) (p : ℕ), i + 1 < n → IsKnotWord (n, w) → 0 < p →
    (∀ k, Isotopic (twistKnot n i w (k + p)) (twistKnot n i w k)) →
    ∀ k, Isotopic (twistKnot n i w k) (n, w)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** `twistKnot n i w 0` reduces to `(n, w)`, which is K_0. The premises in Lean are i+1<n, that (n,w) is a knot word, p>0, and K_{k+p} ≅ K_k for all k. Those are exactly the English premises, and the conclusion "every K_k ≅ K_0" matches too. The English adds nothing.

- **Not from the wild part (1): the analytic core is already published.** The key step says finite type invariants are polynomial along twist sequences, so periodicity makes them constant. That is the Dean–Trapp theorem: a Vassiliev invariant of degree ≤ m is a polynomial of degree ≤ m on any twist sequence (Trapp, "Twist sequences and Vassiliev invariants", JKTR 3 (1994) 391–405). A periodic polynomial is constant, which is a short exercise. The hypothesis is then used once, as a black box, to turn "all invariants agree" into "isotopic". That is a direct instance of the conjecture, not a real use of what makes it wild.

- **Not from the wild part (2): the Result follows from known topology and may be vacuous.** Twisting at σ_i means twisting along an unknotted circle c around two parallel braid strands. So lk(K, c) = 2, and K has winding number 2 in the solid torus S³ − N(c). That means K is neither inside a ball nor a core. Kouno–Motegi–Shibuya ("Twisting and knot types", J. Math. Soc. Japan, 1992) and later Motegi–Shibuya work show that such twist families contain infinitely many distinct knot types. I remember their exact statement as "mutually distinct" but could not confirm it online. Even the weaker "infinitely many distinct types" contradicts periodicity, because a period-p family has at most p types. So the premise is never satisfied and the Result holds without the hypothesis. The write-up claims that ruling this out "would need deep 3-manifold topology". That only shows the topology is missing from Mathlib; it is still known mathematics. As an independent check, the signature along such twist sequences grows without bound, which Trapp uses to show signature is not finite type.

- **Verdict.** This adds nothing to the Vassiliev classification conjecture. It is Dean–Trapp polynomiality plus a trivial use of the hypothesis, and the conclusion is already true by known twisting results. Not worth keeping.

- **Searches.** I searched for Kouno–Motegi–Shibuya twisting/knot types and for Trapp's twist sequences paper. Neither search returned the papers themselves, so the statements above rest on secondary sources and memory.

Sources:
- [Trapp, JKTR 1994 (World Scientific)](https://worldscientific.com/doi/10.1142/S0218216594000289)
- [Eisermann, geometric characterization (cites the Dean/Trapp polynomial criterion)](https://pnp.mathematik.uni-stuttgart.de/igt/eiserm/publications/geomchar.pdf)
- [Chrisman, Twist lattices (arXiv 0908.1538)](https://arxiv.org/pdf/0908.1538)
- [Ikeda, Pacific J. Math 161(2) 1993 (cites KMS twisting results)](https://msp.org/pjm/1993/161-2/p09.xhtml)
- [Motegi–Shibuya et al., Kobe repository](https://da.lib.kobe-u.ac.jp/da/kernel/E0003768/E0003768.pdf)
- [Twisted unknots](https://math.utep.edu/faculty/manouh/twisted_unknots.pdf)
