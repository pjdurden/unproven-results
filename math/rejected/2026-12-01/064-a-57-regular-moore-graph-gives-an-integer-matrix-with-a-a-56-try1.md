# A 57-regular Moore graph gives an integer matrix with A² + A = 56I + J

- Hypothesis: #64 The degree-57 Moore graph exists ([file](../../hypotheses/064-the-degree-57-moore-graph-exists.md), [Lean](../../formal/H064.lean))
- Date: 2026-12-01
- Status: REJECTED
- Lean: [064-a-57-regular-moore-graph-gives-an-integer-matrix-with-a-a-56-try1.lean](064-a-57-regular-moore-graph-gives-an-integer-matrix-with-a-a-56-try1.lean)

## Result
There is a symmetric 3250 × 3250 integer matrix A with these properties:
- every entry is 0 or 1;
- every diagonal entry is 0;
- A² + A = 56·I + J, where J is the all-ones matrix.

Entrywise, the last condition says (A·A + A)ᵢⱼ is 57 when i = j and 1 when i ≠ j.

## How it follows from the hypothesis
1. **Girth 5 gives a length bound.** Every cycle in the graph has length at least 5. This comes from unfolding `girth = egirth.toNat` and using `egirth ≤ length` for each cycle (`five_le_of_cycle`).
2. **No triangles.** Suppose a, b and c are pairwise adjacent. Then the closed walk a → b → c → a is a cycle of length 3, which contradicts step 1 (`no_triangle`).
3. **No 4-cycles.** Suppose v ≠ w and x ≠ y, with edges v–x, x–w, w–y and y–v. Then v → x → w → y → v is a cycle of length 4, which contradicts step 1 (`no_square`).
4. **Non-adjacent vertices have a common neighbour.** Diameter 2 means `ediam` is finite and equals 2. So for distinct, non-adjacent v and w we have `edist v w < 3`, and some walk from v to w has length at most 2. That walk cannot have length 0 (because v ≠ w) or length 1 (because they are not adjacent), so it has length 2. Its middle vertex is a common neighbour (`exists_middle`).
5. **The graph is strongly regular with parameters (3250, 57, 0, 1).**
   - Adjacent vertices have no common neighbours, by step 2.
   - Distinct non-adjacent vertices have at least one common neighbour, by step 4.
   - They have at most one, because two different common neighbours would form a 4-cycle, which step 3 rules out.
6. **Mathlib's identity for strongly regular graphs applies.** `IsSRGWith.matrix_eq` gives A² = 57·I + 0·A + 1·(adjacency matrix of the complement). The complement's matrix has entry 1 exactly when i ≠ j and i, j are not adjacent. Checking the three cases (i = j; adjacent; distinct and non-adjacent) gives (A² + A)ᵢⱼ = 57 when i = j and 1 otherwise.
7. **A is the required matrix.** Take A to be the integer adjacency matrix. It is symmetric, its entries are 0 or 1, and its diagonal is 0 because the graph has no loops.

## Why the hypothesis is needed
The argument also runs backwards. Any such matrix is the adjacency matrix of a triangle-free graph in which every two distinct non-adjacent vertices have exactly one common neighbour. That makes it a strongly regular graph srg(3250, 57, 0, 1), which is exactly a Moore graph of degree 57. So the Result is the open existence question written as an integer matrix equation.

Computation cannot reach the matrix condition either, because it is a 0/1 search over about 5·10⁶ entries. The spectral argument (Hoffman–Singleton) only shows that degree 57 is not ruled out; it does not produce a matrix. The proof here gets the matrix only from the graph that the hypothesis supplies.

```lean
/-- A symmetric 0/1 integer matrix of size 3250 with zero diagonal satisfying
`A^2 + A = 56 I + J`, stated entrywise. -/
def Result : Prop :=
  ∃ A : Matrix (Fin 3250) (Fin 3250) ℤ,
    A.IsSymm ∧ (∀ i j, A i j = 0 ∨ A i j = 1) ∧ (∀ i, A i i = 0) ∧
    ∀ i j, (A * A + A) i j = if i = j then 57 else 1
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: Not worth keeping. The result is the hypothesis rewritten as a matrix equation.

- **MATCH:** The English matches the Lean. "A² + A = 56I + J" gives 57 on the diagonal and 1 everywhere else, which is exactly the entrywise condition in Result. The English adds no extra claims.
- **FROM_WILD:** The writeup admits in "Why the hypothesis is needed" that the argument also runs backwards. A symmetric 0/1 matrix with zero diagonal and A² + A = (k−1)I + J is the adjacency matrix of a Moore graph of diameter 2 and degree k. Result is therefore equivalent to Hypothesis. It is a restatement, not a consequence of the wild part.
  - The proof only turns the graph conditions into a strongly regular graph srg(3250, 57, 0, 1) and then applies Mathlib's `IsSRGWith.matrix_eq`. That is textbook material from Hoffman and Singleton (1960).
  - The "wild" part of the hypothesis is the low symmetry: an automorphism group of order at most 375, so the graph is not vertex-transitive. Result never uses it.
  - The step "computation cannot reach the matrix" is irrelevant. It is a fact about how hard the open problem is, and the matrix condition is that same problem.
- **NOVELTY:** The identity A² + A = (k−1)I + J for Moore graphs of diameter 2 is the standard starting point of Hoffman and Singleton's 1960 paper. Course notes state it directly, and also mention the possible degree-57 graph on 3250 vertices. Search used: "Moore graph adjacency matrix A^2 + A - (k-1)I = J Hoffman Singleton degree 57".
  - [UBC Math 223 notes on Moore graphs](https://personal.math.ubc.ca/~anstee/math223/223Moore.pdf)
  - [Hoffman–Singleton graph (Wikipedia)](https://Www.Wikipedia.org/wiki/Hoffman-Singleton_graph)
  - [Strongly regular graph (Wikipedia)](https://www.wikipedia.com/wiki/Strongly_regular_graph)
  - [Moore graph (Wikipedia)](https://en.wikipedia.org/wiki/Moore_graph)
