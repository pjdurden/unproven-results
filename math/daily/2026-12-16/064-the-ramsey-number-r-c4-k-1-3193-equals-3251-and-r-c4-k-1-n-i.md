# The Ramsey number R(C4, K_{1,3193}) equals 3251, and R(C4, K_{1,n}) is n+57 or n+58 for 3136 ≤ n ≤ 3192

- Hypothesis: #64 The degree-57 Moore graph exists ([file](../../hypotheses/064-the-degree-57-moore-graph-exists.md), [Lean](../../formal/H064.lean))
- Date: 2026-12-16
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); proof attempts without the hypothesis failed (evidence, not proof); not reviewed by a human; rebuilt and re-read at 9pm
- Lean: [064-the-ramsey-number-r-c4-k-1-3193-equals-3251-and-r-c4-k-1-n-i.lean](064-the-ramsey-number-r-c4-k-1-3193-equals-3251-and-r-c4-k-1-n-i.lean)
- Paper (preprint): [064-the-ramsey-number-r-c4-k-1-3193-equals-3251-and-r-c4-k-1-n-i.pdf](064-the-ramsey-number-r-c4-k-1-3193-equals-3251-and-r-c4-k-1-n-i.pdf) ([LaTeX source](064-the-ramsey-number-r-c4-k-1-3193-equals-3251-and-r-c4-k-1-n-i.tex)), DOI [10.5281/zenodo.25430097](https://doi.org/10.5281/zenodo.25430097)

## Result

R(C4, K_{1,n}) is the least N such that every red/blue colouring of the edges of the complete graph on N vertices contains a red 4-cycle or a blue star with n leaves. In graph terms, every graph on N vertices contains a 4-cycle or has a vertex with at least n non-neighbours.

1. R(C4, K_{1,3193}) = 3251 exactly.
2. For each of the 57 values 3136 ≤ n ≤ 3192, R(C4, K_{1,n}) is either n+57 or n+58.

The statement mentions no regularity, girth, diameter or Moore graph. Triangles are allowed in the red graph.

## How it follows from the hypothesis

1. **Upper bound (`arrows_upper`).** Suppose n+58 ≤ N ≤ 3306 and a graph on N vertices has no 4-cycle and no vertex with n non-neighbours.
   - Every degree is then at least 58.
   - Fix a vertex v. The sets N(u) \ {v}, for u adjacent to v, are pairwise disjoint because there is no 4-cycle, and each has at least 57 elements.
   - They give at least 58·57 = 3306 vertices other than v, but only N−1 ≤ 3305 exist. This is a contradiction, so R(C4, K_{1,n}) ≤ n+58.
2. **Transfer (`lower_of_graph`).** If some graph on M vertices has no 4-cycle and no vertex with n non-neighbours, then restricting it to fewer vertices preserves both properties. Hence R(C4, K_{1,n}) > M.
3. **Local structure (`no_four`, `no_tri`).** Girth 5 rules out 3-cycles and 4-cycles in the hypothesised graph G.
4. **The exact value.** G has 3250 vertices, all of degree 57, so each vertex has 3192 non-neighbours. By step 2, R(C4, K_{1,3193}) > 3250. Step 1 with N = 3251 gives equality.
5. **Surgery (`deleted`).** For 3136 ≤ n ≤ 3192, choose a vertex v, delete it, and delete 3193−n of its neighbours. This leaves n+56 vertices. Every surviving vertex u loses at most one neighbour:
   - Two deleted neighbours of v both adjacent to u would form a 4-cycle.
   - Losing both v and a neighbour of v would form a triangle.

   So all remaining degrees are at least 56.
6. **The range.** A graph on n+56 vertices with minimum degree 56 has at most n−1 non-neighbours at each vertex. By step 2, R(C4, K_{1,n}) ≥ n+57, and step 1 gives at most n+58.

## Why the hypothesis is needed

The upper bounds are unconditional and follow the classical counting argument for C4 against stars. The lower bounds carry the wild content. They require 4-cycle-free graphs with minimum degree 57 on 3250 vertices, and with minimum degree 56 on n+56 vertices for every n in the range.

The usual source of such dense 4-cycle-free graphs is a projective plane with a polarity. The relevant order here is 56, which is not a prime power, and no plane of that order is known. I know of no unconditional construction reaching these values.

The result is also not a rewording of the hypothesis. An extremal colouring for part 1 only needs a 4-cycle-free graph on 3250 vertices with minimum degree 57. Triangles are permitted, and the counting bound at degree 57 is 57·56 = 3192, against 3249 available vertices. That slack of 57 means the counting does not force a Moore graph. Part 2 concerns different graphs, obtained by cutting G open, and uses triangle-freeness in an essential way.

The proof uses the order, the regularity and the girth. The diameter condition is not used separately.

```lean
/-- `G` contains a cycle of length four as a subgraph, not necessarily induced. -/
def HasFourCycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a

/-- `G` contains a star with `n` leaves as a subgraph. -/
def HasStar {V : Type*} (n : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ v : V, ∃ S : Finset V, S.card = n ∧ ∀ w ∈ S, G.Adj v w

/-- Every red/blue colouring of the edges of the complete graph on `N` vertices
(red is `G`, blue is its complement) has a red 4-cycle or a blue star with `n` leaves. -/
def Arrows (N n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin N), HasFourCycle G ∨ HasStar n Gᶜ

/-- The Ramsey number of the 4-cycle versus the star with `n` leaves. -/
def ramseyC4Star (n : ℕ) : ℕ := sInf {N : ℕ | Arrows N n}

/-- The Ramsey number of the 4-cycle versus the star with 3193 leaves is 3251, and for
`n` from 3136 to 3192 the Ramsey number is `n + 57` or `n + 58`. -/
def Result : Prop :=
  ramseyC4Star 3193 = 3251 ∧
    ∀ n : ℕ, 3136 ≤ n → n ≤ 3192 →
      ramseyC4Star n = n + 57 ∨ ramseyC4Star n = n + 58
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND

NOTES:

**MATCH**
- `HasFourCycle` (a≠c, b≠d, plus four adjacencies) is exactly a not-necessarily-induced C4. `HasStar n Gᶜ` is a vertex with at least n non-neighbours.
- `sInf` cannot be a junk value here. The stated values are positive, and sInf of the empty set is 0. "Arrows" is also monotone in N, so this is the usual Ramsey number.
- The headline and both numbered claims say exactly what `Result` says. Part 2 is only a two-value statement, and the English says so.
- At n = 3136 = 56², Parsons' bound n+⌈√n⌉+1 already excludes n+58, so the value there would be exactly n+57. The result is therefore not sharp at that endpoint, but it is not overstated.

**FROM_WILD**
- *Upper bounds:* these are classical (Parsons 1975) and unconditional. All the conditional content is in the lower bounds.
- *What the lower bounds need:* C4-free graphs with minimum degree 57 on 3250 vertices, and with minimum degree 56 on n+56 vertices (3192 to 3248).
- *Known constructions I checked by hand:*
  - Repeatedly deleting a vertex and its neighbours from the order-59 polarity graph reaches minimum degree 56 only at about 3364 vertices, which is too many.
  - An edge count shows that no induced subgraph of the order-59, 61 or 64 polarity graph has at most 3248 vertices and minimum degree 56.
  - Order 53 has maximum degree only 54.
  - The general bound n+√n−6n^{11/40} is far too weak.
  - This is not a proof that no unconditional construction exists. For larger orders, roughly 73 and up, my count is inconclusive.
- *Not a restatement:* part 1 needs only a C4-free graph on 3250 vertices with minimum degree 57, with triangles allowed. I see no easy way back to a Moore graph.
- *Weak points:*
  - Part 1 is close to direct. The Moore graph is itself the extremal colouring, and it meets Parsons' bound.
  - Part 2 is a short deletion argument. Some of it already follows from part 1 and known recursions. Chen's f(n+1) ≤ f(n)+2 gives n = 3192, and Boza's Theorem 6 gives n = 3136. I did not find the intermediate values following this way.
  - I still answer YES, because the existence of the graph is what supplies every new lower bound.

**NOVELTY**

I found no source stating R(C4, K_{1,3193}) = 3251, or the 3136–3192 range, conditionally or otherwise. There are close precedents, so the novelty is modest:
- **Harborth, "Some Ramsey Numbers for Complete Bipartite Graphs" (closest).** Search extracts say that at n = 3137, r(C4, K_{2,n}) = 3251 if and only if a (57,5)-Moore graph exists. This has the same graph, the same number 3251 and the same colouring, but the second graph is K_{2,n}, not a star. I saw this only in search extracts, because the PDF text was not readable through the fetch tool. https://ajc.maths.uq.edu.au/pdf/13/ocr-ajc-v13-p119.pdf
- **"Every C4-free graph on 49 vertices has a vertex of degree at most 6".** Search extracts say it uses the Hoffman–Singleton graph (degree 7) and deletes one vertex from it, in connection with R(C4, K_{1,m}). This is the degree-7 analogue of the method. The abstract page has no degree-57 statement, and the PDF was unreadable. https://hexagonmath.org/2611.00091v2
- **Boza, "Exact Values and Bounds for Ramsey Numbers of C4 Versus a Star Graph".** It has general recursions and small values. The fetched text reported no mention of Moore graphs or 3250. https://arxiv.org/html/2409.12770
- **Erdős problem 552 pages.** These give the general bounds, with no Moore graph mention found. The main page returned 403, so I saw it only through search extracts. https://www.erdosproblems.com/552, https://sinapsi.wiki/w/ppt2/p/erdos/552, https://github.com/teorth/erdosproblems/issues/457

Other papers that turned up:
- Zhang–Chen–Cheng, "Some values of Ramsey numbers for C4 versus stars", not opened: https://www.sciencedirect.com/science/article/pii/S107157971630096X
- "Projective planes and set multipartite Ramsey numbers for C4 versus star", PDF unreadable: https://arxiv.org/pdf/1710.06383
- Wu–Sun–Zhang–Radziszowski, C4 versus wheels and stars, PDF unreadable: https://www.cs.rit.edu/~spr/PUBL/cws14.pdf

Status of the hypothesis: Makhnev claims the graph does not exist (https://arxiv.org/pdf/2010.13443). Search extracts say another preprint disputes that proof, and a 2026 paper still calls existence undecided (https://arxiv.org/abs/2606.29183).

Searches run: C4 versus star with Moore graph, 3193, 3250 and 3251; Hoffman–Singleton with K_{1,43}; minimum-degree C4-free graphs on 3250 vertices; Erdős problems 552 and 85.

**Overall:** worth keeping as a modest conditional result. Cite Harborth's K_{2,3137} equivalence as the direct precedent, and have someone read that paper and Zhang–Chen–Cheng in full before claiming novelty.

## 9pm verification (clean Lean rebuild + separate agent)
Clean rebuild, axiom gate and kernel replay passed.

Blind reading:
I'll unfold each definition, state what it literally says with its junk cases, then say what `Result` amounts to. This is by reading only; I haven't compiled it.

**Nothing here is asserted as true.** All of these are `def`s. `Hypothesis` and `Result` are named propositions, with no theorem, axiom, proof, or stated implication between them.

## `Hypothesis`

There exist a simple graph G (undirected, loopless) on the 3250 labelled vertices 0,…,3249 and a decision procedure for its adjacency, such that all of these hold:

- **Regularity:** every vertex has exactly 57 neighbours.
- **Girth:** `G.girth = 5`. Natural-number girth is 0 for acyclic graphs, but 5 ≠ 0, so the junk value is excluded. G has a 5-cycle and no 3- or 4-cycle.
- **Diameter:** `G.diam = 2`. Natural-number diameter is 0 when the extended diameter is infinite (e.g. G disconnected), but 2 ≠ 0 excludes that. G is connected, any two vertices are at distance at most 2, and some pair is at distance exactly 2.

The decidability witness adds no mathematical content, since one always exists classically. It is there so that degrees can be formed.

The conditions are redundant. Since 3250 = 1 + 57 + 57·56, 57-regularity plus girth 5 already forces diameter 2, and 57-regularity plus diameter 2 forces girth 5. The existence of such a graph is a well-known open problem.

## `HasFourCycle G`

There are vertices a, b, c, d with a ≠ c, b ≠ d, and edges ab, bc, cd, da.

- The other four inequalities follow from looplessness, so all four vertices are distinct.
- Diagonals ac and bd may or may not be edges.
- It is false for any graph with fewer than 4 vertices, including the empty type.

## `HasStar n G`

There are a vertex v and a finite set S of **exactly** n vertices, all adjacent to v.

- This means some vertex has **at least** n neighbours (possibly infinitely many). The star need not be induced.
- v ∉ S automatically.
- **n = 0:** S is empty, so it holds exactly when V is nonempty.
- **V empty:** it is false for every n, including 0.

## `Arrows N n`

For every simple graph G on N labelled vertices, G has a 4-cycle, or some vertex v has at least n vertices that are different from v and not G-adjacent to it. The "or" is inclusive.

For n ≥ 1, this fails exactly when there is a 4-cycle-free graph on N vertices in which every degree d satisfies d + n ≥ N.

- **N = 0:** false for every n, because the unique graph on no vertices has neither structure.
- **n = 0:** true exactly when N ≥ 1.
- **1 ≤ N ≤ n:** false, as the edgeless graph shows.
- **Monotone in N:** if it holds for N, it holds for every larger N, by restricting to N of the vertices.

## `ramseyC4Star n`

The least N such that `Arrows N n` holds. If there were no such N, `sInf ∅` would give 0.

- That junk case never occurs, because such an N exists for every n. The value is also never 0, because `Arrows 0 n` is false.
- By monotonicity, the least N is a true threshold, so this is the usual Ramsey number.
- **Small values:** it is 1 at n = 0 and 4 at n = 1.

## `Result`

The conjunction of two claims:

1. **The Ramsey number at n = 3193 is exactly 3251.** That is, `Arrows 3251 3193` holds and `Arrows N 3193` fails for every N ≤ 3250. The failure at 3250 says there is a 4-cycle-free graph on 3250 vertices with every degree at least 57.

2. **For every natural n with 3136 ≤ n ≤ 3192 (both ends included, 57 values), the number is n + 57 or n + 58.** The choice may vary with n, and the statement does not say which holds. The two alternatives are mutually exclusive.

There is no subtraction or division anywhere, and all the claimed values are positive, so junk values cannot make `Result` true.

## What `Result` really contains

**The upper bounds are unconditionally true.** In a 4-cycle-free graph on N vertices with minimum degree δ, counting 2-step paths from a vertex gives δ(δ−1) ≤ N−1.

- **3137 ≤ n ≤ 3193:** a counterexample on n + 58 vertices would need δ ≥ 58, but 58·57 = 3306 > n + 57. So the number is at most n + 58.
- **n = 3136:** a counterexample on 3193 vertices would need δ ≥ 57, and 57·56 = 3192 gives equality. Every two vertices would then have exactly one common neighbour, which the friendship theorem rules out at this minimum degree. So the number is at most n + 57, and **the `n + 58` option is impossible at n = 3136**. The statement is slack there, though not wrong.

So `Result` is equivalent to these existence claims:

- There is a 4-cycle-free graph on 3250 vertices with minimum degree at least 57.
- For each m from 3192 to 3248, there is a 4-cycle-free graph on m vertices with minimum degree at least 56.

**`Hypothesis` implies `Result`, although the code does not say so.** The Moore graph itself gives the first claim. Deleting a vertex v and k of its neighbours, for 1 ≤ k ≤ 57, gives the second, since each remaining vertex loses at most one neighbour.

**The converse is not evident.** The first claim does not require regularity, and it allows triangles, so `Result` should not be read as a restatement of the Moore graph's existence.

## Docstrings

They match the code, with two things left implicit: "has a star with n leaves" means degree at least n, and "the Ramsey number" relies on the set being nonempty, which is true but not proved here.

Referee:
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND
NOTES:

**Match**
- The English makes the same two claims as `Result`: the value is 3251 at n = 3193, and n+57 or n+58 for 3136 ≤ n ≤ 3192.
- `Arrows` encodes "red C4 or blue star" correctly. `sInf` is a true threshold because `Arrows` is monotone in N, and no junk value helps.

**From the wild part**
- *What is unconditional:* only the upper bounds. They are essentially Parsons's bound R(C4,K_{1,n}) ≤ n+⌈√n⌉+1.
- *What needs the hypothesis:* the lower bounds. They need a C4-free graph on 3250 vertices with minimum degree ≥ 57, and C4-free graphs on each of 3192–3248 vertices with minimum degree ≥ 56.
- *Known constructions I checked do not supply these:*
  - The polarity graph of order 53 has maximum degree 54, which is too small.
  - For order 59 (3541 vertices), a rough eigenvalue estimate caps the average degree of a 3248-vertex induced subgraph at about 55.7, below 56. Order 61 does worse.
  - Orders 56, 57 and 58 are not prime powers, and I know of no planes of those orders. Bruck–Ryser excludes 57.
  - This is a check of the standard constructions, not a proof that no other construction works.
- *Not a restatement:* triangles and irregular degrees are allowed, and I see no evident converse. Part 1's lower bound is an immediate reading of the Moore graph. Part 2 needs a real, though short, deletion argument using girth 5.

**Weaknesses (these do not change the verdict)**
- *Part 2 is not sharp.* The n+58 option can be ruled out for 29 of the 57 values, so under the hypothesis the number is exactly n+57 there:
  - n = 3136 and n = 3137, by Parsons's bounds: f(n) ≤ n+⌈√n⌉+1, and f(m²+1) ≤ m²+m+2 with m = 56.
  - Every even n from 3138 to 3190, by parity. On n+57 vertices (an odd number) with all degrees ≥ 57, some degree is ≥ 58. That needs 58·56 = 3248 ≤ n+56, so n ≥ 3192. This is Boza's Theorem 5.
- *Suggested stronger statement:* exactly n+57 for n = 3137 and all even n from 3136 to 3190. The two-value ambiguity then remains only for odd n from 3139 to 3191 and for n = 3192, which is 28 values.
- *Depth is modest.* A specialist would find the proof short. The same argument with the Hoffman–Singleton graph gives R(C4,K_{1,43}) = 51, so this is the natural degree-57 analogue.

**Searches**
- I searched for C4-versus-star Ramsey numbers combined with: Moore graph, degree 57, 3250, 3193/3251, Hoffman–Singleton, K_{1,43}, Parsons, polarity graphs, and C4-free graphs of given minimum degree. No source stated this result or linked the degree-57 Moore graph to these numbers.
- Boza, Exact Values and Bounds for C4 versus a star: https://arxiv.org/html/2409.12770v1. It has the upper bounds above. I found no mention of Moore graphs in the parts read; the last stretch, after a run of adjacency matrices, was not read.
- Projective planes and set multipartite Ramsey numbers for C4 versus star: https://ar5iv.labs.arxiv.org/html/1710.06383. It lists the known exact families, all tied to prime powers q, with no mention of Moore graphs.
- Moore graph status, still open: https://arxiv.org/abs/2210.09577. It disputes the claimed nonexistence proof at https://arxiv.org/abs/2010.13443. If nonexistence were ever proved, the implication would be vacuous.

**Novelty caveat**
- I could not read these, so a remark there is possible:
  - Parsons 1975 (returned 403): https://www.ams.org/journals/tran/1975-209-00/S0002-9947-1975-0396317-X/S0002-9947-1975-0396317-X.pdf
  - "Polarity graphs and Ramsey numbers for C4 versus stars" (returned 403): https://sciencedirect.com/science/article/abs/pii/S0012365X1630406X
  - A Radziszowski-hosted PDF (text not extractable): https://www.cs.rit.edu/~spr/PUBL/wsr13.pdf
- Parsons is the likeliest place for a prior remark and should be checked by hand before claiming novelty.
