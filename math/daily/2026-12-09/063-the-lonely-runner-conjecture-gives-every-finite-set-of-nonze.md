# The lonely runner conjecture gives every finite set of nonzero distances on the real line a measurable (n+1)-coloring

- Hypothesis: #63 Lonely runner conjecture ([file](../../hypotheses/063-lonely-runner-conjecture.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-09
- Status: PROVED IN LEAN from the hypothesis (no extra axioms); proof attempts without the hypothesis failed (evidence, not proof); not reviewed by a human; Lean rebuild passed at 9pm but the referee DISPUTES its meaning, origin or novelty
- Lean: [063-the-lonely-runner-conjecture-gives-every-finite-set-of-nonze.lean](063-the-lonely-runner-conjecture-gives-every-finite-set-of-nonze.lean)

## Result
Take any n nonzero real numbers d_1, ..., d_n. Assuming the hypothesis, there is a Borel measurable coloring c : ℝ → {0, ..., n} with n+1 colors such that x and x + d_i always get different colors, for every real x and every i. Put another way, the distance graph on ℝ with distance set {d_1, ..., d_n} has Borel measurable chromatic number at most n+1. The d_i can repeat and need not be commensurable.

## How it follows from the hypothesis
1. **Anti-approximation (lemma `anti`).** Let S be the set of values of d. No d_i is 0, so 0 is not in S, and |S| = m ≤ n. Make m+1 runners: one with speed 0 and one for each element of S. Their speeds are pairwise distinct, so the hypothesis applies to the speed-0 runner. It gives a time t at which every runner with speed s in S is at arc distance at least 1/(m+1) ≥ 1/(n+1) from the origin.
2. On the unit circle, the arc distance from 0 to the point t·s equals |ts − round(ts)|. So ‖t·d_i‖ ≥ 1/(n+1) for every i.
3. **The coloring.** Define c(x) = ⌊(n+1)·frac(t x)⌋, which takes values in {0, ..., n}. It is Borel measurable because it is a composition of x ↦ t x, `Int.fract`, scaling, `Nat.floor` and a map out of ℕ, and each of these is measurable.
4. **Properness.** Suppose c(x + d_i) = c(x). Then (n+1)·frac(t(x+d_i)) and (n+1)·frac(tx) have the same floor, so they differ by less than 1. So frac(t(x+d_i)) − frac(tx) has absolute value less than 1/(n+1). This difference equals t d_i − z, where z = ⌊t(x+d_i)⌋ − ⌊tx⌋ is an integer. Since |t d_i − round(t d_i)| ≤ |t d_i − z|, this gives ‖t d_i‖ < 1/(n+1), which contradicts step 2.

## Why the hypothesis is needed
Each vertex of this graph has degree up to 2n. The general Borel coloring bounds for bounded-degree graphs (greedy or Brooks-type) give about 2n colors. When the d_i are not commensurable, the components are dense orbits of a finitely generated subgroup of ℝ, so ordering a component like the integers and coloring greedily does not work. A measurable coloring with only n+1 colors needs one dilation t that keeps every t·d_i at least 1/(n+1) from the integers, and that is what the lonely runner hypothesis supplies. With the best unconditional gap of about 1/(2n), the same construction gives only about 2n colors.

```lean
/-- Every finite family of `n` nonzero distances on the real line admits a Borel measurable
proper coloring with `n + 1` colors: points at any of the given distances get distinct colors. -/
def Result : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ), (∀ i, d i ≠ 0) →
    ∃ c : ℝ → Fin (n + 1), Measurable c ∧ ∀ (x : ℝ) (i : Fin n), c (x + d i) ≠ c x
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: NOT FOUND

NOTES:

**1. MATCH.** The English claim says the same thing as the Lean `Result`: for n nonzero reals d_i (repeats allowed, not necessarily commensurable), there is a Borel measurable map c : ℝ → Fin (n+1) with c(x+d_i) ≠ c(x) for every x and i. The extra sentence about "Borel measurable chromatic number ≤ n+1" is an equivalent restatement, not a stronger claim. I don't see any hidden weakening, such as a trivial instance or an extra modelling assumption.

**2. FROM_WILD.** I could not find an unconditional proof of this result. These are the obvious routes and why each falls short:
- **Without measurability it's easy.** Order each component by the real order. Each vertex then has exactly n neighbours to its left, so every finite subgraph is n-degenerate and (n+1)-colourable, and de Bruijn–Erdős gives an (n+1)-colouring of the whole graph. That colouring is not measurable, though, so all the difficulty is in the Borel requirement.
- **Commensurable distances are easy too.** If all d_i are rational multiples of one g, take a periodic optimal colouring f of the integer distance graph G(ℤ, D) and set c(x) = f(⌊x/g⌋). That needs no hypothesis.
- **The general case needs more than known tools.** The components are dense orbits of a free ℤ^r action. The known Borel bounds give too many colours: Borel Brooks for graphs of finite Borel asymptotic dimension gives about 2n, and the 2χ−1 bound gives 2n+1. The unconditional lonely-runner gap of about 1/(2n) also gives only about 2n colours.

So for general n, the n+1 bound does seem to need the hypothesis, and it uses it non-trivially: one speed-0 runner plus runners at speeds d_i give a single dilation t with ‖t·d_i‖ ≥ 1/(n+1). Two caveats:
- **Small n is already known.** The lonely runner conjecture is proved for small numbers of runners (k ≤ 7 classically, with recent arXiv claims for 8 and 9, which I did not open). So the result is unconditional for small n, and only the general-n statement depends on the open part.
- **It's the standard corollary.** This is the textbook "LRC ⇒ dilation colouring" argument (Zhu; Liu's survey; Barajas–Serra for circulants), moved from ℤ to ℝ with "Borel" added. It is a valid consequence, not a restatement of the hypothesis, but it is close to folklore. I'm moderately confident there's no unconditional descriptive-set-theory proof, but I couldn't rule one out, for example a tiling or "twelve tiles"-style argument for ℤ^r actions.

**3. NOVELTY.** I didn't find the Borel/measurable real-line version stated anywhere. The integer version, and colouring distance graphs via LRC dilations, is well known, and Eggleton–Erdős–Skilton's "Colouring the real line" is the classical related work. I could not see that paper's content.

**Verdict:** It's legitimate, but it's a cosmetic variant of a known corollary. Keep it only as a minor, low-value entry.

Searches run:
- "Borel chromatic number distance graph real line finite distance set lonely runner measurable coloring" (extended)
- "measurable/Borel chromatic number" "distance graph" "lonely runner" (extended)

Sources:
- [Barajas & Serra, The lonely runner with seven runners (EJC)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v15i1r48/pdf)
- [arXiv 0710.4495](https://arxiv.org/pdf/0710.4495)
- [Circular chromatic number of distance graphs with distance sets of cardinality 3](https://www.researchgate.net/publication/229774426_Circular_chromatic_number_of_distance_graphs_with_distance_sets_of_cardinality_3)
- [On the chromatic number of circulant graphs](https://www.researchgate.net/publication/223848715_On_the_chromatic_number_of_circulant_graphs)
- [Riesz products and the LRC: a wider gap of loneliness](https://arxiv.org/pdf/2511.16636)
- [Barely lonely runners](https://arxiv.org/pdf/2610.40694)
- [Sequences of Integers with Three Missing Separations](https://arxiv.org/pdf/1611.03940)
- [Distance graphs with maximum chromatic number](https://www.researchgate.net/publication/354084711_Distance_graphs_with_maximum_chromatic_number)

## 9pm verification (clean Lean rebuild + separate agent)
Clean rebuild, axiom gate and kernel replay passed.

Blind reading:
Both are `def … : Prop`. Neither is a theorem or an axiom, so this code proves nothing and assumes nothing. It only names two propositions. Nothing links `Result` to `Hypothesis`.

## `runnerPos`

`runnerPos s t` is the real number `t * s` mapped into `UnitAddCircle`, which is `AddCircle (1 : ℝ)`, i.e. ℝ/ℤ. Note the argument order: speed first, then time. Speed and time can be any reals, including negative values and zero.

The metric on `AddCircle` comes from its norm: `dist x y = ‖x − y‖`, and `‖(r : ℝ/ℤ)‖ = |r − round r|`, the distance from `r` to the nearest integer. That value always lies in `[0, 1/2]`. So

  dist (runnerPos a t) (runnerPos b t) = distance from `t·(a − b)` to the nearest integer.

## `Hypothesis`

For every natural number `k`, every function `v : Fin k → ℝ` that is injective, and every index `i < k`, there is a real `t ≥ 0` such that for every index `j < k` with `j ≠ i`, the distance from `t·(v i − v j)` to the nearest integer is at least `1/k`. Here `1/k` means `1 / (k : ℝ)`.

Details:
- **Speeds:** any distinct reals. Zero and negative speeds are allowed. Only injectivity is required.
- **k = 0:** `Fin 0` is empty, so "∀ i" holds vacuously. The junk value `1/(0:ℝ) = 0` never comes into play.
- **k = 1:** there is no `j ≠ i`, so `t = 0` works. The bound `1/1 = 1` (larger than any circle distance can be) never gets tested.
- **k = 2:** you need distance ≥ 1/2, which forces distance exactly 1/2. Because `v 0 ≠ v 1`, `t = 1/(2|v 0 − v 1|)` achieves it, so this case is true.
- **t = 0:** every distance is 0 at time 0. So for k ≥ 2 the witness must satisfy `t > 0`.
- **`0 ≤ t` costs nothing:** `‖−r‖ = ‖r‖`, so allowing negative times would give the same statement.
- **What it really says:** for each `i`, take the k−1 relative speeds `w_j = v j − v i`. These are distinct and nonzero, but two of them may be negatives of each other. Some `t ≥ 0` puts every `t·w_j` at distance at least `1/k` from ℤ.
- **One statement:** the quantifier covers all `k` at once, so this is a single proposition.

This is the standard lonely runner conjecture: k runners, bound 1/k, real speeds. The real-speed version is known to be equivalent to the integer-speed version. The docstring describes it correctly. In general it is **open**. It is classically proved for k ≤ 7, and I believe recent preprints claim a few more values of k. If you plan to rely on that, check it.

## `Result`

For every natural number `n` and every `d : Fin n → ℝ` with every `d i ≠ 0`, there is a function `c : ℝ → Fin (n+1)` such that:
1. `c` is measurable from Borel ℝ to `Fin (n+1)`. `Fin (n+1)` carries the discrete σ-algebra (⊤), so this means the preimage of every color is a Borel set.
2. For every real `x` and every `i`, `c (x + d i) ≠ c x`.

Details:
- **Duplicates are allowed:** `d` need not be injective, and you get `n + 1` colors where `n` counts the distances *with multiplicity*. If there are only m < n distinct distances, the statement is weaker than "m + 1 colors".
- **Signs don't matter:** applying the condition at `x − d i` gives `c (x − d i) ≠ c x`. So `d i` and `−d i` impose the same constraint, and this is a proper coloring of the graph where x ~ x ± d i.
- **n = 0:** the hypothesis on `d` is vacuous and any constant map into `Fin 1` works. Trivially true.
- **n = 1:** `c x = ⌊x / d₀⌋ mod 2` works. True.
- **Only nonzero distances:** `d i = 0` is excluded, which is necessary, since `c x ≠ c x` is impossible.
- **Measurability is the real content:** without it, the graph is n-degenerate (order the vertices by real value). Then de Bruijn–Erdős (which uses choice) gives an (n+1)-coloring with no conditions at all.
- **The docstring is accurate,** except that it calls them "n nonzero distances", which hides that repeats are allowed.

## How they relate (my observation; not in the code)

`Hypothesis` implies `Result`:
1. Let D be the set of distinct values `|d i|`, with m = |D| ≤ n.
2. Apply `Hypothesis` with k = m + 1, speeds {0} ∪ D, and i = the runner with speed 0. This gives a `t` with every `‖t·δ‖ ≥ 1/(m+1)`.
3. Set `c x = ⌊(m+1)·fract(t·x)⌋`. This is Borel.
4. If `x` and `x + δ` got the same color, their fractional parts would lie in the same half-open interval of length `1/(m+1)`. Then `‖t·δ‖ < 1/(m+1)`, a contradiction.

I can't confirm whether `Result` has been proved independently of the conjecture, so don't treat it as an established theorem. The code itself doesn't state the implication or prove either proposition.

Referee:
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The English matches `Result`. It allows any n nonzero reals, repeats included, and asks for a Borel measurable map into n+1 colors with c(x + dᵢ) ≠ c(x). The title says "finite set", but the body says repeats are allowed, and repeats only weaken the claim. The "Why the hypothesis is needed" section, however, overstates the case (see below).

**FROM_WILD.** I'm answering NO on the rule "if unsure, NO", for four reasons:

1. **This is the classical consequence of the conjecture, moved to ℝ.** The coloring c(x) = ⌊(n+1)·frac(tx)⌋ is the "regular coloring" from the integer distance-graph literature. Barajas and Serra restate the lonely runner conjecture exactly as "regular chromatic number ≤ |D|+1". So the proof uses the standard argument, with two changes: ℝ instead of ℤ, and the remark that these colorings are Borel. The hypothesis does real work in the proof. But the result adds nothing beyond the known reformulation, and Borel measurability of a floor/fract formula is routine.
2. **The motivating claim is false for incommensurable distances.** If the dᵢ are rationally independent, the graph is the Schreier graph of a free Borel ℤⁿ action with standard generators. Gao, Jackson, Krohne and Seward prove that every such graph has Borel chromatic number 3, which is at most n+1 for n ≥ 2. So the "dense orbits, greedy fails, need ~2n colors" argument does not hold in that case.
3. **Commensurable distances are trivial.** The translation action is then smooth, with [0, a) as a Borel transversal. Greedy coloring of the integer distance graph then gives n+1 colors with no hypothesis.
4. **Small n is unconditional.** The conjecture is proved for small k (classically k ≤ 7, and recent preprints claim more), so the result holds outright for small n.

That leaves the mixed rank cases (rationally dependent but not all commensurable). For those I found no unconditional proof. In fairness, a related paper (arXiv 2510.27290) shows that general free ℤ-actions with generators {1,…,n} need n+2 Borel colors, so n+1 is not automatic in descriptive combinatorics. Still, this residual case is a thin slice, and the result there is just the known implication restated.

**NOVELTY.** The implication from the conjecture to coloring distance graphs with |D|+1 colors is classical (Wikipedia, Barajas–Serra, the view-obstruction/coloring literature). I found no paper stating the Borel-measurable real-line version explicitly, but it is an immediate transcription.

**Searches run:**
- "lonely runner conjecture measurable chromatic number distance graph real line Borel coloring"
- "Borel chromatic number free Z^n action any generating set 3 colors Gao Jackson Krohne Seward"
- A fetch of arXiv 2510.27290, which does not mention the conjecture.

**Verdict:** not worth keeping as evidence of a "wild" payoff.

Sources:
- [Lonely runner conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Lonely_runner_conjecture)
- [Barajas–Serra, The lonely runner with seven runners](https://arxiv.org/pdf/0710.4495)
- [Gao–Jackson–Krohne–Seward, Borel combinatorics of abelian group actions](https://arxiv.org/abs/2401.13866)
- [Borel combinatorics of Schreier graphs of ℤ-actions](https://arxiv.org/html/2510.27290v1)
- [A few more Lonely Runners](https://arxiv.org/pdf/2211.08749)
