# In Pessiland coNP is hard on average, yet every superlogarithmically stretching generator is broken infinitely often by a one-sided seed-finding test with fixed coins

- Hypothesis: #92 We live in Pessiland ([file](../../hypotheses/092-we-live-in-pessiland.md), [Lean](../../formal/H092.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [092-in-pessiland-conp-is-hard-on-average-yet-every-superlogarith-try1.lean](092-in-pessiland-conp-is-hard-on-average-yet-every-superlogarith-try1.lean)

## Result
Both of the following hold.

1. **coNP is hard on average.** Some language whose complement is in NP, paired with a polynomial-time samplable distribution, has no randomized errorless heuristic scheme.
2. **No pseudorandom generators.** Let G be polynomial-time computable and injective on lengths, sending length n to length len(n). Suppose that for every c, n^c · 2^n ≤ 2^len(n) for all large n. Then there are a polynomial-time A, a polynomial q and an exponent c such that, for infinitely many n, a single coin string r of length q(n) has these properties:
   - The test "compute x' = A(1^n, y, r) and accept y when G(x') = y" accepts outputs of G on uniform n-bit seeds with probability at least 1/n^c more than it accepts uniform strings of length len(n).
   - Every accepted string of length len(n) comes with a genuine seed of length exactly n. The test therefore never accepts a string outside the image of G on n-bit seeds.

The test is two-stage: run A, then recompute G. The coins r are advice that depends only on n.

## How it follows from the hypothesis
1. (`flipPoly`) Relabelling the output alphabet of a Turing machine shows that flipping all output bits preserves polynomial time.
2. (`avgFlip`) Flipping the answer bit turns an errorless scheme for the complement of L into one for L, and "don't know" is unchanged. Average hardness of an NP language therefore passes to its complement, which gives part 1.
3. Since G is not one-way, some A, q and c invert G with probability at least 1/n^c over seed and coins, for infinitely many n.
4. (`fixCoins`) Seed-coin pairs are counted by coins. If every coin string gave success below 1/n^c, the total would be below 1/n^c, so one fixed r keeps the full success probability.
5. (`rareAccept`) An accepted y of length len(n) equals G(x'). Since len is injective, x' has length n. Mapping y to x' is injective, so at most 2^n strings are accepted, a fraction of at most 2^n / 2^len(n).
6. The stretch condition makes this fraction at most 1/n^(c+1). For n ≥ 2 we have 1/n^c ≥ 2/n^(c+1), so the advantage is at least 1/n^(c+1).

## Why the hypothesis is needed
Part 1 uses average hardness of NP: if every NP problem with a samplable distribution had an errorless scheme, the bit flip would give one for each coNP problem too, and part 1 would fail. Part 2 uses the absence of one-way functions: it asserts that every such generator is broken, and a generator secure against these fixed-coin two-stage tests would refute it. Neither half is known unconditionally.

```lean
/-- `G` is a polynomial-time generator with output length `len`, injective in the seed
length, whose stretch beats every multiple of the logarithm. -/
def IsGenerator (G : List Bool → List Bool) (len : ℕ → ℕ) : Prop :=
  (∃ F : List (List Bool) → List Bool, PolyTime F ∧ ∀ x, F [x] = G x) ∧
  Function.Injective len ∧
  (∀ x, (G x).length = len x.length) ∧
  ∀ c : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ^ c * 2 ^ n ≤ 2 ^ (len n)

/-- The seed-finding test: run `A` on `1^n`, `y` and the fixed coins `r`, and accept
when the string found is mapped by `G` to `y`. -/
def Accepts (G : List Bool → List Bool) (A : List (List Bool) → List Bool)
    (n : ℕ) (r y : List Bool) : Prop :=
  G (A [unary n, y, r]) = y

def Result : Prop :=
  (∃ (L : Set (List Bool)) (S : List (List Bool) → List Bool) (m : Polynomial ℕ),
    InNP Lᶜ ∧ PolyTime S ∧ ¬ InAvgBPP L S m) ∧
  ∀ (G : List Bool → List Bool) (len : ℕ → ℕ), IsGenerator G len →
    ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ) (c : ℕ), PolyTime A ∧
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ r : List Bool, r.length = q.eval n ∧
        1 / (n : ℝ) ^ c ≤
          prob n (fun x => Accepts G A n r (G x)) -
            prob (len n) (fun y => Accepts G A n r y) ∧
        ∀ y : List Bool, y.length = len n → Accepts G A n r y →
          (A [unary n, y, r]).length = n
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN

NOTES:

**MATCH.** The two numbered parts say what Result says.
- Part 1 is the `InNP Lᶜ` statement.
- Part 2's growth condition is n^c·2^n ≤ 2^len(n) for every c, eventually. This is superlogarithmic stretch.
- The quantifiers match: A, q and c are fixed first, then infinitely many n, then one r per n. Both the advantage and the seed-length clause are as stated.
- Two wording caveats, neither decisive:
  - The heading "No pseudorandom generators" is looser than Lean. Lean covers only length-injective, superlogarithmic-stretch generators, and the break is infinitely often with per-n advice r.
  - "The coins depend only on n" means for fixed G and A.

**FROM_WILD.** The conclusion is not known unconditionally, and I found no modelling bug that makes it free. It still fails the test, for these reasons:
- **Part 1 restates the first conjunct.** The errorless class is symmetric under complement, so replacing L by Lᶜ and flipping the answer bit turns "NP hard on average" into "coNP hard on average". This is the same hypothesis relabelled.
- **Part 2 is the second conjunct instantiated at f = G.** It is the contrapositive of the textbook easy direction, PRG ⇒ OWF. G is not one-way, so it has an inverter; run it, recompute G, and bound false accepts by 2^n/2^len(n).
- **The extras add no content.** Fixing the coins is averaging. One-sidedness and the seed length n follow from recomputing G and from `len` being injective.
- **The two conjuncts never interact.** Part 1 does not use the absence of one-way functions, and part 2 does not use average-case hardness. The result is "H1 ∧ H2 implies H1′ ∧ H2′", where H1′ is H1 renamed and H2′ is a standard special-case consequence of H2. Nothing specific to Pessiland is derived, so the combination that makes the hypothesis wild does no work.

**NOVELTY.** I ran three searches and judged mainly by the ingredients. I found no source with the exact packaged conjunction. The judgement that the proofs are textbook rests partly on background knowledge: the search results confirmed that the PRG/OWF equivalence is standard, but did not show the image-counting proof or a complement-closure statement for AvgBPP.
- Search 1 was on PRG ⇒ OWF, image counting and no PRGs. The equivalence is standard, with PRG ⇒ OWF treated as the easy direction: [Pseudorandom generator theorem](https://en.wikipedia.org/wiki/Pseudorandom_generator_theorem), [Håstad–Impagliazzo–Levin–Luby](https://www.csc.kth.se/%7Ejohanh/prgfromowf.pdf).
- Search 2 was on AvgBPP, errorless heuristics and complement. It gave the standard background: [Bogdanov–Trevisan, Average-Case Complexity](https://arxiv.org/abs/cs/0606037), [Trevisan lecture notes](https://theory.stanford.edu/~trevisan/cs278-08/lecture23.pdf). Closure under complement is immediate from the definition.
- Search 3 was on Pessiland, seed recovery and fixed-coin advice. It gave the definition and related literature: [Wee, pessiland, TCC 2006](https://www.di.ens.fr/~wee/pubs/pessiland-tcc06.pdf), [ITCS 2022 (PH Pessiland)](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITCS.2022.85). I saw no stronger result of this form.

Verdict: not worth keeping.
