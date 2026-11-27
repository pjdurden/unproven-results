# A concrete truth-table language that every NEXP language fails to match on three quarters of the inputs, at every large length

- Hypothesis: #84 NEXP is contained in TC0 ([file](../../hypotheses/084-nexp-is-contained-in-tc0.md), [Lean](../../formal/H084.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [084-a-concrete-truth-table-language-that-every-nexp-language-fai-try2.lean](084-a-concrete-truth-table-language-that-every-nexp-language-fai-try2.lean)

## Result

For each length n, call a truth table on n bits hard if every threshold circuit with at most 2^(n/4) gates, of any depth, agrees with it on fewer than 3/4 of the 2^n inputs. Truth tables are coded by natural numbers: the bit for the word x is the binary digit at position x. Let H be the single language whose length-n slice is the hard table with the least code.

Result: for every language A in NEXP there is n0 such that for all n ≥ n0, A and H agree on fewer than 3/4 of the words of length n.

In particular H is not in NEXP, and no NEXP language approximates H to accuracy 3/4 even at infinitely many lengths. H is a computable language: brute force over tables and circuits finds its slices using exponential space. That upper bound is an informal remark and is not part of the Lean statement. Given it, Result separates exponential space from NEXP, which is an open problem unconditionally. The argument is in the style of Kannan's circuit diagonalisation, strengthened to average-case hardness at all large lengths.

## How it follows from the hypothesis

1. Each gate's truth depends only on how many of its feeding wires are true. It is coded by a wire set and a set of permitted counts. So at most 2^(s(2n+2s+3)) functions are computed by circuits with at most s gates (`gcond_iff`, `toCode_holds`, `card_desc`).
2. For a fixed function g on N points, weight each f by 3 to the number of agreements. The total weight is 4^N, so the number of f agreeing with g on at least a points is at most 4^N / 3^a (`ball`).
3. With s = 2^(n/4), N = 2^n and a = 3N/4, a union bound gives fewer than 2^N bad tables when n ≥ 24. Hence a hard table exists (`numer`, `cnt`, `exists_fn`).
4. Every Boolean function on n bits has a code, so the least hard code is itself hard (`realize`, `exists_table`, `exists_hard`).
5. Let A be in NEXP. The hypothesis gives circuits for A of size n^c + c, which is eventually at most 2^(n/4) (`growth`).
6. These circuits fall under the hardness of the least hard table, so A agrees with H on fewer than 3/4 of the inputs (`main`).

## Why the hypothesis is needed

Steps 1 to 4 are unconditional. They say only that H is hard for circuits and nothing about nondeterministic machines. The hypothesis is the only link from exponential-time machines to small circuits. Without it, H could lie in NEXP as far as is known: if NEXP equalled EXPSPACE, H would be in NEXP and Result would fail. An outright proof of Result would therefore separate NEXP from EXPSPACE. Result is also not a restatement: it concerns one fixed language, gives no circuits for anything, and asserts a lower bound against NEXP.

```lean
/-- The number whose binary digits (least significant first) are the letters of the word. -/
def wordVal : List Bool → ℕ
  | [] => 0
  | b :: w => (if b = true then 1 else 0) + 2 * wordVal w

/-- The truth table coded by `T` is true at the word `w`: the binary digit of `T`
at position `wordVal w` is one. -/
def TableBit (T : ℕ) (w : List Bool) : Prop := T / 2 ^ wordVal w % 2 = 1

/-- Every threshold circuit with at most `2^(n/4)` gates agrees with the table on
fewer than three quarters of the inputs of length `n`. -/
def HardTable (n T : ℕ) : Prop :=
  ∀ C : ThrCircuit n, C.size ≤ 2 ^ (n / 4) →
    4 * Set.ncard {x : Fin n → Bool | TableBit T (List.ofFn x) ↔ C.Accepts x} < 3 * 2 ^ n

/-- The least code of a hard table. -/
def firstHard (n : ℕ) : ℕ := sInf {T : ℕ | HardTable n T}

/-- The language whose slice at length `n` is the first hard table. -/
def hardLang : Set (List Bool) := {w | TableBit (firstHard w.length) w}

/-- Every NEXP language agrees with `hardLang` on fewer than three quarters of the
words of length `n`, for all large `n`. -/
def Result : Prop :=
  ∀ A : Set (List Bool), InNEXP A → ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
    4 * Set.ncard {x : Fin n → Bool | List.ofFn x ∈ hardLang ↔ List.ofFn x ∈ A} < 3 * 2 ^ n
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The body text agrees with the Lean. The circuits are of any depth, with at most 2^(n/4) gates. The agreement is strictly below 3/4. H is one fixed language, defined as the least hard code, and the claim is for all n ≥ n0 with n0 depending on A. The stronger remarks (H not in NEXP, not 3/4-approximable even infinitely often) follow. The EXPSPACE upper bound is correctly marked as outside Lean.

Blemishes, none fatal:
- The heading "fails to match on three quarters of the inputs" can be misread as disagreement on 3/4 of the inputs. Lean gives only disagreement on more than 1/4.
- n/4 is floor division, and this is not stated.
- For small n no hard table need exist. Then sInf ∅ = 0 and the slice is empty. The English says "the hard table" without this caveat, but it does not affect the asymptotic claim.

**FROM_WILD.** Result is not known unconditionally. H is in ESPACE, so Result would separate EXPSPACE from NEXP. The modelling also looks honest: NEXP is not vacuous, and the circuits are polynomial-size, constant-depth threshold circuits. The answer is still NO (this is a judgment call, and the rule says NO when unsure), because the hypothesis is used only by instantiation:
- H is defined as the first function that small circuits cannot approximate. Its existence is an unconditional counting argument.
- The only conditional step is: A has circuits of size n^c + c ≤ 2^(n/4), so A cannot be close to H. That is H's definition applied to A. Result is the weakening "small-circuit languages are not close to a language chosen to be far from all small circuits". It is effectively the hypothesis tested against one hard function.
- The wild content is constant depth and threshold gates doing exponential search. This is never used. The depth bound d is discarded, since HardTable ranges over circuits of any depth. Polynomial size is also far more than is needed, as NEXP ⊆ SIZE(2^(n/4)) at almost all lengths suffices. Nothing specific to TC0 appears.
- Nothing about nondeterminism, time bounds or NEXP-completeness is used. The same proof works verbatim for any class in place of NEXP that has small circuits.

**NOVELTY.** I did not find this exact Lean-level statement (least hard code, 3/4, 2^(n/4)) verbatim. It is a routine combination of known facts:
- NEXP ⊆ P/poly together with Kannan-style diagonalisation (EXPSPACE ⊄ P/poly) gives NEXP ≠ EXPSPACE. This is folklore. From memory, Impagliazzo–Kabanets–Wigderson gives much more: NEXP ⊆ P/poly implies NEXP = MA.
- Lutz 1992 shows that almost every problem in exponential space has near-maximum circuit complexity almost everywhere.
- The average-case version is also in the literature. A search summary reports that the languages of hardness at least 2^(αn) almost everywhere have measure 1 in ESPACE for α < 1/3. If "hardness" there is the usual approximation sense, this covers the 2^(n/4), almost-everywhere regime and is stronger than 3/4 agreement. The summary did not say which listed paper states it, and I did not open the papers.

The three searches:
1. NEXP in P/poly, NEXP vs EXPSPACE, and Kannan's lexicographically first hard truth table. No direct statement was found, only neighbouring NEXP vs P/poly work.
2. Lutz, almost-everywhere nonuniform complexity and ESPACE average-case hardness. This returned the Lutz and ESPACE hardness results above.
3. Consequences of NEXP in TC0 for average-case approximation of EXPSPACE languages. No direct statement was found, only average-case lower bounds for NEXP/NQP against ACC0.

Sources:
- [Lutz, Almost everywhere high nonuniform complexity](https://scilit.com/publications/1f89fb3b2d1184ab201f73512fd4a796)
- [Lutz paper, cwcpsc](https://jacklutz.com/=PAPERS/cwcpsc.pdf)
- [Lutz paper, kcccdh](https://jacklutz.com/=PAPERS/kcccdh.pdf)
- [A note on dimensions of polynomial size circuits](https://arxiv.org/pdf/cs/0404044)
- [ECCC 2025/119](https://eccc.weizmann.ac.il/report/2025/119/download)
- [Williams, SAT implies lower bounds notes](https://people.csail.mit.edu/rrw/cs294-2018/sat-implies-lbs.txt)
- [On the consistency of stronger lower bounds for NEXP](https://arxiv.org/pdf/2504.03320)
- [Chen, NQP average-case hard for ACC](https://eccc.weizmann.ac.il/report/2019/031/download)
