# A local deterministic Bell test must shift the hidden-variable distribution by at least one sixth of its CHSH excess

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [002-a-local-deterministic-bell-test-must-shift-the-hidden-variab-try2.lean](002-a-local-deterministic-bell-test-must-shift-the-hidden-variab-try2.lean)

## Result

Take any world and any Bell test in it. Pick setting pairs `i, i'` for side A and `j, j'` for side B. Let S be the CHSH combination of the actual correlations:

E(i,j) + E(i,j') + E(i',j) − E(i',j')

Then there are a measurable set s of hidden-variable values and two setting pairs (k,l) and (k',l') such that

|S| − 2 ≤ 6 · | P(λ ∈ s | a=k, b=l) − P(λ ∈ s | a=k', b=l') |.

This bound turns "the settings are not independent of λ" into a size. Any CHSH excess must be paid for by an equally visible amount of measurement dependence. Every pair of settings has positive probability. So, for some event about the hidden variable, its conditional probability differs between two setting pairs by at least (|S| − 2)/6. In the frozen model world `mkWorld tag`, S = 2.8. So some hidden-variable event has conditional probabilities given two setting pairs that differ by at least 2/15.

## How it follows from the hypothesis

1. **Splitting and union bounds** (`realCongr`, `splitP`, `splitQ`, `union3`). These are basic facts about finite measures. Events that agree almost surely have equal probabilities. An event splits along a measurable event and its complement. An event contained in a union of three events has probability at most the sum of theirs.
2. **Correlations as agreement frequencies** (`sumLemma`, `corr_formula`). The hypothesis gives local determinism: A = F(a, λ) and B = G(b, λ) almost surely. Let `agr k l` = {r : F(k,r) = G(l,r)}. This set is measurable (`agr_meas`). The almost-sure equalities let us rewrite each observed frequency in terms of λ. Splitting on the two outcome values then gives
   E(k,l) = 2 · P(λ ∈ agr k l | k,l) − 1.
3. **Bell's inequality under one fixed conditioning** (`boolB`, `boolC`, `bell_cond`, `frac4`). Two Boolean facts hold pointwise:
   - if a' = b', then a = b, or a = b', or a' = b;
   - if a' ≠ b', then a ≠ b, or a ≠ b', or a' ≠ b.

   Combine them with the union bound and the complement splitting, all conditioned on one setting pair (k,l). The result is
   0 ≤ ν(agr i j) + ν(agr i j') + ν(agr i' j) − ν(agr i' j') ≤ 2, where ν = P(· | k,l).
4. **Comparison** (`bell_bound`). Apply step 3 with (k,l) = (i,j). Each of the other three CHSH terms in step 2 is conditioned on its own setting pair. Moving it to the (i,j) conditioning costs at most twice the difference of the two conditional probabilities of its agreement set. Hence |S| ≤ 2 + 2(d₂ + d₃ + d₄). If every di were below (|S| − 2)/6, the sum would contradict this bound.
5. **Main** (`main`). Every test in a world satisfying Hypothesis is local deterministic, so step 4 applies to every test.

## Why the hypothesis is needed

The world `mkWorld (fun _ => 0)` has the same settings, outcomes and quantum statistics as the frozen model, and CHSH = 2.8 (`chsh_gen`). There the hidden variable is the constant 0, so for every set s its conditional probability is the same under every setting pair (`cond0`). The right-hand side of the Result is then 0, while |S| − 2 = 0.8. So `Result` fails (`needs`).

That world is not local deterministic with independent settings: the outcomes are not functions of the local setting and λ. So Bell violation and quantum statistics alone do not give the Result. It is the superdeterministic picture that forces it: local deterministic outcomes together with a CHSH violation. The bound also says how large the conspiracy between settings and hidden variables has to be.

```lean
open MeasureTheory

section CondDefs
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Conditional probability that the hidden variable lies in `s`, given settings `(i, j)`. -/
def condLam (T : BellTest Ω μ) (s : Set ℝ) (i : Fin T.mA) (j : Fin T.mB) : ℝ :=
  μ.real {ω | T.lam ω ∈ s ∧ T.a ω = i ∧ T.b ω = j} / μ.real {ω | T.a ω = i ∧ T.b ω = j}

/-- The CHSH combination of the actual correlations. -/
def chsh (T : BellTest Ω μ) (i i' : Fin T.mA) (j j' : Fin T.mB) : ℝ :=
  corr T i j + corr T i j' + corr T i' j - corr T i' j'

end CondDefs

/-- In every Bell test, any excess of the CHSH value over 2 forces some hidden-variable event
whose conditional probability differs between two setting pairs by at least a sixth of it. -/
def Result (w : World) : Prop :=
  ∀ e : w.Exp, ∀ (i i' : Fin (w.test e).mA) (j j' : Fin (w.test e).mB),
    ∃ s : Set ℝ, MeasurableSet s ∧
      ∃ (k k' : Fin (w.test e).mA) (l l' : Fin (w.test e).mB),
        |chsh (w.test e) i i' j j'| - 2 ≤
          6 * |condLam (w.test e) s k l - condLam (w.test e) s k' l'|
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**On MATCH.** The English bound |S| − 2 ≤ 6·|P(λ∈s | k,l) − P(λ∈s | k',l')| is exactly what `Result` says, for every test and every choice of i, i', j, j'. The prose has three small problems, none of which changes the claim:
- The opening sentence says "Take any world." Without the hypothesis this is false, and the authors' own `needs` model shows it. The title and the proof sketch do say the bound needs local determinism, so the overreach is in wording only.
- The "Why the hypothesis is needed" section says the counter-world is "not local deterministic with independent settings." The world actually fails local determinism alone. Its settings are independent of λ.
- "An equally visible amount of measurement dependence" is rhetoric, not part of the result.

**On FROM_WILD.** The proof uses only `LocalDeterministic`, which is Bell's original 1964-style assumption that outcomes depend only on the local setting and λ. It does not use the parts that make the hypothesis superdeterministic:
- `FixedByInitialData` is unused.
- `QuantumStatistics` is unused.
- `¬SettingIndependent` is unused.
- `BellViolation` is unused. The bound holds trivially when |S| ≤ 2.

So the result is a standard theorem about local deterministic models with relaxed measurement independence. Superdeterminism adds nothing to it. Wrapping it in the superdeterminism `World` is decoration. The 2.8 figure for the model is just the CHSH value at the chosen angles, and the 2/15 follows from that.

**On NOVELTY.** This is Hall's relaxed CHSH inequality (Hall, PRL 105, 250404 (2010), arXiv:1007.5518; and PRA 84, 022102 (2011)): for deterministic local models, |S| ≤ 2 + 3M. Here M is the largest L1 distance between ρ(λ|x,y) and ρ(λ|x',y') over pairs of settings. That gives Hall's often-quoted figure of roughly 14% measurement dependence for the maximal violation 2√2.

The difference of the event probabilities over a single set s is at most M/2. So the Lean bound S ≤ 2 + 6·d is Hall's bound, or a slightly weaker form of it, measured with one event instead of the full distance. Friedman, Guth, Hall, Kaiser and Gallicchio (2019) generalize these bounds and show they are tight, and Kimura et al. (2022) also use them. The constant 6 is the textbook constant, not a new one.

The search for the exact "2 + 3M" formula did not turn up a page quoting it, so that formula is from memory. The search did confirm Hall's 2010/2011 papers and their relaxed CHSH inequality.

Verdict: not worth keeping. It is a known result and is not driven by the superdeterministic part of the hypothesis.

Sources:
- [Hall 2010, arXiv:1007.5518](https://arxiv.org/pdf/1007.5518)
- [Friedman et al., Relaxed Bell inequalities with arbitrary measurement dependence for each observer (arXiv:1809.01307)](https://arxiv.org/pdf/1809.01307)
- [MIT DSpace record](https://dspace.mit.edu/handle/1721.1/120708)
- [Kimura et al., arXiv:2206.06196](https://arxiv.org/pdf/2206.06196v2)
- [arXiv:2208.13634](https://www.arxiv.org/pdf/2208.13634)
