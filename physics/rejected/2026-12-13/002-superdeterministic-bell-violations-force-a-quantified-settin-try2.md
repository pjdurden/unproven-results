# Superdeterministic Bell violations force a quantified setting dependence of the hidden variable

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [002-superdeterministic-bell-violations-force-a-quantified-settin-try2.lean](002-superdeterministic-bell-violations-force-a-quantified-settin-try2.lean)

## Result

Take any Bell test in the world and any settings `i, i'` for Alice and `j, j'` for Bob. Let `S` be the CHSH combination of the actual correlations, `E(i,j) + E(i,j') + E(i',j) - E(i',j')`.

Then there is a measurable set `s` of hidden-variable values and a setting pair `(k, l)`, with `k ∈ {i, i'}` and `l ∈ {j, j'}`, such that

  `| P(λ ∈ s | k, l) - P(λ ∈ s | i, j) | ≥ (|S| - 2) / 6`.

A CHSH violation of size `|S| - 2` therefore cannot come from an arbitrarily weak correlation between the settings and the hidden variable. When the settings change, some single event about the hidden variable must change its probability by at least `(|S| - 2)/6`. That event can be named explicitly: "the predetermined answers of the two sides agree for the pair (k, l)". For example, a test that reaches `S = 2√2` needs a shift of at least `(√2 - 1)/3 ≈ 0.138`.

## How it follows from the hypothesis

1. **Response functions** (`main`). The hypothesis makes every test locally deterministic. So there are measurable `F` and `G` with `A = F(a, λ)` and `B = G(b, λ)` almost surely.
2. **Agreement sets** (`agree`, `mset_eq`, `mSec`). Define `agree(k,l) = {r | F(k,r) = G(l,r)}`. These sets are measurable.
3. **Correlation equals agreement probability** (`corr_agree`). For each setting pair, `E(k,l) = 2 P(λ ∈ agree(k,l) | k,l) - 1`.
   - The proof splits the setting event into the four outcome cells (`part4`, `eq2`).
   - On the event `a = k, b = l`, the almost-sure identities turn `A = B` into `λ ∈ agree(k,l)` (`aeEq`).
4. **Boolean CHSH inside one setting cell** (`chshSets`, `shiftBound`).
   - For every `r`: if `r` lies in `agree(i,j)`, `agree(i,j')` and `agree(i',j)`, then it lies in `agree(i',j')`.
   - Also `agree(i',j') ⊆ agree(i,j) ∪ agree(i,j') ∪ agree(i',j)`.
   - Measure these sets under the distribution conditioned on the single pair `(i,j)`, and write `c_x = P(λ ∈ agree(x) | i,j)`. Subadditivity and the split `μ(E ∩ X) + μ(E \ X) = μ(E)` then give `0 ≤ c_ij + c_ij' + c_i'j - c_i'j' ≤ 2`.
5. **Shifts.** For each of the three other pairs, let `d_x = P(λ ∈ agree(x) | x) - P(λ ∈ agree(x) | i,j)`. By steps 3 and 4, `S = 2(base + d_ij' + d_i'j - d_i'j') - 2` with `base ∈ [0, 2]`. Hence `|S| ≤ 2 + 2(|d_ij'| + |d_i'j| + |d_i'j'|)`.
6. **Pigeonhole.** One of the three `|d|` values is at least `(|S| - 2)/6`. Its agreement set is the event `s` in the Result.

## Why the hypothesis is needed

Take the world `mkWorld (fun _ => 0)`. It has the same quantum statistics, and at settings `(0,1,0,1)` its CHSH value is `0.6 + 0.6 + 0.8 + 0.8 = 2.8` (`corrZ`). But its hidden variable is the constant `0`.

- So every conditional probability `P(λ ∈ s | k, l)` equals `P(0 ∈ s)` (`condHV_const`), and every shift is `0`.
- The Result would need a shift of at least `0.8/6`, so it fails (`needs`).
- In this world the outcomes are not functions of the local setting and `λ`. Local determinism, which is the core of superdeterminism, does not hold here.

The bound comes from requiring local determinism together with a Bell violation. Quantum statistics alone do not give it.

```lean
open MeasureTheory

/-- Conditional probability that the hidden variable lies in `s`, given the settings `(i, j)`. -/
def condHV {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ) (s : Set ℝ)
    (i : Fin T.mA) (j : Fin T.mB) : ℝ :=
  μ.real {ω | T.lam ω ∈ s ∧ T.a ω = i ∧ T.b ω = j} / μ.real {ω | T.a ω = i ∧ T.b ω = j}

/-- The CHSH combination of the actual correlations. -/
def CHSH {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (i i' : Fin T.mA) (j j' : Fin T.mB) : ℝ :=
  corr T i j + corr T i j' + corr T i' j - corr T i' j'

/-- In every Bell test, a CHSH value `S` forces some event about the hidden variable to change
its conditional probability by at least `(|S| - 2)/6` between the setting pair `(i, j)` and one
of the other setting pairs built from `i, i', j, j'`. -/
def Result (w : World) : Prop :=
  ∀ (e : w.Exp) (i i' : Fin (w.test e).mA) (j j' : Fin (w.test e).mB),
    ∃ s : Set ℝ, MeasurableSet s ∧
      ∃ (k : Fin (w.test e).mA) (l : Fin (w.test e).mB), (k = i ∨ k = i') ∧ (l = j ∨ l = j') ∧
        (|CHSH (w.test e) i i' j j'| - 2) / 6 ≤
          |condHV (w.test e) s k l - condHV (w.test e) s i j|
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English statement says the same thing as `Result`. For every test and every choice of i, i', j, j', there is a measurable set s and a pair (k, l) with k ∈ {i, i'} and l ∈ {j, j'} such that |P(λ∈s | k,l) − P(λ∈s | i,j)| ≥ (|S|−2)/6. Two small points:
  - The line "that event can be named explicitly: the agreement set" comes from the proof. `Result` itself only says some s exists, so this is commentary, not part of the formal claim.
  - The bound holds trivially when |S| ≤ 2. That matches the English "take any Bell test".
- **Not from the wild part.** The proof uses only `LocalDeterministic`: outcomes are measurable functions of the local setting and λ. That is the ordinary Bell/CHSH assumption. The proof never uses the parts that make the hypothesis superdeterministic:
  - `FixedByInitialData` (settings fixed by initial data)
  - `¬SettingIndependent`
  - `QuantumStatistics`
  - the existence of a violation

  The setting dependence is a conclusion here, not an input. So the result is just the quantitative contrapositive of Bell's theorem: if local determinism holds and |S| > 2, then measurement independence must fail by some amount. That is standard mathematics, and it would hold in any locally deterministic model whether or not it is superdeterministic. The counter-model `mkWorld (fun _ => 0)` only shows that local determinism is needed. It does not show that the wild assumptions matter.
- **Known.** Relaxed CHSH bounds that tie |S| − 2 to how far the conditional distributions of λ move between setting pairs are an established line of work:
  - M. J. W. Hall, PRL 105, 250404 (2010) and PRA 84, 022102 (2011), "Relaxed Bell inequalities and Kochen–Specker theorems". This gives a deterministic-model bound in terms of a measurement-dependence measure M, the variational distance between p(λ|x,y) for different setting pairs.
  - J. Barrett and N. Gisin, PRL 106, 100406 (2011), "How much measurement independence is needed to demonstrate nonlocality?"
  - Friedman, Guth, Hall, Kaiser and Gallicchio, PRA 99, 012121 (2019). Their tight relaxed bounds include Hall's and Banik et al.'s as special cases.

  The submitted bound tests a single event rather than the full total-variation distance and has a loose 1/6 constant from the pigeonhole step. That makes it a weaker special case of the bounds above, not a new result. I recalled the Hall and Barrett–Gisin citations from memory; the searches only confirmed the Hall and Friedman et al. line of work, and I didn't open the full texts to compare constants.
- **Verdict:** not worth keeping. It is correct, but it is a known result with a weaker constant, and its hypothesis is used only through plain local determinism.

Sources:
- [Friedman et al. 2019, arXiv:1809.01307](https://arxiv.org/pdf/1809.01307)
- [Friedman et al., UCSD copy](https://asfriedman.physics.ucsd.edu/Papers/Friedman+2019a.pdf)
- [MIT DSpace record](https://dspace.mit.edu/handle/1721.1/120708)
- [arXiv:2206.06196](https://arxiv.org/pdf/2206.06196v2)
- [arXiv:2208.13634](https://www.arxiv.org/pdf/2208.13634)
- [arXiv:1304.7409](https://arxiv.org/pdf/1304.7409)
- [arXiv:2102.06920](https://arxiv.org/pdf/2102.06920v2.pdf)
