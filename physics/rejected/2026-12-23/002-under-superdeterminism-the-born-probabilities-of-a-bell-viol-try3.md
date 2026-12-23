# Under superdeterminism, the Born probabilities of a Bell-violating test are volumes of regions of initial data

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [002-under-superdeterminism-the-born-probabilities-of-a-bell-viol-try3.lean](002-under-superdeterminism-the-born-probabilities-of-a-bell-viol-try3.lean)

## Result
Take a world in which the hypothesis holds. Then some Bell test has a quantum CHSH value with |S_Q| > 2. For that test there is a family of measurable regions R(i,j,x,y) of initial-data space, one for each setting pair (i,j) and each outcome pair (x,y). The family has three properties:

1. The regions are pairwise disjoint. Every possible record of the experiment (the settings chosen and the outcomes obtained) has its own region.
2. In almost every history, the initial data lie in the region labelled by the settings and outcomes that actually occur in that history. So the initial data fix the whole record.
3. Every Born probability is a ratio of volumes:
   ⟨ψ,(P_i^x ⊗ Q_j^y)ψ⟩/⟨ψ,ψ⟩ = μ(init ∈ R(i,j,x,y)) / μ(setting pair (i,j)).

So the quantum probabilities of a Bell-violating experiment are measures of regions of the universe's initial data. These regions already sort the initial data by which measurement will be chosen and which result will appear.

## How it follows from the hypothesis
1. The hypothesis gives the following for every test:
   - local deterministic response functions F and G, with A = F(a, λ) and B = G(b, λ) almost surely;
   - measurable maps s and h, with (a, b) = s(init) and λ = h(init) almost surely;
   - quantum statistics.

   It also gives one test with a CHSH violation.
2. Define R(p,q,x,y) = {u : s(u) = (p,q), F(p, h(u)) = x, G(q, h(u)) = y}. Each region is measurable because it is an intersection of preimages of measurable maps (`regions_meas`).
3. Suppose two regions share a point u. Their settings both equal s(u), so the settings match. Their outcomes then both equal F(p, h(u)) and G(q, h(u)), so the outcomes match too. Hence regions with different labels are disjoint.
4. Combine the four almost-sure identities into one almost-sure event (`hgood`). On that event, the initial datum lies in R(p,q,x,y) exactly when the history has settings (p,q) and outcomes (x,y) (`key`). In particular, init lies in the region of the record that actually occurs.
5. So the preimage of each region under init equals the event {A=x, B=y, a=p, b=q} up to a null set. The two sets have the same measure, and quantum statistics turns the observed frequency into the Born probability.
6. Quantum statistics also turns each observed correlation into the Born correlation (`corr_born`). The observed CHSH violation therefore becomes 2 < |S_Q| (`chsh_eq`).

## Why the hypothesis is needed
The argument depends on the clause of the hypothesis that says the settings and the hidden variable are fixed by the initial data. Without that clause, init need carry no information about the experiment. In `needs`, the world runs the same quantum test, with the same Born statistics and the same CHSH violation, but its initial data are constant. The preimage of any region under a constant map is either everything or nothing. The ratio of volumes is then 0 or 1/(1/4) = 4, never the Born value 8/20. Local determinism and quantum statistics alone do not tie probabilities to initial data. The tie comes from the initial data deciding the settings.

```lean
open MeasureTheory

/-- Correlation `E(i, j)` predicted by the Born rule for the test's quantum description. -/
def bornCorr {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (i : Fin T.mA) (j : Fin T.mB) : ℝ :=
  ∑ x : Bool, ∑ y : Bool, sgn x * sgn y * born T.ψ (proj (T.OA i) x) (proj (T.OB j) y)

/-- CHSH combination predicted by quantum mechanics. -/
def bornCHSH {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (i i' : Fin T.mA) (j j' : Fin T.mB) : ℝ :=
  bornCorr T i j + bornCorr T i j' + bornCorr T i' j - bornCorr T i' j'

/-- Some test has quantum CHSH value beyond 2, and its Born probabilities are volumes of
pairwise disjoint measurable regions of initial data, one per possible record
(settings and outcomes), the initial data lying almost surely in the region of the
record that actually occurs. -/
def Result (w : World) : Prop :=
  ∃ e : w.Exp, ∃ (i i' : Fin (w.test e).mA) (j j' : Fin (w.test e).mB),
    2 < |bornCHSH (w.test e) i i' j j'| ∧
    ∃ R : Fin (w.test e).mA → Fin (w.test e).mB → Bool → Bool → Set ℝ,
      (∀ p q x y, MeasurableSet (R p q x y)) ∧
      (∀ p q x y p' q' x' y', (p, q, x, y) ≠ (p', q', x', y') →
          Disjoint (R p q x y) (R p' q' x' y')) ∧
      (∀ᵐ r ∂w.μ, w.init r ∈
          R ((w.test e).a r) ((w.test e).b r) ((w.test e).A r) ((w.test e).B r)) ∧
      ∀ p q x y,
        born (w.test e).ψ (proj ((w.test e).OA p) x) (proj ((w.test e).OB q) y) =
          w.μ.real (w.init ⁻¹' R p q x y) /
            w.μ.real {r | (w.test e).a r = p ∧ (w.test e).b r = q}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English matches `Result`: there is a test with |S_Q| > 2, and for it there are measurable, pairwise disjoint regions R(p,q,x,y). Almost surely, init lies in the region of the record that actually occurs, and each Born probability equals μ(init⁻¹R)/μ(a=p, b=q). The "Why the hypothesis is needed" paragraph about `needs` is commentary, not part of the claim. The headline "Under superdeterminism" is only slightly loaded.
- **Not from the wild part.** The proof never uses ¬SettingIndependent, which is the measurement-dependence clause and the only part that is actually superdeterministic. It also doesn't really need locality. Its real content is this: if init fixes (a, b, λ) and the outcomes are functions of (setting, λ), then the whole record is a measurable function of init. Its level sets are the regions R. Each frequency is then the pushforward measure of a level set. QuantumStatistics turns frequencies into Born values by assumption, and BellViolation becomes |S_Q| > 2 by the same rewrite. So the result restates "a deterministic function of initial data has its probabilities given by the pushforward measure". That holds for any deterministic theory of the record, whether local or not, setting-dependent or not. The paper's own `needs` example confirms this: the only clause it shows to be necessary is FixedByInitialData, which is a modelling assumption, not the wild claim. The Bell violation is simply carried through from hypothesis to result.
- **Physics value.** Almost none. Nobody disputes that probabilities in a deterministic theory are measures over initial conditions. The open problem for superdeterminism is why the measure on initial data gives Born weights without fine-tuning, and this result assumes that instead of explaining it.
- **Novelty.** This is standard background in the superdeterminism literature. Those papers take it as given that Born statistics must come from a measure or distribution over initial data, and argue about whether that measure is natural or fine-tuned. Searched: "superdeterminism probabilities as measure of initial conditions Born rule volume of initial data". Sources: [Hossenfelder & Palmer, Rethinking Superdeterminism](https://arxiv.org/pdf/1912.06462); [Bell's Theorem, Quantum Probabilities, and Superdeterminism](https://arxiv.org/pdf/2006.08609); [Superdeterministic hidden-variables models II: conspiracy](https://arxiv.org/pdf/2003.12195); [Quantum Measurement and Initial Conditions](https://arxiv.org/pdf/1212.2601); [Comment on causal accounts of Bell violations](https://arxiv.org/pdf/2206.10619); [everything-list discussion](https://www.mail-archive.com/everything-list@googlegroups.com/msg91358.html). Verdict: don't keep it.
