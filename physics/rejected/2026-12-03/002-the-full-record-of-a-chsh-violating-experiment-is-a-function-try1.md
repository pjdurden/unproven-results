# The full record of a CHSH-violating experiment is a function of the initial data

- Hypothesis: #2 Superdeterminism ([file](../../hypotheses/002-superdeterminism.md), [Lean](../../formal/H002.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [002-the-full-record-of-a-chsh-violating-experiment-is-a-function-try1.lean](002-the-full-record-of-a-chsh-violating-experiment-is-a-function-try1.lean)

## Result

There is a Bell test whose actual statistics violate the CHSH inequality, and whose complete record (Alice's setting, Bob's setting, Alice's outcome, Bob's outcome) is, for almost every history, one fixed measurable function Φ of the universe's initial data:

(a(ω), b(ω), A(ω), B(ω)) = Φ(init(ω)).

So a CHSH violation, which quantum theory treats as irreducibly random, is here fully written into the initial conditions. The settings are written in as well as the outcomes, so the experimenters' "choices" are part of the same record.

## How it follows from the hypothesis

1. The hypothesis gives a test `e` with a CHSH violation.
2. For that test, local determinism gives measurable `F`, `G` with `A = F(a, λ)` and `B = G(b, λ)` almost surely.
3. Fixation by initial data gives a measurable `s` with `(a, b) = s(init)` and a measurable `g` with `λ = g(init)` almost surely.
4. Define `Φ(r) = ((s r).1, (s r).2, F((s r).1, g r), G((s r).2, g r))`. It is measurable because it is built from measurable maps by pairing and composition.
5. Intersect the four almost-sure events. On that set, rewrite `A` and `B` using step 2, then `λ`, `a` and `b` using step 3. The record then equals `Φ(init)` exactly.

## Why the hypothesis is needed

Take the same Bell-violating test (same ensemble, the same quantum-reproducing statistics with CHSH value 2.4, the same local hidden variable), but in a world whose initial data carry no information (`init` is constant). Any function of the initial data is then almost surely constant. Each joint outcome pair (x, y), however, fails to occur on a set of positive probability (counted exactly in the finite model). So no Φ exists and the Result fails. What makes it true is the superdeterministic part of the hypothesis: the settings and hidden variables are fixed by the initial data, and the outcomes are local deterministic functions of them.

```lean
open MeasureTheory

/-- In some Bell test the actual statistics violate CHSH, and the whole record of the test
(both settings and both outcomes) is almost surely one measurable function of the initial
data of the universe. -/
def Result (w : World) : Prop :=
  ∃ e : w.Exp, BellViolation (w.test e) ∧
    ∃ Φ : ℝ → Fin (w.test e).mA × Fin (w.test e).mB × Bool × Bool, Measurable Φ ∧
      ∀ᵐ r ∂w.μ, ((w.test e).a r, (w.test e).b r, (w.test e).A r, (w.test e).B r) =
        Φ (w.init r)
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The "## Result" paragraph describes the Lean `Result` correctly. The rest of the English writeup contains things that are false or that Lean never shows:
- **Wrong CHSH value.** The text says "CHSH value 2.4". The model's statistics give E00 = E01 = 0.6, E10 = 0.8 and E11 = −0.8, so CHSH = 2.8. This matches the quantum value for Φ⁺ with A = Z, X and B = (3/5)Z ± (4/5)X. 2.4 is simply wrong.
- **The "why the hypothesis is needed" story doesn't match the Lean model.** The text describes a world with constant `init` and "the same local hidden variable". The Lean `notAlways` witness is `mkWorld (fun _ => 0)`. Its `init` is still the identity `fun r => r`, and the hidden variable `λ` is changed to 0. So the Lean code never builds a world where `Result` fails. In the `notAlways` world, `Result` actually holds: Φ = r ↦ ((decR r).1, (decR r).2.1, …) works. Lean only shows that `Hypothesis` can fail, not that `Result` needs it.
- **Overreach.** The line "which quantum theory treats as irreducibly random" adds a claim that `Result` doesn't make.

**FROM_WILD.** The proof just chains two definitions: local determinism (A = F(a, λ), B = G(b, λ)) and fixation by initial data ((a, b) = s(init), λ = h(init)). Put together they say the record is a function of `init`, which is what "deterministic given the initial data" means. It's a restatement, not a consequence.
- **The wild part is never used.** `¬SettingIndependent` and `QuantumStatistics` play no role. `BellViolation` is copied straight into the conclusion.
- **`Result` holds without superdeterminism.** As noted above, the setting-independent world `mkWorld (fun _ => 0)` violates `Hypothesis` but satisfies `Result`. More generally, any world where `init` is injective (e.g. the identity on a coded history) satisfies `Result` trivially, as long as some test violates CHSH. So `Result` measures how much information `init` carries, not superdeterminism. The dependence clause, which is the actual loophole in Bell's theorem, contributes nothing.

**NOVELTY.** Settings and outcomes being fixed by initial conditions is the textbook definition of a deterministic, and hence superdeterministic, account of Bell tests. Examples:
- Hossenfelder & Palmer, "Rethinking Superdeterminism" (the cited 1912.06462)
- [What does the world look like according to superdeterminism?](https://arxiv.org/pdf/2009.13908)
- [From statistical dependence to the space of possible superdeterministic theories](https://arxiv.org/pdf/2509.23047), whose taxonomy is "deterministic theories with fine-tuned initial conditions"
- [Palmer, Superdeterminism Without Conspiracy](https://arxiv.org/pdf/2308.11262v1)
- [Statistical independence and superdeterminism](https://philsci-archive.pitt.edu/26764/1/Statistical_independence_and_superdeterminism.pdf)

Search: "superdeterminism measurement settings and outcomes determined by initial conditions of the universe Bell violation".

**Verdict:** not worth keeping. It's a trivial unpacking of definitions, doesn't depend on the wild part, misstates the CHSH value, and justifies needing the hypothesis with an argument the Lean code doesn't support.
