# Under CPT mirroring the Bang has zero net baryon and lepton density and is the entropy minimum

- Hypothesis: #50 An anti-universe before the Big Bang ([file](../../hypotheses/050-an-anti-universe-before-the-big-bang.md), [Lean](../../formal/H050.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [050-under-cpt-mirroring-the-bang-has-zero-net-baryon-and-lepton-try1.lean](050-under-cpt-mirroring-the-bang-has-zero-net-baryon-and-lepton-try1.lean)

## Result
Let B(τ) = Σ_s B_s n_s(τ) be the net baryon number density and L(τ) = Σ_s L_s n_s(τ) the net lepton number density. Every world satisfying the hypothesis has these four properties:

- Before the Bang, B and L are exactly reversed: B(−τ) = −B(τ) and L(−τ) = −L(τ) for every τ.
- At the Bang, the net baryon density and the net lepton density are both exactly zero.
- Total entropy reaches its global minimum at the Bang.
- Before the Bang, entropy is non-increasing in τ. So on that side the arrow of time points away from the Bang, which means it runs backward.

The world's axioms say nothing about B or L, and nothing about entropy before the Bang. All four properties come from the mirror hypothesis.

## How it follows from the hypothesis
1. The map `conj` is an involution, so it permutes the species. Reindexing a sum over species by `conj` therefore leaves the sum unchanged (`sum_conj`).
2. Take any charge q that flips sign under `conj`. The density part of the hypothesis replaces n_s(−τ) with n_{conj s}(τ), so Q(−τ) = Σ_s q_s n_{conj s}(τ). Writing q_s as q_{conj(conj s)} turns this into a sum over `conj s`. By step 1 it equals Σ_t q_{conj t} n_t(τ). Because q_{conj t} = −q_t, this is −Q(τ) (`netDensity_odd`).
3. Applying step 2 to baryon number and to lepton number gives the first two conjuncts.
4. At τ = 0, step 2 gives Q(0) = −Q(0), so Q(0) = 0 (`netDensity_zero`).
5. Entropy minimum: for τ ≥ 0 this is the second law. For τ ≤ 0, the second law gives S(0) ≤ S(−τ), and the entropy part of the hypothesis gives S(−τ) = S(τ).
6. Reversed arrow: take x ≤ y ≤ 0. Then 0 ≤ −y ≤ −x, so the second law gives S(−y) ≤ S(−x). Mirror symmetry turns this into S(y) ≤ S(x).

## Why the hypothesis is needed
The world's axioms apply the second law only for τ ≥ 0 and say nothing about entropy for τ < 0. In the counterexample world the entropy is S(τ) = τ, which satisfies every axiom. There S(−1) = −1 < 0 = S(0), so the Bang is not the entropy minimum and the Result fails.

```lean
/-- net density of a species charge `q` (e.g. baryon or lepton number) at conformal time τ -/
def netDensity (w : World) (q : Fin w.n → ℚ) (τ : ℝ) : ℝ :=
  ∑ s, (q s : ℝ) * w.density s τ

def Result (w : World) : Prop :=
  (∀ τ : ℝ, netDensity w w.baryon (-τ) = - netDensity w w.baryon τ) ∧
  (∀ τ : ℝ, netDensity w w.lepton (-τ) = - netDensity w w.lepton τ) ∧
  netDensity w w.baryon 0 = 0 ∧
  netDensity w w.lepton 0 = 0 ∧
  (∀ τ : ℝ, w.entropy 0 ≤ w.entropy τ) ∧
  AntitoneOn w.entropy (Set.Iic 0)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English Result section lists the same four properties that `Result` states: B and L are odd under τ ↦ −τ, B(0) = L(0) = 0, entropy has a global minimum at τ = 0, and entropy is antitone on τ ≤ 0. "The arrow of time runs backward" is only a gloss on the antitone conjunct and adds no formal content. The title ("zero net baryon and lepton density, entropy minimum") is narrower than the Result but does not claim more. So it matches.
- **From the wild part: no. The Result is a restatement of the encoded symmetry.**
  - The hypothesis is turned directly into two facts: densities are mirrored under `conj`, and entropy is even in τ.
  - The Result then follows from basic facts about odd and even functions:
    - Summing a charge that flips sign under `conj` against `conj`-mirrored densities gives an odd function.
    - An odd function is zero at 0.
    - An even function that is monotone on [0, ∞) has its minimum at 0 and is antitone on (−∞, 0].
  - Each conjunct is one or two lines from a hypothesis conjunct. Zero net B and L at the Bang just restates density_s(0) = density_conj s(0), which is the hypothesis evaluated at τ = 0. The entropy minimum and the reversed arrow simply restate "entropy is even" combined with the second law, which is an assumed modelling fact.
  - None of the physics content of Boyle–Finn–Turok is used:
    - The analytic continuation and the CPT-invariant vacuum.
    - The fact that the CPT image picks out a unique state.
    - The radiation-dominated a(τ) ∝ τ.
    - The 4.8×10⁸ GeV right-handed neutrino as dark matter.
  - The odd scale-factor conjunct is never used. The "counterexample" in the write-up only shows the axioms leave entropy before the Bang free. It does not show the result depends on anything wild.
  - This is a symmetry put in by hand and read back out.
- **Novelty: known.** Boyle, Finn and Turok build exactly this picture in arXiv:1803.08928 (https://arxiv.org/abs/1803.08928) and the companion paper arXiv:1803.08930 (https://arxiv.org/abs/1803.08930):
  - The Bang is a CPT mirror.
  - The pre-Bang branch is the antiparticle universe.
  - The arrow of time points away from the Bang on both sides, with entropy increasing in both directions.

  Their follow-up "Two-sheeted universe, analyticity and the arrow of time" (arXiv:2109.06204, https://arxiv.org/abs/2109.06204) discusses the arrow of time explicitly. That net charges vanish at a CPT-symmetric point is textbook symmetry reasoning. I cited these from memory and did not run a web search for this verdict.
- **Verdict: not worth keeping.** It is a formally correct but empty consequence of the axiomatised symmetry, and the source paper already states its content.
