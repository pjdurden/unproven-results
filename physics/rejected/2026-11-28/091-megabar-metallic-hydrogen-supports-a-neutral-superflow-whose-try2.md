# Megabar metallic hydrogen supports a neutral superflow whose energy no magnetic vector potential can remove

- Hypothesis: #91 Metallic hydrogen is a superconducting superfluid ([file](../../hypotheses/091-metallic-hydrogen-is-a-superconducting-superfluid.md), [Lean](../../formal/H091.lean))
- Date: 2026-11-28
- Status: REJECTED
- Lean: [091-megabar-metallic-hydrogen-supports-a-neutral-superflow-whose-try2.lean](091-megabar-metallic-hydrogen-supports-a-neutral-superflow-whose-try2.lean)

## Result
At some pressure of at least 1 Mbar and some positive temperature, hydrogen is a metallic liquid with the following property. Take the state in which the electron condensate and the proton condensate both wind their phase with the same uniform gradient. Its kinetic energy has a positive lower bound c that holds for every uniform vector potential A.

The kinetic energy is written as a function of the stiffnesses a = ρe/me and b = ρp/mp, using units e = ħ = 1 and the common phase gradient set to 1:

E(A) = a(1 + A)² + b(1 − A)²

The densities ρe and ρp are the equilibrium densities that minimise the GL free energy. The proof gives the sharp bound c = 4ab/(a+b), which is attained at A = (b − a)/(a + b).

In an ordinary single-condensate superconductor, a vector potential can always cancel a uniform phase gradient. In that case E(A) = a(1 + A)² is zero at A = −1, and this is the Meissner screening. So the Result says that megabar hydrogen carries a mass superflow that the electromagnetic field cannot screen. This is genuine superfluid behaviour, in addition to superconductivity.

## How it follows from the hypothesis
1. **Condensation means α < 0** (`alpha_neg`). Suppose α ≥ 0 and β > 0. Then ασ + (β/2)σ² ≥ 0 = f(0) for every σ ≥ 0, so ρ = 0 is the minimiser and the species is not condensed. So each condensed species has α < 0.
2. **The equilibrium density is strictly positive** (`eqDensity_pos`). If α < 0 and β > 0, then −α/β > 0, so max(0, −α/β) > 0.
3. **Both stiffnesses are strictly positive.** a = ρe/me > 0 because me > 0. b = ρp/mp > 0 because mp > me > 0.
4. **The gauge field cannot screen the flow** (`wind_lower`). The algebraic identity is (a+b)E(A) − 4ab = (a(1+A) − b(1−A))² ≥ 0. Dividing by a + b > 0 gives E(A) ≥ 4ab/(a+b) for every A.
5. **The bound is positive.** 4ab/(a+b) > 0 because a > 0 and b > 0. The megabar, T > 0, liquid and metallic conditions come straight from the witness the hypothesis supplies.

## Why the hypothesis is needed
Take a world that is still a megabar metallic liquid at every (P, T) and whose electrons are condensed (αe = −1), but whose protons are not condensed (αp = +1). The equilibrium proton density is max(0, −1) = 0, so b = 0. Then E(−1) = a·0 + 0 = 0, so no positive c can bound E from below and the Result fails.

The non-screenable superflow therefore comes from the wild part of the claim: protons pairing at the same time as electrons. The liquid and metallic conditions alone do not give it.

```lean
/-- Equilibrium condensate density: the minimiser of `glFree α β` on `ρ ≥ 0`. -/
def eqDensity (α β : ℝ) : ℝ := max 0 (-α / β)

/-- Kinetic (gradient) energy density of a uniform state in which the electron
    condensate (charge −1, stiffness `a = ρe/me`) and the proton condensate
    (charge +1, stiffness `b = ρp/mp`) both wind their phase with unit gradient,
    in the presence of a uniform vector potential `A` (units e = ħ = 1). -/
def windEnergy (a b A : ℝ) : ℝ := a * (1 + A) ^ 2 + b * (1 - A) ^ 2

/-- There is a megabar, positive-temperature metallic liquid state in which a
    co-directional phase winding of both condensates carries an energy that no
    vector potential can bring below a fixed positive constant: an unscreenable
    (neutral) superflow. -/
def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ,
      c ≤ windEnergy (eqDensity (w.αe P T) (w.βe P T) / w.me)
                     (eqDensity (w.αp P T) (w.βp P T) / w.mp) A
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English goes beyond what Result states, in three ways.
  - **Physics claims Lean doesn't model.** The English says "megabar hydrogen carries a mass superflow that the electromagnetic field cannot screen" and calls this "genuine superfluid behaviour." The Lean Result only bounds one hand-written quadratic, `a(1+A)² + b(1−A)²`, over a constant scalar `A`. It has no vortices, no field dynamics and no Meissner calculation.
  - **Hydrogen's properties are assumed, not derived.** "Hydrogen is a metallic liquid" holds only because the uninterpreted predicates `isLiquid` and `isMetal` are copied straight from the hypothesis's witness.
  - **The sharp bound isn't in Result.** The English cites `c = 4ab/(a+b)`, attained at `A = (b−a)/(a+b)`. Result only says some `c > 0` exists.
  - **Arguable model error.** A single scalar `A` with a "uniform phase gradient" is a gauge-trivial toy. For a uniform state, any constant `A` can be absorbed into the phases. So "cannot be screened" here is purely the arithmetic fact that two positive quadratics with different minimisers have a positive minimum sum.
- **FROM_WILD:** Proton condensation is used, but the result is close to a restatement of the hypothesis.
  - **What the hypothesis already says.** "Both species condensed" is, by Babaev's own definition, what "superconducting superfluid" means. The co-directed neutral mode is that superfluid component.
  - **What the proof adds.** It only shows that α < 0 gives density > 0, so the stiffness is > 0. After that, a sum of two positive quadratics in `A` with different minimisers is bounded below. That is known algebra applied to the modelling choice in `windEnergy`. The hypothesis is just instantiated.
  - **What the counterexample shows.** It only shows you need b > 0, which is the definition of proton condensation. There is no new physical consequence.
  - **The interesting prediction is untouched.** The source's "If true" claim, that a magnetic field drives a superconductor-to-superfluid transition, is not what's derived here.
- **NOVELTY:** The co-directed electron–proton mode is the central claim of Babaev–Sudbø–Ashcroft (Nature 431, 666, 2004). It is neutral, so it doesn't couple to the magnetic field and the field cannot screen it. It also appears in their 2005 PRL on observability and in Babaev's earlier two-component GL work. Search: "Babaev Sudbo Ashcroft liquid metallic hydrogen neutral superfluid mode … cannot screen." The search snippets describe the neutral mode not coupling to the field. I didn't open the full papers.
  - https://arxiv.org/abs/cond-mat/0410408
  - https://arxiv.org/abs/cond-mat/0507605
  - https://ideas.repec.org/a/nat/nature/v431y2004i7009d10.1038_nature02910.html
  - https://archive.aps.org/mar/2005/b32/10
- **Verdict:** Not worth keeping. It's a trivial restatement of a known 2004 result.
