# Neutral mass supercurrent with zero charge current in megabar liquid metallic hydrogen

- Hypothesis: #91 Metallic hydrogen is a superconducting superfluid ([file](../../hypotheses/091-metallic-hydrogen-is-a-superconducting-superfluid.md), [Lean](../../formal/H091.lean))
- Date: 2026-12-05
- Status: REJECTED
- Lean: [091-neutral-mass-supercurrent-with-zero-charge-current-in-megaba-try2.lean](091-neutral-mass-supercurrent-with-zero-charge-current-in-megaba-try2.lean)

## Result
In the model, there is a pressure of at least 1 Mbar and a positive temperature at which hydrogen is a metallic liquid with the following property. For any target mass flux G, there are flow velocities v_e (electron pairs) and v_p (proton pairs) such that:
- the combined electric supercurrent is exactly zero, and
- the combined mass supercurrent equals G.

So dense hydrogen can carry mass of any size and either sign as a supercurrent with no electric current at all. This is the superfluid side of the claimed state: electron and proton pairs flow together as a neutral fluid.

The densities used are the equilibrium (free-energy minimising) pair densities n = max(0, −α/β). Each pair carries charge ±2e and mass 2m. The charge flux in units of e is J = 2 n_p v_p − 2 n_e v_e. The mass flux is M = 2 m_e n_e v_e + 2 m_p n_p v_p.

## How it follows from the hypothesis
1. **Lemma `condensed_density_pos`:** if a GL condensate with β > 0 is condensed, its equilibrium density is positive. If α ≥ 0, then f(σ) = ασ + (β/2)σ² ≥ 0 = f(0) for every σ ≥ 0. That would make ρ = 0 the minimiser, which contradicts condensation. So α < 0, which gives −α/β > 0 and therefore n = max(0, −α/β) > 0.
2. **Choose the state:** the hypothesis gives a megabar, positive-temperature, liquid, metallic state (P, T) in which both species are condensed. Step 1 then gives n_e > 0 and n_p > 0.
3. **Lemma `neutral_flow`:** take D = 2 n_e n_p (m_e + m_p). D > 0 because m_e > 0 and m_p > m_e > 0.
   - Set v_e = n_p G / D and v_p = n_e G / D.
   - The pair particle currents are then equal: n_e v_e = n_p v_p. Because the charges are opposite, the electric current cancels identically.
   - The mass flux is 2 n_e n_p (m_e + m_p) G / D = G.
4. Combining steps 2 and 3 for every G gives the Result at the same (P, T).

## Why the hypothesis is needed
Both condensates are required.

- If only the electrons condense (n_p = 0), zero charge current forces n_e v_e = 0, so v_e = 0 and the mass current is 0. A charged condensate on its own cannot carry dissipationless mass flow without carrying charge.
- If no proton condensate exists, the same argument shows the mass current must be 0.

`needs` exhibits a world of this kind: a metallic liquid at all pressures, with electrons condensed (α_e = −1) but protons not condensed (α_p = 1). There, a target mass flux G = 1 cannot be reached with zero charge current.

```lean
/-- Equilibrium (free-energy minimising) pair density of a GL condensate. -/
def eqDensity (α β : ℝ) : ℝ := max 0 (-α / β)

/-- Electric supercurrent density in units of e: proton pairs carry +2e,
    electron pairs carry -2e; `ne, np` are pair densities, `ve, vp` pair velocities. -/
def chargeFlux (ne np ve vp : ℝ) : ℝ := 2 * np * vp - 2 * ne * ve

/-- Mass supercurrent density: pairs have masses `2 me` and `2 mp`. -/
def massFlux (me mp ne np ve vp : ℝ) : ℝ := 2 * me * ne * ve + 2 * mp * np * vp

/-- At megabar pressure and positive temperature, liquid metallic hydrogen can
    carry any prescribed mass supercurrent with exactly zero electric current. -/
def Result (w : World) : Prop :=
  ∃ P T : ℝ, 1e11 ≤ P ∧ 0 < T ∧ w.isLiquid P T ∧ w.isMetal P T ∧
    ∀ G : ℝ, ∃ ve vp : ℝ,
      chargeFlux (eqDensity (w.αe P T) (w.βe P T)) (eqDensity (w.αp P T) (w.βp P T)) ve vp = 0 ∧
      massFlux w.me w.mp (eqDensity (w.αe P T) (w.βe P T))
        (eqDensity (w.αp P T) (w.βp P T)) ve vp = G
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The formal Result is narrower than the English. It only says that two numbers can be found that make a linear expression for charge flux equal 0 and a linear expression for mass flux equal G. The densities are max(0, −α/β). The model has no dynamics, gauge field, vector potential, phase gradients, critical velocities, stability or dissipation. Calling these flows "supercurrents" that dense hydrogen "can carry," and saying "electron and proton pairs flow together as a neutral fluid," reads physics into what is only arithmetic. "Any size" also ignores depairing and critical-current limits, which the model leaves out.
- **FROM_WILD:** The hypothesis is used only to get n_e > 0 and n_p > 0. That step is trivial: α < 0 implies −α/β > 0. After that, the Result is a solvable 2×2 linear system with a nonzero determinant: set n_e·v_e = n_p·v_p and scale. The parts that make the claim wild are left as free predicates: `isLiquid`, `isMetal`, and the 1 Mbar threshold. They pass straight from hypothesis to Result and never affect the argument. The same holds for any two oppositely charged condensates with positive density and positive masses. The `needs` example shows only that a density of zero kills the mode, which is obvious. This is decorative use of the hypothesis plus elementary algebra.
- **NOVELTY:** This is the known neutral superfluid mode of the Babaev–Sudbø–Ashcroft two-component model. In that mode, electron and proton currents flow in the same direction and carry mass but no charge. It is stated explicitly in the original 2004 Nature paper and in the 2005 PRL "Observability of a projected new state of matter: a metallic superfluid" (cond-mat/0507605). A 2005 Monte Carlo study (cond-mat/0508286) also reports flows in the same direction without dissipation and ohmic resistance when the two currents run against each other. Search: "Babaev Sudbo Ashcroft metallic hydrogen neutral superfluid mode co-directed flow electron proton condensates zero charge current."
- **Verdict:** Don't keep it. The math is trivial, the hypothesis is used only decoratively, and the result is an over-dressed restatement of a known feature of the model.

Sources:
- [arXiv cond-mat/0410408 (Nature 2004)](https://arxiv.org/abs/cond-mat/0410408)
- [Observability of a projected new state of matter: a metallic superfluid (cond-mat/0507605)](https://arxiv.org/abs/cond-mat/0507605)
- [cond-mat/0508286 (Monte Carlo study)](https://arxiv.org/abs/cond-mat/0508286)
- [Nature abstract via RePEc](https://ideas.repec.org/a/nat/nature/v431y2004i7009d10.1038_nature02910.html)
- [APS March Meeting 2005 abstract](https://archive.aps.org/mar/2005/b32/10)
- [APS March Meeting 2006 abstract](https://archive.aps.org/mar/2006/k42/9)
