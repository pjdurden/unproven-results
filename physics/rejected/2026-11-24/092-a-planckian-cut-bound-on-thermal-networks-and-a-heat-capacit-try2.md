# A Planckian cut bound on thermal networks, and a heat-capacity floor for nodes joined by open quantum channels

- Hypothesis: #92 Planckian time is a universal speed limit ([file](../../hypotheses/092-planckian-time-is-a-universal-speed-limit.md))
- Date: 2026-11-24
- Status: REJECTED by the AI check
- Novelty: see check

## Hypothesis assumed
The hypothesis is ambiguous, so I fix this form. Let Γ be the decay rate of an exponential, energy-exchanging relaxation mode of a many-body system, in linear response about equilibrium at temperature T. Then

Γ ≤ c k T/ħ,

with one constant c of order 1 for all such modes. Elastic momentum scattering, coherent dephasing and charge (RC) modes are excluded. Only the bound is used, not its saturation by strange metals.

## Result
Take M bodies ("nodes") with heat capacities C_i > 0. They exchange heat through conductances K_ij = K_ji ≥ 0 and are otherwise isolated. Split the nodes into any two nonempty groups S and S'. Write C_S and C_S' for the total heat capacities of the groups, and K(S|S') for the sum of all K_ij across the cut.

**(A) Cut bound.** For every one of the 2^(M-1) - 1 cuts,

K(S|S') ≤ (c k T/ħ) C_S C_S' / (C_S + C_S').

**(B) Heat-capacity floor.** Let N = K(S|S')/g0, where g0 = πk²T/(6ħ) is the quantum of thermal conductance. N is the effective number of fully open channels across the cut. Then

C_S C_S' / (C_S + C_S') ≥ (π/6c) N k.

Temperature has cancelled. A fixed N sets a fixed floor, while the third law sends the left side to zero as T → 0. A network with N fixed must therefore stop being a network of nodes with their own temperatures and constant conductances below some T* > 0.

**(C) Metallic nodes.** Let each node have C = π²k²T/(3δ), where δ is the mean single-particle level spacing counting spin. Then:

- One node joined to a large reservoir by N channels: kT ≥ Nδ/(2πc).
- An even ring of identical nodes with N channels per link: kT ≥ 2Nδ/(πc).

The ring threshold is 4 times the single-contact threshold. It is also higher than the result of testing nodes one at a time, by a factor 2(1 - 1/M).

## Why it matters
The bound applies to heat flow across every cut, although the hypothesis concerns only the fastest mode. It can therefore be tested from measured K_ij and C_i, without observing any relaxation in time. Joining nodes into an array tightens the constraint: nodes allowed individually can be forbidden collectively.

Illustration with chosen, not measured, numbers: δ = 1 μeV, N = 10, c = 1.

- Single contact: kT* = 1.59 μeV, so T* ≈ 18 mK.
- Ring: kT* = 6.37 μeV, so T* ≈ 74 mK.

Between 18 and 74 mK, one such dot on a reservoir is allowed, but the ring is not. A ring that still obeyed the network equations at 50 mK, with these parameters confirmed, would contradict the hypothesis for c = 1. It would contradict it for every c below 74/50 ≈ 1.5.

## Logic
1. For small deviations θ_i from the common temperature T, energy balance gives C_i dθ_i/dt = -Σ_j K_ij(θ_i - θ_j). In matrix form, C dθ/dt = -Lθ, where L is symmetric, positive semidefinite, and Lu = 0 for u = (1,...,1).

2. Set y = C^(1/2)θ. Then dy/dt = -Ry, with R = C^(-1/2) L C^(-1/2) symmetric. Its eigenvalues λ are real and nonnegative, and each is the rate of an exponential energy-relaxation mode. By the hypothesis, λ_max ≤ c k T/ħ.

3. λ_max is at least the Rayleigh quotient of any trial vector: λ_max ≥ (Σ_{i<j} K_ij(θ_i - θ_j)²) / (Σ_i C_i θ_i²).

4. Choose θ_i = 1 - p on S and θ_i = -p on S', with p = C_S/(C_S + C_S'). This is orthogonal to the conserved total-energy mode, since Σ C_i θ_i = 0. The numerator is K(S|S'), because only links across the cut contribute. The denominator is C_S(1-p)² + C_S' p² = C_S C_S'/(C_S + C_S').

5. Hence K(S|S')(C_S + C_S')/(C_S C_S') ≤ λ_max ≤ c k T/ħ. This is (A).

6. Put K(S|S') = Nπk²T/(6ħ) into (A). One factor kT/ħ cancels on each side, which gives (B).

7. Single node and reservoir: C_S' → infinity, so C ≥ (π/6c)Nk. Inserting C = π²k²T/(3δ) gives kT ≥ Nδ/(2πc).

8. Even ring: take S as alternate nodes. The cut has M links, so K(S|S') = MK. Also C_S = C_S' = MC/2, so the reduced capacity is MC/4. Then 4K/C ≤ c k T/ħ. With K = N g0 this gives C ≥ (2π/3c)Nk, hence kT ≥ 2Nδ/(πc).

9. For comparison, a one-node cut of the ring has K(S|S') = 2K and reduced capacity C(1 - 1/M). It gives only 2K/[C(1 - 1/M)] ≤ c k T/ħ, weaker than step 8 by the factor 2(1 - 1/M).

**Dimensions.** K is power/temperature and C is energy/temperature, so K/C is a rate, as is kT/ħ. In (B) both sides are heat capacities. In (C) both sides are energies.

**Limits.**
- Two nodes: the cut bound is exact, since λ = K(1/C_1 + 1/C_2).
- Even ring: exact eigenvalues are (2K/C)(1 - cos q), with maximum 4K/C at q = π. The alternating cut reproduces this, so no tighter condition exists.
- ħ → 0 at fixed K and C: (A) becomes vacuous.
- N → 0: no constraint.

**Consistency with existing bounds.**
- Quantum limit on heat flow: K ≤ N_modes g0 caps K for a given number of modes. (B) is compatible with this and instead limits how many open modes a small body can support.
- Escape rate: the standard mean escape rate from a chaotic dot with N open channels is Nδ/(2πħ). The single-contact result in (C) says exactly that this rate is at most c k T/ħ. Below T*, the lifetime broadening of the levels exceeds about c k T, so loss of a separate nodal temperature is physically reasonable.
- Hod's relaxation bound, τ ≥ ħ/(πkT), corresponds to c = π. Using it lowers every threshold in (C) by π: the illustration becomes about 6 mK and 24 mK. Both remain positive, and their ratio stays 4.
- Diffusion: a ring with spacing a has D = Ka²/C, so step 8 gives D ≤ c k T a²/(4ħ). This has the form of causality-type upper limits, D at most of order v²τ with v = a/τ and τ = ħ/kT.
- Reported counterexamples to Planckian transport bounds concern transport scattering rates, which the fixed formulation excludes. They do not determine c here.

## Where the hypothesis is used
Once, in step 2, where it caps the largest eigenvalue of the network. Two features are essential. The bound must cover every energy mode, including the fastest, which turns it into a condition on all cuts. It must also be linear in T, which cancels the linear T of g0 and leaves a temperature-independent floor in (B). Without the hypothesis, steps 3 and 4 only bound λ_max from below and put no limit on K or C.

## Extra inputs
- Lumped network: each node has its own temperature, and K_ij is independent of frequency up to the rate λ_max: assumed.
- Symmetric, nonnegative K_ij (time-reversal symmetric, passive, with no chiral heat flow and no thermoelectric coupling): assumed.
- Positive heat capacities and energy conservation: standard.
- Rayleigh variational principle for symmetric matrices: standard.
- Quantum of thermal conductance g0 = πk²T/(6ħ): standard. N is defined as K/g0, so reductions such as heat Coulomb blockade are included in N.
- Third law, C → 0 as T → 0: standard. The existence of T* > 0 also assumes that N does not vanish with T.
- Sommerfeld heat capacity: assumed in (C) only. It requires the level structure to be smeared, through kT not far below δ or through broadening by the contacts.
- The network modes count as many-body relaxation in the sense of the hypothesis: assumed. Noninteracting nodes may not qualify.

## Weakest step
Step 1 near the bound. A frequency-independent K is safe only for rates well below kT/ħ, and a nodal temperature requires internal equilibration faster than λ_max. At λ_max ≈ c k T/ħ both are marginal. The inequalities therefore hold rigorously only as conditional statements: a system accurately described by the network equations, and subject to the hypothesis, must obey every cut bound. Crossing T* means that either this description or the hypothesis has failed, and an experiment must show that the description still holds before blaming the hypothesis.

The order-1 value of c is also unknown. All thresholds in (C) scale as 1/c, while the ratio 4 does not depend on c. That ratio compares two upper-bound thresholds and is not a prediction that either is saturated.

## Check report (separate AI call)
VERDICT: INVALID
NOVELTY: NOT FOUND
NOTES:

**Overall.** The linear algebra and arithmetic are correct. The submission fails on:
- the physics linking K and C to a relaxation rate;
- the claim that the result is testable without time-domain information;
- the worked example;
- one of its consistency checks.

**A. Steps that check**

- **Steps 1–2.** R = C^(-1/2) L C^(-1/2) is symmetric and positive semidefinite, so its eigenvalues are real and nonnegative. Correct within the network model.
- **Steps 3–5.** The trial vector has Σ C_iθ_i = C_S(1-p) - C_S'p = 0. The denominator is C_S C_S'/(C_S+C_S'), and the numerator is K(S|S') because the jump is 1. (A) follows. The cut count 2^(M-1) - 1 is right.
- **Step 6.** N(πk²T/6ħ) ≤ (ckT/ħ)C_red gives C_red ≥ (π/6c)Nk. Correct.
- **Step 7.** π²k²T/(3δ) ≥ πNk/(6c) gives kT ≥ Nδ/(2πc). Correct.
- **Step 8.** 4K/C ≤ ckT/ħ gives C ≥ (2π/3c)Nk, so kT ≥ 2Nδ/(πc). Correct. The spectrum maximum 4K/C at q = π is right for even M.
- **Step 9.** The ratio is 4/[2/(1-1/M)] = 2(1-1/M). Correct. It equals 1 at M = 2 (a two-node ring with two links), so "higher" needs M ≥ 4.
- **Numbers.** 1.59 μeV is 18.5 mK and 6.37 μeV is 73.9 mK. With c = π they become 5.9 and 23.5 mK. All fine.
- **Dimensions.** All consistent.
- **Hod's bound.** It exists, τ ≥ ħ/(πkT), and c = π is the right translation.

**B. Errors and gaps**

1. **The "test without observing relaxation" claim is false and contradicts the submission's own "Weakest step" (fatal).**
   - "Why it matters" says the bound "can therefore be tested from measured K_ij and C_i, without observing any relaxation in time".
   - Static K_ij and C_i give only the lumped matrix R. The hypothesis limits actual decay rates.
   - These coincide only if K is frequency-independent up to λ_max and each node equilibrates internally faster than λ_max. Both are dynamical facts that static K and C do not determine.
   - Static data violating (A) would therefore contradict nothing. The actual modes could be slower than λ_max, or not exponential.
   - "Weakest step" concedes that an experiment must show the description holds. Both statements cannot stand.

2. **The hypothesis itself undermines the network before the threshold (fatal for the use made of the result).**
   - A nodal temperature requires Γ_int ≫ λ_max. Internal energy equilibration is itself an energy-relaxation mode, so the same hypothesis gives Γ_int ≤ ckT/ħ.
   - The assumptions therefore already imply λ_max ≪ ckT/ħ. This is strictly stronger than the inequality derived in steps 2–5.
   - Wherever step 1 is controlled, (A) holds with slack. Where (A) would bind, step 1 is unjustified.
   - T* is thus not the temperature at which the network stops being valid; failure comes earlier. The submission calls the description "marginal" at the bound but never draws this consequence.

3. **The illustration is outside the model by standard dot physics (fatal for (C) as applied).**
   - For a diffusive or chaotic dot below the Thouless energy E_Th, inelastic electron-electron relaxation scales as Γ_ee ~ (δ/ħ)(kT/E_Th)² (Sivan–Imry–Aronov; order-1 factors dropped).
   - The escape rate is Nδ/(2πħ). A nodal temperature needs Γ_ee above it, so kT ≳ E_Th (N/2π)^(1/2), or beyond the E_Th scaling regime if that exceeds E_Th.
   - For N = 10 this is kT ≳ 1.3 E_Th. The escape formula quoted from chaotic-dot theory requires E_Th ≫ Nδ/2π.
   - So electrons leave before equilibrating at temperatures far above both 18 and 74 mK. The network equations fail there with no reference to any Planckian bound.
   - "Between 18 and 74 mK, one such dot is allowed, but the ring is not" and the "50 mK ring" falsification therefore compare two settings in which the model is already invalid. The stated lifetime-broadening criterion misplaces the failure point.

4. **The modes used are arguably excluded by the fixed hypothesis.**
   - In (C) the decay rate K/C reduces exactly to Nδ/(2πħ). This is the single-particle elastic escape rate: independent of T and of interactions, and present for noninteracting electrons.
   - The submission excludes elastic scattering and coherent dephasing, then applies the bound to heat carried by elastic transmission through open channels.
   - The last extra input admits "noninteracting nodes may not qualify". Yet (C) and the illustration use free-electron (Sommerfeld) C and Wiedemann–Franz-type K, with no check that they do qualify.
   - If such modes do count, a noninteracting dot with kT < Nδ/(2πc) is a direct challenge to the hypothesis, not merely a "breakdown of nodes". If they do not count, (C) has no content.

5. **Same-N comparison and pairwise K.**
   - "N includes heat Coulomb blockade" is not harmless. In floating islands the suppression is nonlocal and depends on the other channels on both islands. A double-island study (arXiv:2511.06783) reports an extra suppression scaling as M²/(2N+M)² beyond the single-island one.
   - The effective N of the same physical contact therefore differs between a single dot on a reservoir and a ring. The factor 4 holds only at equal effective N, not for "joining" a given device into an array.
   - It is also inflated. A ring node has 2N channels, so a factor 2 is trivial. Only 2(1-1/M) is collective.

6. **The diffusion check is circular.** D ≤ ckTa²/(4ħ) is compared with v²τ after defining v = a/τ, so v²τ = a²/τ by construction. In Hartman–Hartnoll–Mahajan, v is an independent light-cone velocity and τ_eq the local equilibration time. The submission's check does not test against that bound.

7. **Derivative character.** (A) and (B) follow in two lines once "λ_max ≤ ckT/ħ" is imposed: a Rayleigh quotient with a two-valued vector, then K = N g0. The single-contact part of (C) restates "escape rate ≤ ckT/ħ", as the submission says. The cut statement is neat but carries little physics beyond the hypothesis.

**C. Use of the hypothesis.** Restricting it to energy modes is a narrowing, not a strengthening. Applying it to inter-node elastic heat transfer is an added interpretation (item 4). The review (2107.07802) ties Planckian quasiparticles to inelastic scattering, and the many-body constraint to local thermalization. I checked only its abstract.

**D. Limited restatement that would survive.** "If a network with constant K_ij and C_i is an accurate dynamical description up to λ_max, and its modes are covered by the hypothesis, every cut obeys (A)." The static testability, illustration, T* interpretation and diffusion check would have to go.

**E. Searches**

I searched for: a Planckian bound on K/C and a minimum heat capacity per channel; Planckian bounds with a graph Laplacian or cuts; thermal RC time with channel count and dot escape rate; K/C in metallic-island arrays with local-temperature breakdown; upper bounds on diffusivity, Hod, and Sivan–Imry–Aronov. No source with the cut bound, the N-channel heat-capacity floor or the ring factor turned up. This was not an exhaustive literature search, and most items below were seen as search summaries rather than read in full.

Closest prior work:
- https://arxiv.org/abs/2107.07802 (Hartnoll–Mackenzie review)
- https://arxiv.org/abs/2506.19188 (information-theoretic bound, τ ≥ τ_Pl/2; the closest rigorous relative, not cited. It applies to thermalization for a nontrivial class of Hamiltonians, so it does not transfer automatically to one network mode.)
- https://arxiv.org/abs/2310.16948 (Delacrétaz, bound on thermalization from diffusive fluctuations)
- https://arxiv.org/abs/2602.17638 (Qi, Milekhin, Delacrétaz, time for diffusion to emerge)
- https://arxiv.org/abs/1706.00019 (Hartman–Hartnoll–Mahajan, upper bound on diffusivity)
- https://arxiv.org/abs/1908.04792 (Mousatov–Hartnoll, heat diffusion in insulators)
- https://arxiv.org/abs/1308.1813 (heat transport and thermal relaxation resistance in mesoscopic capacitors)
- https://arxiv.org/abs/2511.06783 (heat Coulomb blockade in a double island)
- https://arxiv.org/abs/2510.20491 (thermal transport in a metallic island array)
- https://arxiv.org/abs/cond-mat/9604101 (Blanter, inelastic lifetime in quantum dots, building on Sivan–Imry–Aronov)
