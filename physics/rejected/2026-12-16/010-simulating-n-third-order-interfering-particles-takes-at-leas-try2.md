# Simulating N third-order-interfering particles takes at least 3N/2 quantum particles

- Hypothesis: #10 Genuine third-order interference ([file](../../hypotheses/010-genuine-third-order-interference.md), [Lean](../../formal/H010.lean))
- Date: 2026-12-16
- Status: REJECTED
- Lean: [010-simulating-n-third-order-interfering-particles-takes-at-leas-try2.lean](010-simulating-n-third-order-interfering-particles-takes-at-leas-try2.lean)

## Result

Take a world with genuine third-order interference. There is a detector pixel `o` with the following property.

Run N independent particles, each through its own copy of the slit apparatus, and record the rate at which all N land on pixel `o`, for every choice of open slits in every copy. Suppose a quantum experiment with M particles reproduces this one coincidence rate exactly. Then **3N ≤ 2M**, so at least 50 percent more quantum particles are needed, at every N ≥ 1.

The quantum side is very permissive:
- The M particles may be entangled in any way, may interact after the slits, and may couple to an environment of any dimension.
- Each particle may be routed coherently to any slit of any copy.
- The amplitude of a joint route may depend arbitrarily on which of the slits it meets are open and which are closed. Blocked particles may therefore leave traces, and particles may ignore the slits.
- The only limits are that each particle meets one slit, and that rates are squared norms of summed amplitudes.

For comparison (an informal remark, not part of the Lean statement), N ordinary quantum particles are reproduced by N quantum particles. In a third-order world the overhead is at least a fixed ratio, which entanglement and collective strategies cannot remove as N grows.

## How it follows from the hypothesis

1. The hypothesis gives disjoint slit groups A, B, C and a pixel `o` with third-order term I3 ≠ 0. Attach one on/off switch to each group in each of the N copies, 3N switches in total.
2. Give each switch setting the sign ∏(+1 if on, −1 if off). For one copy, the signed sum of the detection probability over its 8 settings equals I3, using that a fully blocked apparatus never clicks (`local_val`).
3. The copies are independent, so the signed sum of the coincidence rate over all 2^(3N) settings factorises into I3^N (`wild_alt`). This is nonzero because I3 ≠ 0.
4. On the quantum side, expand the squared norm into a double sum over pairs of joint routes (`normsq_expand`). Since A, B, C are disjoint, each particle's slit is controlled by at most one switch, so a pair of routes senses at most 2M switches.
5. If 2M < 3N, every pair of routes misses some switch. Flipping that switch reverses the sign and leaves the term unchanged, so each term sums to zero (`alt_zero`, `quantum_alt`).
6. An exact simulation with 2M < 3N would therefore force I3^N = 0, a contradiction. Hence 3N ≤ 2M (`main`).

## Why the hypothesis is needed

The bound is false in some worlds without the wild effect. In the world `w0`, where nothing is ever detected, zero quantum particles reproduce the rate for N = 1, and 3 ≤ 0 fails (`needs`). In the proof, the hypothesis enters as the nonzero number I3 whose N-th power must survive. If I3 vanished at every pixel, step 6 would give no contradiction.

```lean
/-- For a joint route `t` of `M` particles (particle `m` meets slit `(t m).2` of
apparatus copy `(t m).1`), the record of which of the slits met are open, when
the open slits of copy `l` are `S l`. -/
def passed {N M n : ℕ} (t : Fin M → Fin N × Fin n) (S : Fin N → Finset (Fin n)) :
    Fin M → Bool :=
  fun m => decide ((t m).2 ∈ S (t m).1)

/-- The detection rate in a general quantum experiment with `M` particles and `N`
copies of an `n`-slit apparatus: the squared norm of a sum of amplitudes over
joint routes. The amplitude of a route is a vector in a Hilbert space `H`
(detector and environment included) and may depend in any way on whether the
slits met on that route are open or closed. Entangled inputs, later
interactions, decoherence and absorption are all allowed. -/
def quantumRate {N M n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ : (Fin M → Fin N × Fin n) → (Fin M → Bool) → H)
    (S : Fin N → Finset (Fin n)) : ℝ :=
  ‖∑ t : Fin M → Fin N × Fin n, ψ t (passed t S)‖ ^ 2

/-- There is a pixel `o` such that, for every `N`, any `M`-particle quantum
experiment reproducing the rate at which `N` independent particles, each sent
through its own copy of the apparatus, all land on `o` (for all choices of open
slits) must use `M ≥ 3N/2` particles. -/
def Result (w : World) : Prop :=
  ∃ o : Fin w.nOut, ∀ (N M : ℕ) (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H]
    (ψ : (Fin M → Fin N × Fin w.nPaths) → (Fin M → Bool) → H),
    (∀ S : Fin N → Finset (Fin w.nPaths),
      quantumRate ψ S = ∏ l : Fin N, w.prob (S l) o) →
    3 * N ≤ 2 * M
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: YES
NOVELTY: KNOWN
NOTES:

**Verdict:** not worth keeping as a new result. The statement is correct and faithfully described, but it is a one-line corollary of published theorems. I did not find the exact sentence "N third-order particles need at least 3N/2 quantum particles" in print. I mark it KNOWN because both halves are published and combining them only means setting m = 3N.

**1. MATCH**
- The body states every restriction in the Lean: one pixel `o`, exact reproduction, all choices of open slits, product (independent) rates, one slit per particle, and rates as squared norms of summed amplitudes.
- `3 * N ≤ 2 * M` is the claimed bound.
- The remark that N ordinary particles are reproduced by N quantum particles is flagged as outside the Lean.
- The title is looser than the theorem. It omits "exactly" and that only one coincidence rate is matched, but the body supplies both.

**2. FROM_WILD**
- Result is not a consequence of the modelling assumptions. It fails in any world whose rates come from one-particle quantum amplitudes, because M = N then suffices and 3N ≤ 2N is false for N ≥ 1. Result therefore forces a departure from one-particle quantum theory.
- The hypothesis enters as I3 ≠ 0, and I3^N must survive against a quantum side of degree at most 2M. That use is essential, though thin. At N = 1 the result says little more than "one quantum particle has no third-order term".
- **Caveat:** third-order interference is sufficient but not necessary.
  - Take two slits and one pixel, with prob = 1 only when both slits are open. Every I3 on disjoint sets is then 0, so Hypothesis fails.
  - The N-copy rate is the AND of 2N switches. The amplitude must vanish except when all are on, so it has degree 2N in the switches, which forces M ≥ 2N. Result therefore holds.
  - This is my own hand argument, not checked in Lean. The overhead is thus not a signature of third-order interference. The `needs` example (`w0`) shows only that some non-wild worlds fail the bound.

**3. NOVELTY**
- **Horvat, "Quantum Interference and the Limits of Separability" (2025):** m-th order interference needs at least ⌈m/2⌉ quantum particles, and n particles give I_m = 0 for m > 2n. This covers possibly entangled particles and any internal dimension. With m = 3N it gives the claimed bound. https://arxiv.org/abs/2510.21015
- **Horvat and Dakić, "Interference as an information-theoretic game" (Quantum, 2021):** k quantum systems cannot exceed 2k-th order. Interference order is additive under composition in classical and quantum theory, and in generalized probabilistic theories under extra assumptions such as local tomography. It also proposes the order as a semi-device-independent witness of particle number. Additivity gives order 3N for N third-order particles; here it is just I3^N ≠ 0. https://arxiv.org/abs/2003.12114
- **Pleinert, von Zanthier and Lutz, "Many-particle interference to test Born's rule" (2020):** all interference terms of order 2M+1 and higher vanish for M particles. https://arxiv.org/abs/1810.08221
- **Barnum, Lee and Selby, "Oracles and query lower bounds in generalised probabilistic theories" (2018):** an analogous ⌈n/k⌉ query lower bound for theories at level k of Sorkin's hierarchy. https://arxiv.org/abs/1704.05043

**What may be new:** the explicit "simulation overhead" framing, the model in which closed slits can leave traces, and the Lean formalization. These are presentation and packaging, not new physics.

**Searches:** many-particle Sorkin parameters and order 2M; query lower bounds with higher-order interference; simulating third-order interference with multiple quantum particles (3N/2); k-particle parity games and interference order.

**Limits of the check:** I read the first three papers through automated extraction of their HTML versions. For the two Horvat papers it covered only the first 100,000 characters, so an explicit N-copy simulation statement could sit in the unread part. For Barnum, Lee and Selby I saw only search summaries.
