# A closed loop of copying elements has exactly log 2 of experience at any size, and its quality does not follow the circulating pattern

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [096-a-closed-loop-of-copying-elements-has-exactly-log-2-of-exper-try2.lean](096-a-closed-loop-of-copying-elements-has-exactly-log-2-of-exper-try2.lean)

## Result

Take n binary elements wired in one closed loop, where each element copies the element before it. An activity pattern then circulates around the loop. Consider any world where the claim holds and which contains such a loop in a starting pattern s, and also the same loop as it is t ticks later. For every loop size n ≥ 1, every s and every t:

1. **Conscious:** the loop has experience both at the start and after t ticks.
2. **Same quantity at every size:** the quantity is exactly log 2 (one bit) at both times. A loop of a million elements has as much experience as a single element copying itself.
3. **Same quality:** what the experience is like after t ticks is identical to what it was like at the start.
4. **The state does change:** if the pattern is not uniform, the physical state at each tick differs from the state at the next.

So a signal can circulate forever, changing the physical state at every step, while nothing in the experience registers it. Neither the quantity nor the quality of the experience marks the passage of time. Any theory on which the felt quality of such a loop tracks its changing pattern is incompatible with the claim.

Φ here is the simplified system-level version in the frozen file, not the full IIT 4.0 quantity. The statement of `Result` does not mention Φ. It speaks only of wiring, states and phenomenal facts.

## How it follows from the hypothesis

1. **Effect of a cut** (`avg`, `cut_hit`, `cut_miss`). Averaging a copying element over noise gives probability 1/2 if its source was cut, and leaves it unchanged otherwise.
2. **Every cut hits something** (`exists_hit`). If no element outside M listened to M, then following the loop from outside M would never enter M. This contradicts the loop being closed. If M is everything, the cut severs the self-loop directly.
3. **Lower bound** (`norm_cut`, `hf_prod_le`, `phiCut_ge`). The intact loop gives its actual next state and its actual previous state probability 1. After a cut, each has probability 2^(-k), where k ≥ 1 is the number of elements hit. Both losses are therefore at least log 2.
4. **Upper bound** (`prod_single`, `phiCut_le`). Cutting the output of one element hits exactly one listener, so the effect loss is at most log 2. Hence Φ = log 2 for every size and pattern (`bigPhi_loop`).
5. **Moving in time is relabelling** (`shift_exists`, `iso_tick`). After t ticks the state is the old state with elements relabelled along the loop, and this relabelling preserves every mechanism. The earlier and later systems are therefore causally isomorphic.
6. **The state moves** (`tick_ne`, `state_moves`). A pattern unchanged by one tick would be constant along the whole loop, so a non-uniform pattern changes at every tick.
7. **Use of the hypothesis** (`main`). Since Φ = log 2 > 0, the claim gives experience at both times. Its identity of quantity with Φ gives log 2 at both times. Its claim that quality is intrinsic to causal structure turns step 5 into equality of quality.

## Why the hypothesis is needed

Items 1 to 3 concern phenomenal facts, which are free fields of a world. Physics alone does not fix them. Without the claim, a loop could have no experience, its quantity could grow with its size, or its quality could follow the circulating pattern. All three parts of the claim are used: existence, quantity and intrinsic quality. The theorem `needs` gives a world containing a self-copying element with no experience, where `Result` fails. Only item 4 is pure dynamics. It is included to show that the constancy of experience is not due to a constant physical state.

```lean
open Classical

/-- Each element `i` copies the present state of element `σ i`. -/
def copyMech {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) (x : St n) : ℝ :=
  if x (σ i) = true then 1 else 0

/-- One time step of the copying dynamics. -/
def tick {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : St n) : St n := fun i => x (σ i)

/-- The wiring `σ` is one closed loop through all elements, and there is at least one
element. -/
structure SingleLoop {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop where
  pos : 0 < n
  conn : ∀ a b : Fin n, ∃ k : ℕ, (⇑σ)^[k] a = b

/-- `tick` is the actual dynamics: the next state is `tick σ x` with probability one. -/
lemma tpm_tick {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : St n) :
    tpmOf (copyMech σ) x (tick σ x) = 1 := by
  unfold tpmOf
  refine Finset.prod_eq_one (fun i _ => ?_)
  cases h : x (σ i) <;> simp [tick, copyMech, h]

lemma copy_nonneg {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) (x : St n) :
    0 ≤ copyMech σ i x := by
  unfold copyMech; split_ifs <;> norm_num

lemma copy_le_one {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) (x : St n) :
    copyMech σ i x ≤ 1 := by
  unfold copyMech; split_ifs <;> norm_num

lemma tpm_copy_nonneg {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : St n) :
    0 ≤ tpmOf (copyMech σ) x y := by
  unfold tpmOf
  refine Finset.prod_nonneg (fun i _ => ?_)
  have h0 := copy_nonneg σ i x
  have h1 := copy_le_one σ i x
  split_ifs
  · exact h0
  · linarith

lemma tick_surj {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : St n) :
    ∃ a : St n, tick σ a = s := by
  refine ⟨fun i => s (σ.symm i), ?_⟩
  funext i
  simp [tick]

lemma loop_reach {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : St n) :
    0 < ∑ a : St n, tpmOf (copyMech σ) a s := by
  obtain ⟨a, ha⟩ := tick_surj σ s
  have h2 := tpm_tick σ a
  rw [ha] at h2
  exact Finset.sum_pos' (fun b _ => tpm_copy_nonneg σ b s)
    ⟨a, Finset.mem_univ _, lt_of_lt_of_eq zero_lt_one h2.symm⟩

/-- The physical system of copying elements with wiring `σ`, in state `s`. -/
abbrev loopSys {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : St n) : PhysSystem :=
  { n := n
    mech := copyMech σ
    mech_nonneg := copy_nonneg σ
    mech_le_one := copy_le_one σ
    state := s
    reachable := loop_reach σ s }

/-- For a closed loop of copying elements of any size, in any state: at the start and
after `t` ticks it has experience, of quantity exactly `log 2`, and of the same quality.
Yet if the pattern is not uniform, the physical state changes at every tick. -/
def Result (w : World) : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (s : St n), SingleLoop σ →
    ∀ (t i j : ℕ), w.sys i = loopSys σ s → w.sys j = loopSys σ ((tick σ)^[t] s) →
      w.conscious i ∧ w.conscious j ∧
      w.quantity i = Real.log 2 ∧ w.quantity j = Real.log 2 ∧
      w.quality j = w.quality i ∧
      ((∃ a b, s a ≠ s b) → (tick σ)^[t + 1] s ≠ (tick σ)^[t] s)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN

NOTES:

**MATCH.** The four numbered items correspond to the conjuncts of `Result`.
- The English states the conditions: the world must contain both the loop and its t-tick-later version, n ≥ 1, and the pattern must be non-uniform for item 4. It also discloses that Φ is simplified.
- The "same loop later" is formally a second system index j, and the English says this too.
- The sentences on the "passage of time" and "any theory … is incompatible" are commentary. They are acceptable only as glosses on "same quality at every tick". `Result` contains no notion of felt time.

**FROM_WILD.** The hypothesis is only instantiated. All the non-trivial content is ordinary mathematics about the file's own definitions:
- **Φ(loop) = log 2 for every n, σ and s.** This is a finite calculation about permutation TPMs. The minimum cut severs one wire, and one wire carries one bit. It holds whether or not anything is conscious.
- **The state after t ticks is a relabelling of the original.** This is because σ^t commutes with σ. It is pure combinatorics.
- **The state changes at every tick if it is non-uniform.** This is pure dynamics, as the author concedes.

The hypothesis then enters through one application at index i and one at index j:
- "Φ > 0 → conscious" gives item 1.
- "quantity = Φ" renames log 2 as an amount of experience.
- "CausalIso → same quality" gives item 3 directly. That clause was written into the hypothesis as a modelling choice, so "quality is constant" is a special case of the assumed relabelling invariance.

The `needs` theorem shows only that the phenomenal fields are free without the hypothesis. Any statement mentioning `conscious` would pass that test. It does not show that the wild claim does any real work.

The striking "log 2 at any size" also depends on the simplified Φ: deterministic copies, a system-level minimum over cuts, and no Φ-structure. In IIT 4.0, the amount of experience is the Φ of the whole cause-effect structure, not the system-level φ_s. So "a million-element loop has as much experience as one element" does not carry over to the actual theory from this proof.

**NOVELTY.** The central calculation is already published, by the IIT authors themselves.
- **IIT 4.0 (Albantakis et al.), https://ar5iv.labs.arxiv.org/html/2212.14787 (arXiv 2212.14787), Fig. 6C.** It analyses a directed cycle of six units, each copying the one before with some indeterminism, and finds φ_s = 1.74 ibits. It says that "increasing the number of units that constitute the directed cycle would not change the amount of φs". That is the size-independence headline. The log 2 here is the value for this file's noiseless, simplified version.
- **Griffith, "A Principled Infotheoretic φ-like Measure", https://ar5iv.labs.arxiv.org/html/1401.0978.** Its SHIFT network is the same object: "the state of every node is shifted one-step clockwise, nothing more". Min, max and mean φ are all 2.000, so φ does not depend on the circulating pattern. This uses an older φ, hence the different value.
- **Hanson & Walker, https://arxiv.org/abs/1908.09621.** Related background on relabelling: they argue that theories of consciousness should be invariant under isomorphisms. Their isomorphism is a permutation of state labels, not the element relabelling used here.

I did not find the exact corollary "the quality of a rotating copy loop is the same at every tick" stated anywhere. It is a one-line consequence of the cycle's rotational symmetry plus the assumed invariance, so it does not rescue novelty.

**Searches.** I ran six, covering:
- rings of copy gates and constant Φ
- IIT 4.0 φ_s for directed cycles and self-loops
- isomorphic cause-effect structures across different states
- static experience under a changing state
- shift registers and cycles of COPY gates
- Hanson–Walker isomorphism

**Limits.** I read the papers through a fetch tool that extracts passages, so check the quotes before citing them. I could not open the paper on temporal experience in IIT (https://www.cell.com/iscience/fulltext/S2589-0042(25)01695-5, HTTP 403). It may bear on the "passage of time" gloss.

**Verdict:** not worth keeping. It is a correct calculation of a known example, with the phenomenal vocabulary attached by instantiating the hypothesis.
