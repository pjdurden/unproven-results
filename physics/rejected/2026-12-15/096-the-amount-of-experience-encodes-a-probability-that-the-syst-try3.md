# The amount of experience encodes a probability that the system's entire behaviour cannot reveal

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-15
- Status: REJECTED
- Lean: [096-the-amount-of-experience-encodes-a-probability-that-the-syst-try3.lean](096-the-amount-of-experience-encodes-a-probability-that-the-syst-try3.lean)

## Result

Take a one-element latch. If it is ON, it stays ON with certainty. If it were OFF, it would switch ON with probability q, where 0 ≤ q < 1. The latch is currently ON, so it stays ON forever. The OFF case never occurs, and q describes only something that never happens.

In every world satisfying the hypothesis:

1. **Feeling reveals the unrealised.** Every such latch is conscious. There is also a single decoding rule G that recovers q exactly from the amount of experience alone.
2. **Behaviour does not.** Two latches with different values p < q have identical lives: every possible history, of every length, has the same probability for both. Yet the latch with the smaller value has strictly more experience.
3. **No behavioural measure of experience exists.** No rule E that takes a system's complete life as input gives the correct amount of experience for both latches.

So two systems can do exactly the same thing forever, with certainty, and still differ in how much they experience. The difference is fixed by what each would have done in a situation that never arises.

Scope: Φ is the simplified system-level Φ of the frozen file. A "life" is the full probability law of the state history, starting from the current state. Dependence of integrated information on counterfactuals is a familiar theme in discussions of the theory. What is proved here is the exact decoding from amount of experience, set against the impossibility of decoding from behaviour.

## How it follows from the hypothesis

1. **One cut.** A one-element system has a single admissible cut, the one severing its self-loop. So Φ equals the loss for that cut (`bigPhi_single`).
2. **Effect side.** The intact latch stays ON with probability 1, and the cut one is ON with probability (1+q)/2. The loss is log(2/(1+q)) (`effect_latch`).
3. **Cause side.** Given ON now, the past was ON with probability 1/(1+q) and OFF with probability q/(1+q). After the cut both are 1/2. The OFF term is never positive, so the loss is log(2/(1+q))/(1+q) (`cause_latch`).
4. **The value of Φ.** The cause loss is the smaller one, so Φ = log(2/(1+q))/(1+q), which is positive for q < 1 (`bigPhi_latch`, `felt_pos`).
5. **The hypothesis enters.** Since Φ > 0, the latch is conscious and its amount of experience equals this number (`latch_facts`). Without this step nothing connects experience to q.
6. **Decoding.** The function in step 4 is strictly decreasing in q, hence injective, so it has an inverse on its range. That inverse is G (`felt_anti`, `felt_inj`, `decode_felt`).
7. **Identical lives.** By induction on the length of the history, any history that leaves ON has probability 0, and the one that stays ON has probability 1, whatever q is (`path_same`, `life_same`).
8. **Contradiction for behavioural measures.** A rule E gives equal outputs on equal lives, but by steps 5 and 6 the amounts of experience differ (`main`).

## Why the hypothesis is needed

The physics alone says that the two latches behave identically. It says nothing about what they experience. `needs` gives a world containing the latches q = 0 and q = 1/2 in which neither has any experience and both amounts are 0. There the amounts are equal, so the strict ordering fails and so does `Result`. The identity between amount of experience and Φ is what carries the unrealised probability into experience.

```lean
open Classical

/-- The latch: if ON it stays ON for certain; if it were OFF it would switch ON with
probability `q`. -/
def latchMech (q : ℝ) (_i : Fin 1) (x : St 1) : ℝ := if x 0 = true then 1 else q

lemma latch_nonneg {q : ℝ} (h0 : 0 ≤ q) (i : Fin 1) (x : St 1) :
    0 ≤ latchMech q i x := by
  unfold latchMech
  split_ifs
  · exact zero_le_one
  · exact h0

lemma latch_le_one {q : ℝ} (h1 : q ≤ 1) (i : Fin 1) (x : St 1) :
    latchMech q i x ≤ 1 := by
  unfold latchMech
  split_ifs
  · exact le_refl _
  · exact h1

lemma latch_sum (q : ℝ) : ∑ z : St 1, latchMech q 0 z = 1 + q := by
  rw [sum_St1]
  simp [latchMech]

lemma latch_reach {q : ℝ} (h0 : 0 ≤ q) :
    0 < ∑ a : St 1, tpmOf (latchMech q) a slState := by
  simp only [tpm_sl, latch_sum]
  linarith

/-- The latch as a physical system, currently ON. -/
abbrev latch (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) : PhysSystem :=
  { n := 1
    mech := latchMech q
    mech_nonneg := latch_nonneg h0
    mech_le_one := latch_le_one h1
    state := slState
    reachable := latch_reach h0 }

/-- `S` is a latch, currently ON, whose unrealised switching probability is `q < 1`. -/
def IsLatch (S : PhysSystem) (q : ℝ) : Prop :=
  ∃ (h0 : 0 ≤ q) (h1 : q < 1), S = latch q h0 h1.le

/-- The complete life of a system: the probability that, starting from its current state,
its states at times `0, ..., T` are those listed by the history `h`
(`h k i` is the value of element `i` at time `k`). -/
def life (S : PhysSystem) (T : ℕ) (h : ℕ → ℕ → Bool) : ℝ :=
  if (fun i : Fin S.n => h 0 (i : ℕ)) = S.state then
    ∏ k ∈ Finset.range T,
      tpmOf S.mech (fun i : Fin S.n => h k (i : ℕ)) (fun i : Fin S.n => h (k + 1) (i : ℕ))
  else 0

/-- The amount of experience of a latch determines its unrealised probability through one
fixed rule `G`. Yet latches with different such probabilities have identical lives and
different amounts of experience, so no rule `E` reading lives gives the amount. -/
def Result (w : World) : Prop :=
  (∃ G : ℝ → ℝ, ∀ (i : ℕ) (q : ℝ), IsLatch (w.sys i) q →
      w.conscious i ∧ G (w.quantity i) = q) ∧
  (∀ (i j : ℕ) (p q : ℝ), IsLatch (w.sys i) p → IsLatch (w.sys j) q → p < q →
      w.quantity j < w.quantity i ∧
      life (w.sys i) = life (w.sys j) ∧
      ∀ E : (ℕ → (ℕ → ℕ → Bool) → ℝ) → ℝ,
        ¬ (E (life (w.sys i)) = w.quantity i ∧ E (life (w.sys j)) = w.quantity j))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN

NOTES:

**Recommendation:** do not keep.

**MATCH**
- Each numbered claim corresponds to a clause of `Result`: consciousness plus decoding by G, equal `life` functions with strictly ordered quantities, and no E that is correct on both latches.
- The scope note discloses the simplified Φ and defines a "life" as the forward law from the current state. That definition carries the headline phrase "entire behaviour".
- Three caveats, none enough to flip the verdict:
  - G is chosen per world, because the ∃ G sits inside `Result w`. "A single decoding rule" must be read that way. The proof's G happens to be universal.
  - Clause 2 is vacuous in worlds that do not contain two different latches.
  - "A situation that never arises" holds only going forward. By the write-up's own step 4, Φ is set by the cause side. There, q enters through the probability q/(1+q) that the latch was OFF one step earlier and switched ON. So the number that fixes the experience is about a possible past, which `life` leaves out by starting at the current state. The gloss oversells this.

**FROM_WILD**
- The hypothesis is used once, as the substitution `quantity i = bigPhi (sys i)` (plus Φ > 0 → conscious). The rest is a calculation about the file's own definition of Φ.
- Without the word "experience", the theorem says that log(2/(1+q))/(1+q) is strictly decreasing in q, while the ON-forever trajectory law does not depend on q. Both are hypothesis-free mathematics.
- The "no rule E" clause adds nothing. It only says that a function cannot give two different values on equal inputs.
- Φ is defined from the whole transition matrix, including rows for states not visited. That it can vary with an unvisited row is built into the modelling. The latch is a one-element instance of this.
- The `needs` countermodel only sets `quantity` to 0. It shows that the renaming step is needed, not that the wild claim does any substantive work.

**NOVELTY**
- I did not find this exact q-latch, its formula or the decoding map G. The substantive claim is known: under IIT, experience depends on unrealised counterfactuals even when actual activity is the same.
- **Inactive vs. inactivated neurons.** Tononi and Koch say that pharmacologically inactivated neurons would cease to contribute to consciousness "even though their actual state is the same", because they lack a cause-effect repertoire. This is the same point: same actual state, different counterfactuals, different experience. https://arxiv.org/pdf/1405.7089 ; also in IIT 4.0: https://arxiv.org/pdf/2212.14787
- **Silent-neuron paper.** "Does integrated information theory make testable predictions about the role of silent neurons in consciousness?" discusses the prediction that disabling already-inactive neurons can change experience. https://pubmed.ncbi.nlm.nih.gov/36267225/
- **Counterfactual critique.** The PsyArXiv preprint "Does Integrated Information Theory (IIT) make experimental predictions about consciousness?" argues that IIT's predictions depend on counterfactual possibilities that cannot affect what actually happens. It cites Bartlett (2022) on the same dependence. https://osf.io/download/gauqm/
- **Unfolding argument (Doerig et al. 2019).** Systems with the same input-output behaviour can have different Φ, so behaviour does not fix Φ. Kleiner and Hoel generalise this. https://pmc.ncbi.nlm.nih.gov/articles/PMC8339439
- **One-unit calculation.** A 2025 paper already gives a closed-form φs for a single self-connected binary unit as a function of its transition probability: min{p·log(2p), −log p}. It uses a symmetric one-parameter unit, not this latch. https://arxiv.org/html/2510.03881v1

**Searches run:** IIT and unrealised counterfactuals; unfolding argument and substitution; single self-loop Φ against transition probability; Maudlin's Olympia and IIT; inactive vs. inactivated neurons; same actual states with different counterfactual probabilities.

**Limits of the check:** I opened only the one-unit paper (2510.03881). The PubMed page and the PsyArXiv PDF did not load, so those two, and the other sources, are cited from search-result summaries.
