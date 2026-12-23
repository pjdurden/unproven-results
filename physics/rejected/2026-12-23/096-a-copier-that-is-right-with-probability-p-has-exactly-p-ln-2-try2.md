# A copier that is right with probability p has exactly p·ln(2p) nats of experience, so experience rises strictly with reliability

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [096-a-copier-that-is-right-with-probability-p-has-exactly-p-ln-2-try2.lean](096-a-copier-that-is-right-with-probability-p-has-exactly-p-ln-2-try2.lean)

## Result
Take a single binary element whose next state copies its current state with fidelity p, where 1/2 < p ≤ 1. That is, it is ON next with probability p if it is ON now, and with probability 1 − p if it is OFF now. The element is currently ON.

In every world that satisfies the hypothesis:
1. Every such copier has experience, and its quantity is exactly p·ln(2p) nats.
2. Between two such copiers, the more reliable one has strictly more experience. If 1/2 < p < q ≤ 1, the p-copier's quantity is strictly smaller than the q-copier's.

So the hypothesis implies a graded dose-response law. Reliability of a single feedback loop turns smoothly into amount of experience. The perfect copier sits at the top with ln 2, and the amount falls toward zero as the copier approaches a fair coin.

## How it follows from the hypothesis
1. Repertoires. With state ON, the intact cause repertoire is (p, 1 − p): the transition probabilities sum to 1, so no renormalisation is needed. The intact effect repertoire is also (p, 1 − p).
2. The cut. The only admissible cut severs the self-loop. That replaces the mechanism by its average over inputs, (p + (1 − p))/2 = 1/2. So both cut repertoires are uniform, (1/2, 1/2).
3. Intrinsic difference. On a one-bit state space, the supremum is the larger of the two pointwise terms: max(p·ln(2p), (1 − p)·ln(2(1 − p))).
4. Choosing the larger term. For p > 1/2 we have ln(2p) ≥ 0 and ln(2(1 − p)) ≤ 0. So the first term is nonnegative, the second is nonpositive, and the maximum is p·ln(2p). Cause and effect give the same value, so φ for the cut is p·ln(2p).
5. Exact Φ. There is exactly one admissible cut. So Φ is exactly p·ln(2p), shown as an upper and a lower bound on the infimum.
6. Positivity. Since 2p > 1, Φ > 0. The hypothesis then gives experience, with quantity = Φ = p·ln(2p).
7. Monotonicity. For 1/2 < p < q: p·ln(2p) < q·ln(2p) < q·ln(2q). This uses ln(2p) > 0 and the fact that ln is strictly increasing.

## Why the hypothesis is needed
Physics alone fixes Φ, but it says nothing about the phenomenal fields. Consider a world where every system is the perfect copier (p = 1) and nothing has experience. It is a legal World, and Result fails in it already at clause 1. Only the identity "quantity = Φ, and Φ > 0 implies experience" turns the computed causal number into a fact about experience. That same identity makes experience strictly ordered by reliability.

```lean
/-- A copier of fidelity `p`: ON next with probability `p` if ON now, `1 - p` if OFF now. -/
def cpMech (p : ℝ) (_i : Fin 1) (x : St 1) : ℝ := if x 0 then p else 1 - p

lemma cpMech_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (i : Fin 1) (x : St 1) :
    0 ≤ cpMech p i x := by
  unfold cpMech; split_ifs <;> linarith

lemma cpMech_le_one {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (i : Fin 1) (x : St 1) :
    cpMech p i x ≤ 1 := by
  unfold cpMech; split_ifs <;> linarith

lemma cp_T (p : ℝ) : cpMech p 0 (fun _ => true) = p := by
  first
  | (simp [cpMech]; done)
  | (unfold cpMech; exact if_pos rfl)

lemma cp_F (p : ℝ) : cpMech p 0 (fun _ => false) = 1 - p := by
  first
  | (simp [cpMech]; done)
  | (unfold cpMech; exact if_neg (by decide))

lemma sum_cp (p : ℝ) : ∑ z : St 1, cpMech p 0 z = 1 := by
  rw [sum_St1, cp_T, cp_F]; ring

lemma cp_reach (p : ℝ) : 0 < ∑ a : St 1, tpmOf (cpMech p) a slState := by
  simp only [tpm_sl, sum_cp]
  norm_num

/-- The fidelity-`p` copier, currently ON. -/
abbrev copSys (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : PhysSystem :=
  { n := 1
    mech := cpMech p
    mech_nonneg := cpMech_nonneg h0 h1
    mech_le_one := cpMech_le_one h0 h1
    state := slState
    reachable := cp_reach p }

/-- `S` is a fidelity-`p` copier that is currently ON. -/
def IsCopier (S : PhysSystem) (p : ℝ) : Prop :=
  ∃ (h0 : 0 ≤ p) (h1 : p ≤ 1), S = copSys p h0 h1

def Result (w : World) : Prop :=
  (∀ i : ℕ, ∀ p : ℝ, 1 / 2 < p → IsCopier (w.sys i) p →
      w.conscious i ∧ w.quantity i = p * Real.log (2 * p)) ∧
  (∀ i j : ℕ, ∀ p q : ℝ, 1 / 2 < p → p < q →
      IsCopier (w.sys i) p → IsCopier (w.sys j) q → w.quantity i < w.quantity j)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: NOT FOUND
NOTES:
- **MATCH:** The English matches Result. Clause 1 says every copier with p > 1/2 is conscious and has quantity exactly p·ln(2p). Clause 2 says the quantity strictly increases with p. The bound p ≤ 1 is built into `IsCopier`. Saying "the perfect copier sits at the top with ln 2" adds nothing that Result doesn't already imply. One small point: "nats of experience" only means something under this file's simplified system-level Φ. That Φ has one cut, an unnormalised max of P·log(P/Q), and none of the IIT 4.0 machinery (mechanism-level distinctions, normalised φ, exclusion over candidate systems). So "exactly p·ln(2p)" is exact for this toy definition, not for IIT's actual Φ.
- **FROM_WILD:** All the content is the Φ calculation, and that is pure modelling math. A one-element system has one admissible cut. The cut gives uniform repertoires, so Φ = max(p·ln 2p, (1−p)·ln 2(1−p)) = p·ln 2p. The hypothesis is then used once, as a plain instantiation: Φ > 0 gives "conscious", and quantity is set equal to Φ. Clause 2 is just the fact that p·ln(2p) increases on (1/2, 1], carried over through quantity = Φ. The "dose-response law" is the definition of Φ relabelled as experience. That makes Result a special case of the hypothesis, not a consequence of its wild part. The quality and causal-isomorphism clause is never used. The "why the hypothesis is needed" argument only shows that the phenomenal fields are free. It does not show any non-trivial use of the hypothesis.
- **Worth keeping:** No. It reads as a calculator exercise dressed up as a consequence of IIT. Also, real IIT treats a single unit with a self-loop as a degenerate case, so this quantity is an artefact of the simplified definition.
- **NOVELTY:** I did one standard search for a worked IIT Φ value for a one-element noisy self-copy system. It found the general IIT 4.0 framework (the intrinsic difference measure, informativeness × selectivity) but no published p·ln(2p) result. The formula has the same shape as the IIT 4.0 intrinsic information term (selectivity × log of informativeness), so it is trivially implied by that framework even though I didn't find it written out. Sources: [IIT 4.0, arXiv 2212.14787](https://arxiv.org/pdf/2212.14787), [PMC 10581496](https://pmc.ncbi.nlm.nih.gov/articles/10581496), [PubMed 37847724](https://www.pubmed.gov/37847724/), [IIT needs Attention, arXiv 2406.06143](https://arxiv.org/pdf/2406.06143), [arXiv 2510.03881](https://arxiv.org/html/2510.03881v1).
