# Under IIT, a two-wire swap oscillator has experience at both of its ticks, and the experience is the same at both

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-03
- Status: REJECTED
- Lean: [096-under-iit-a-two-wire-swap-oscillator-has-experience-at-both-try2.lean](096-under-iit-a-two-wire-swap-oscillator-has-experience-at-both-try2.lean)

## Result
Take two binary elements wired crosswise, so each one copies the other on the next step. Started in state (ON, OFF), this circuit is deterministic and flips to (OFF, ON) on the next tick, then back again. An outside observer can always tell the two ticks apart: the bit sits on a different wire each time.

In every world that satisfies the hypothesis:

* the oscillator in state (ON, OFF) has experience,
* the oscillator in state (OFF, ON) has experience,
* each has at least one bit (log 2 nats) of experience, and
* the two experiences have the same quality.

So under IIT this circuit flips its physical state on every tick, yet its experience can never register the flip.

Unlike the rejected one-element example, this system has two elements. Φ is computed from real bipartition cuts, so the special `n = 1` self-loop convention plays no role. The quality clause uses a non-identity relabelling, the wire swap, between two systems that are physically different: they are in different current states.

## How it follows from the hypothesis
1. **The model.** Element `i` copies element `swap i`. The two states are `sA = (ON, OFF)` and `sB = (OFF, ON)`. Each state is reachable from the other with probability 1 (`tick`), so `oscA` and `oscB` are valid systems.
2. **The sum lemma.** `sum_St2` expands any sum over the 4 global states. `M_cases` shows that the only admissible cuts are `M = {0}` and `M = {1}`.
3. **The cut mechanisms.** In a cut, the target element (the one not in `M`) has its only input replaced by noise, so its firing probability becomes exactly 1/2 for every input (`cut0_tgt`, `cut1_tgt`). The source element is left unchanged (`cut0_src`, `cut1_src`).
4. **The repertoires.**
   * Intact system: for both systems the cause and effect repertoires give probability 1 to the true past/future state (`cA`, `eA`, `cB`, `eB`).
   * Under each of the two cuts, they give exactly 1/2 to that same state (`cA0`, `eA0`, `cA1`, `eA1`, `cB0`, `eB0`, `cB1`, `eB1`). For the cause side this needs the full normalising sum over the 4 prior states.
5. **Loss per cut.** `log2_le_idiff` says that P = 1 and Q = 1/2 at one state forces an intrinsic difference of at least log 2. With `phiCut_ge`, each cut of each system therefore loses at least log 2.
6. **Φ.** Taking the infimum over the two admissible cuts gives Φ(oscA) ≥ log 2 and Φ(oscB) ≥ log 2, so both are positive.
7. **Isomorphism.** The wire swap `Equiv.swap 0 1` maps the mechanism to itself and maps `sA` to `sB`. So `CausalIso oscA oscB` holds through a non-identity relabelling (`iso_AB`).
8. **Applying the hypothesis.** Use it at `i`: experience, quantity = Φ ≥ log 2, and, via step 7, quality j = quality i. Use it at `j`: experience, and quantity ≥ log 2.

## Why the hypothesis is needed
`wSplit` puts `oscA` at index 0 and `oscB` at index 1. Both are marked as having experience, each with quantity log 2, but their qualities differ (0 versus 1). Every physical fact and every "how much" fact is satisfied. Only the claim that quality is fixed by intrinsic causal structure fails. So Result fails in this world: the physics alone cannot tie the two ticks' experiences together. That tie comes from the wild claim that experience is the causal structure itself, so a relabelling that turns one tick into the other cannot change what it is like.

```lean
/-- Two binary elements wired crosswise: element `i` copies the other element. -/
def swMech (i : Fin 2) (x : St 2) : ℝ :=
  if x (Equiv.swap (0 : Fin 2) 1 i) then 1 else 0

/-- One tick of the oscillator: element 0 ON, element 1 OFF. -/
def sA : St 2 := ![true, false]

/-- The next tick: element 0 OFF, element 1 ON. -/
def sB : St 2 := ![false, true]

lemma swMech_nonneg (i : Fin 2) (x : St 2) : 0 ≤ swMech i x := by
  unfold swMech; split_ifs <;> norm_num

lemma swMech_le_one (i : Fin 2) (x : St 2) : swMech i x ≤ 1 := by
  unfold swMech; split_ifs <;> norm_num

lemma sum_St2 (f : St 2 → ℝ) :
    ∑ z : St 2, f z =
      f ![true, true] + f ![true, false] + f ![false, true] + f ![false, false] := by
  have huniv : (Finset.univ : Finset (St 2)) =
      {![true, true], ![true, false], ![false, true], ![false, false]} := by
    first
    | (ext z
       simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
       have hz : z = ![z 0, z 1] := by
         funext k
         fin_cases k <;> first | rfl | simp
       rw [hz]
       cases h0 : z 0 <;> cases h1 : z 1 <;> simp)
    | decide
  rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  all_goals first
    | (ring; done)
    | decide
    | (simp; done)
    | (simp [funext_iff, Fin.forall_fin_two]; done)

lemma oscA_reach : 0 < ∑ a : St 2, tpmOf swMech a sA := by
  simp only [tpmOf, Fin.prod_univ_two, sum_St2]
  norm_num [swMech, sA]

lemma oscB_reach : 0 < ∑ a : St 2, tpmOf swMech a sB := by
  simp only [tpmOf, Fin.prod_univ_two, sum_St2]
  norm_num [swMech, sB]

/-- The crossed oscillator at the tick where element 0 holds the bit. -/
abbrev oscA : PhysSystem :=
  { n := 2
    mech := swMech
    mech_nonneg := swMech_nonneg
    mech_le_one := swMech_le_one
    state := sA
    reachable := oscA_reach }

/-- The same oscillator one tick later, where element 1 holds the bit. -/
abbrev oscB : PhysSystem :=
  { n := 2
    mech := swMech
    mech_nonneg := swMech_nonneg
    mech_le_one := swMech_le_one
    state := sB
    reachable := oscB_reach }

/-- At both ticks the oscillator has experience, at least one bit of it each time,
and the two experiences have the same quality. -/
def Result (w : World) : Prop :=
  ∀ i j : ℕ, w.sys i = oscA → w.sys j = oscB →
    w.conscious i ∧ w.conscious j ∧
    Real.log 2 ≤ w.quantity i ∧ Real.log 2 ≤ w.quantity j ∧
    w.quality i = w.quality j
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: NOT FOUND

NOTES:

**Match.** The four bullet points in the English match `Result` exactly: oscA and oscB are both conscious, each has quantity ≥ log 2, and quality i = quality j. The summary sentence goes further. It says the circuit "flips its physical state on every tick, yet its experience can never register the flip." `Result` doesn't say that. It only says the experiences at two different ticks map to the same point in a quality space that has no structure. "Registering a flip" would require experience across time, and neither the model nor the result has that. The headline "the experience is the same at both" also suggests the experiences are identical. The formal claim is only that the quality labels are equal. That rhetorical overreach is why I answered NO.

**From the wild part.** Two parts of the result do separate work, and neither rests on the wild claim in a meaningful way:
- **Φ ≥ log 2 for both states.** This is plain arithmetic about the model: an intact repertoire of 1 against a cut repertoire of 1/2, minimised over two cuts. The hypothesis is only used to copy Φ into `quantity`. That is direct instantiation.
- **Equal quality.** The formaliser wrote "causally isomorphic systems have the same quality" into `Hypothesis` as an explicit clause. Here `CausalIso` includes the current state, so the result just applies that clause to one pair that is isomorphic under the wire swap. Showing that `swap` maps `swMech` to itself and sA to sB is a symmetry check on the model, not a consequence of "consciousness is integrated information."

So `Result` is a special case of the clause that was added to the hypothesis. The `wSplit` countermodel only shows that the clause is independent of the physics, which is true by construction because quality is a free field.

The physical framing is also weak. oscA and oscB are one deterministic system at two different times. Under the swap they are the same system with the labels exchanged, so equal quality is what any account that ignores labels would predict. Nothing about it is surprising. IIT's cause-effect structure is defined only up to relabelling, so this is close to built in.

The model also has a problem. A two-node COPY/swap loop is the kind of system IIT 4.0 discusses as having degenerate, replay-like cause-effect power. The simplified Φ used here (a system-level intrinsic-difference maximum, no mechanism-level structure, no exclusion over candidate systems) may not match what IIT would actually assign. That isn't fatal, but it weakens any claim about what "IIT" says.

**Novelty.** I did one search: "integrated information theory two-node COPY loop oscillator Φ isomorphic states same quale experience relabeling". It found no prior statement of this exact oscillator example. Related work exists. Hanson & Walker (2019) argue that relabelling can turn a Φ>0 system into a Φ=0 "isomorphic zombie" and that Φ depends on arbitrary labelling choices. Balduzzi & Tononi (2008) and Tononi & Marshall (2025) discuss COPY/replay systems as having low or degenerate intrinsic information. The specific result looks unpublished, but it's a trivial corollary, so that doesn't make it worth much.

**Verdict:** not worth keeping. It instantiates a clause the formaliser added, it says nothing new about IIT, and the English overstates it.

Sources:
- [Hanson & Walker, Integrated Information Theory and Isomorphic Feed-Forward Philosophical Zombies (arXiv 1908.09621)](https://arxiv.org/abs/1908.09621v2)
- [Same paper, PMC version](https://www.ncbi.nlm.nih.gov/pmc/articles/PMC7514377/)
- [Tononi & Marshall, arXiv 2510.03881](https://arxiv.org/html/2510.03881v1)
- [Balduzzi & Tononi 2008, Integrated Information in Discrete Dynamical Systems](https://www.ncbi.nlm.nih.gov/pmc/articles/PMC2386970/)
- [IIT 4.0 (arXiv 2212.14787)](https://arxiv.org/pdf/2212.14787v1)
- [Wikipedia: Integrated information theory](https://en.wikipedia.org/wiki/Integrated_information_theory)
