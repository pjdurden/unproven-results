# Under proton decay, every conserved charge is matched by a lighter state with different baryon number

- Hypothesis: #67 Protons decay ([file](../../hypotheses/067-protons-decay.md), [Lean](../../formal/H067.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [067-under-proton-decay-every-conserved-charge-is-matched-by-a-li-try2.lean](067-under-proton-decay-every-conserved-charge-is-matched-by-a-li-try2.lean)

## Result
Take any additive quantum number X that every decay in the world conserves. Then there is a state F with these properties:
- F has at least two particles.
- Each particle in F is strictly lighter than the proton, and so is F's total mass.
- F has total electric charge +1.
- F has the same total X as the proton.
- F's total baryon number is not 1.

So whatever conserved charges a world has, they cannot keep the proton stable. A lighter state carries the same value of every one of them, and it differs from the proton only in baryon number. One consequence is that baryon number cannot be rebuilt from the world's conserved charges. In particular it is not itself conserved, and adding a multiple of electric charge to it does not make it conserved either.

## How it follows from the hypothesis
1. The second part of the hypothesis gives a channel F with a positive proton rate whose total baryon number differs from the proton's, which is 1.
2. The rate is positive, so the two-body assumption gives F at least two particles, and the kinematic assumption makes F's total mass smaller than the proton's.
3. To show each particle b in F is lighter than the proton, write F as b plus a remainder t. Masses are nonnegative, so t's total mass is at least 0. That means b's mass is at most F's total mass, which is below the proton's.
4. Charge conservation on this channel makes F's total charge equal the proton's charge, which is 1.
5. X is conserved by every decay with positive rate, so it is conserved on this channel. That makes F's total X equal X(proton).
6. Step 1 says F's total baryon number is not 1.

## Why the hypothesis is needed
Take the example world with rate 0, where nothing decays. Every additive quantity is then trivially conserved, baryon number included. Set X to baryon number. The Result would give a state F whose baryon total equals the proton's, which is 1, and also is not 1. That is a contradiction, so the Result fails in this world. What makes the Result true is baryon-number violation in an open proton channel. Charge and energy conservation alone would not do it.

```lean
/-- An additive quantum number `X` is conserved if every decay with positive rate preserves it. -/
def Conserved (w : World) (X : Fin w.n → ℚ) : Prop :=
  ∀ a F, 0 < w.rate a F → (F.map X).sum = X a

/-- For every conserved additive quantum number `X`, some state of at least two particles,
each lighter than the proton, with total mass below the proton mass, total charge `+1`
and the same `X` as the proton, has total baryon number different from `1`. -/
def Result (w : World) : Prop :=
  ∀ X : Fin w.n → ℚ, Conserved w X →
    ∃ F : Multiset (Fin w.n),
      2 ≤ Multiset.card F ∧
      (F.map w.mass).sum < w.mass w.proton ∧
      (∀ b ∈ F, w.mass b < w.mass w.proton) ∧
      (F.map w.charge).sum = 1 ∧
      (F.map X).sum = X w.proton ∧
      (F.map w.baryon).sum ≠ 1
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
**MATCH problems.**
- **Quantifier swap.** The Lean Result says ∀X conserved, ∃F, so F may depend on X. The English says "a lighter state carries the same value of every one of them", which is ∃F ∀X. That is a stronger claim. The proof happens to produce one F for every X, but Result doesn't state that.
- **"Differs from the proton only in baryon number."** This is not in Result. F also differs in mass, particle count and any quantity that isn't conserved.
- **"They cannot keep the proton stable."** This is a dynamical claim, and nothing in Result is about survival or stability.
- **The corollaries hold but are extra.** "B is not a rational linear combination of conserved charges" and "B + kQ is not conserved" do follow from Result, because conserved X is closed under linear combinations and charge_cons makes Q conserved. They are still interpretation on top of the statement.
- **Title.** "Every conserved charge is matched by a lighter state" also suggests a per-charge pairing that isn't there.

**FROM_WILD problems.**
- **Result restates the baryon-violation conjunct.** The witness F is just the channel that the hypothesis's second conjunct provides. The other properties come from modelling axioms:
  - card ≥ 2 from two_body.
  - Mass below the proton's from kinematic.
  - Each particle lighter than the proton from kinematic plus mass_nonneg.
  - Charge +1 from charge_cons plus proton_charge.
  - Same X from the definition of Conserved.
- **The "every proton decays" conjunct is never used.** Survival → 0 plays no role, so the "wild" consequence (all matter is temporary) contributes nothing.
- **Result is essentially equivalent to the hypothesis's second conjunct.** Put X = baryon in Result and you get "baryon number is not conserved by the open decays". The converse direction is just the axioms. So Result says "an open decay channel violates B", which is the hypothesis's second conjunct reworded with axiom-supplied properties added.
- **The "why the hypothesis is needed" check only shows non-vacuity.** The rate-0 example proves Result isn't a tautology. It doesn't show any substantive use of the wild part.

**Novelty.**
- **Textbook physics.** Proton decay needs B violation, and the proton is stable under B conservation because it is the lightest baryon. Decay modes such as p → e⁺π⁰ conserve charge, energy and B−L but change B. Also standard is the point that B is not a combination of the exactly conserved charges in GUTs: B−L survives in SU(5), but B alone does not.
- **Search.** I ran one search: "proton decay baryon number violation conserved quantum numbers B-L lighter final state selection rules". It returned standard reviews covering these points: B as the selection rule for proton stability ([arXiv:2602.09097](https://www.arxiv.org/pdf/2602.09097)), the B−L-conserving vs B−L-violating classes of decay modes ([arXiv:2507.16605](https://arxiv.org/pdf/2507.16605)), and the fact that dimension-6 B-violating operators conserve B−L ([arXiv:1804.05863](https://arxiv.org/pdf/1804.05863)).

**Verdict.** Don't keep it. The Result is the baryon-violation assumption repackaged, the decay conjunct is unused, and the English overclaims through the ∃/∀ swap and the "only in baryon number" wording.

Sources:
- https://www.arxiv.org/pdf/2602.09097
- https://arxiv.org/pdf/2507.16605
- https://arxiv.org/pdf/1804.05863
- https://arxiv.org/abs/2010.16098
