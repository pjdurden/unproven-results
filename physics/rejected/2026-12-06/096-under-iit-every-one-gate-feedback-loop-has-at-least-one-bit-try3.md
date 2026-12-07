# Under IIT, every one-gate feedback loop has at least one bit of experience

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-06
- Status: REJECTED
- Lean: [096-under-iit-every-one-gate-feedback-loop-has-at-least-one-bit-try3.lean](096-under-iit-every-one-gate-feedback-loop-has-at-least-one-bit-try3.lean)

## Result
Take a single binary element whose next state is a deterministic function of its own current state. It can either copy itself (a latch) or invert itself (an oscillating NOT gate). It can be ON or OFF. This gives four systems. In any world where IIT holds, each of these four systems has experience, and the quantity of that experience is at least log 2, which is one bit measured in nats. So a one-gate memory cell or a one-gate ring oscillator is not just "possibly" conscious under IIT. It is conscious with at least a fixed minimum amount, and that minimum is the same for all four systems.

## How it follows from the hypothesis
1. The TPM of a one-element system reduces to a single factor: `tpmOf q x y = if y 0 then q 0 x else 1 - q 0 x`.
2. The only admissible cut in a one-element system severs the self-loop. It replaces the mechanism by its average over the element's own input: `cutMech q univ 0 x = (∑ z, q 0 z) / 2`.
3. For both the copy gate and the NOT gate, the mechanism is 1 on exactly one input and 0 on the other. Its sum is therefore 1, so the cut mechanism is the constant 1/2. Every cut transition probability is then 1/2, so the cut cause repertoire and the cut effect repertoire are both 1/2 at every state.
4. The intact dynamics is deterministic and bijective, so the backward sum of transition probabilities into the current state is 1. Take the target state: the state itself for the copy gate, its negation for the NOT gate. The intact cause repertoire is 1 at the target state, and so is the intact effect repertoire. This is checked in all four cases (copy or invert, ON or OFF).
5. At that state the intrinsic difference is at least 1 · log(1/(1/2)) = log 2. This holds on both the cause side and the effect side, so the single cut loses at least log 2. Since that cut is the only admissible one, Φ ≥ log 2 > 0.
6. Because Φ > 0, the hypothesis applies to any system in the world that is one of these loops. It gives experience, and it gives quantity = Φ ≥ log 2.

## Why the hypothesis is needed
Nothing in a `World` ties the phenomenal facts to Φ. The world `wZombie` contains only ON copy loops, which have Φ ≥ log 2, but none of them has experience and every quantity is 0. In that world the Result fails. The conclusion therefore comes entirely from IIT's wild claim that integrated causal structure, even in a single self-looping gate, *is* experience.

```lean
open Classical

/-- Mechanism of a one-element loop: copy its own state (`b = false`)
or invert it (`b = true`). -/
def loopMech (b : Bool) (_i : Fin 1) (x : St 1) : ℝ := if x 0 = b then 0 else 1

def loopState (s : Bool) : St 1 := fun _ => s

lemma loopMech_nonneg (b : Bool) (i : Fin 1) (x : St 1) : 0 ≤ loopMech b i x := by
  unfold loopMech; split_ifs <;> norm_num

lemma loopMech_le_one (b : Bool) (i : Fin 1) (x : St 1) : loopMech b i x ≤ 1 := by
  unfold loopMech; split_ifs <;> norm_num

lemma tpm1 (q : Fin 1 → St 1 → ℝ) (x y : St 1) :
    tpmOf q x y = if y 0 then q 0 x else 1 - q 0 x := by
  first
  | (unfold tpmOf; rw [Fin.prod_univ_one]; done)
  | (unfold tpmOf; rw [Fin.prod_univ_one]; rfl)
  | (simp [tpmOf])

lemma loop_tpm_sum (b s : Bool) :
    ∑ a : St 1, tpmOf (loopMech b) a (loopState s) = 1 := by
  rw [sum_St1]
  simp only [tpm1]
  cases b <;> cases s <;> norm_num [loopMech, loopState]

lemma loop_reach (b s : Bool) : 0 < ∑ a : St 1, tpmOf (loopMech b) a (loopState s) := by
  rw [loop_tpm_sum]; norm_num

/-- A one-gate feedback loop: a latch (`b = false`) or a NOT-gate oscillator
(`b = true`), currently in state `s`. -/
abbrev loopSys (b s : Bool) : PhysSystem :=
  { n := 1
    mech := loopMech b
    mech_nonneg := loopMech_nonneg b
    mech_le_one := loopMech_le_one b
    state := loopState s
    reachable := loop_reach b s }

/-- Every system that is a one-gate feedback loop (copy or invert, ON or OFF)
has experience, of quantity at least one bit (log 2 nats). -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, (∃ b s : Bool, w.sys i = loopSys b s) →
    w.conscious i ∧ Real.log 2 ≤ w.quantity i
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The title says "every one-gate feedback loop has at least one bit of experience." `Result` covers only four systems: a deterministic copy gate or a deterministic NOT gate, each ON or OFF. A stochastic or noisy one-gate loop is still a one-gate feedback loop. Its cut loss can be well below log 2, and `Result` says nothing about it. So the headline claims more than the theorem. The body text is accurate, but the headline is what would be kept. There is also a smaller problem: the "Why the hypothesis is needed" section cites `wZombie`, which is not defined anywhere. The file's counter-world is `wNo`, so the English points to something that doesn't exist.
- **FROM_WILD.** `Result` is just the hypothesis applied to four specific systems. All the real work is calculation inside the toy model: Φ(loopSys b s) ≥ log 2 because the only allowed cut turns a deterministic bijection into a fair coin. That step is ordinary arithmetic on the modelling definitions, with nothing from IIT in it. After that, the hypothesis is used exactly once, by direct instantiation: Φ > 0 gives conscious and quantity = Φ. Nothing about IIT's actual claim shapes the result. Swap `Hypothesis` for any rule of the form "Φ > 0 implies P" and the theorem goes through the same way. Also, "≥ log 2" is a property of this hand-made Φ (a minimum of cause and effect losses, a single cut, a max-type intrinsic difference). It is not IIT 4.0's official φ_s, so the "one bit" figure says little about IIT itself. This is the hypothesis's own selling point ("simple circuits are slightly conscious") repeated for a concrete circuit.
- **NOVELTY.** It is long established that IIT gives minimal but nonzero consciousness to tiny systems like a photodiode or a simple feedback element. That is Tononi's photodiode example, it is the basis of Aaronson's and Cerullo's critiques, and it is already in the hypothesis's "why wild" line. My search found no paper that computes a log 2 bound for this exact toy definition. But that number belongs to the toy definitions and adds nothing at the level of physics or philosophy. Searched: "integrated information theory single element self-loop phi minimal consciousness simple feedback circuit photodiode".
- **Verdict:** not worth keeping. It is a special case of the hypothesis plus a toy-model calculation, and the headline overclaims.

Sources:
- [IEP: Integrated Information Theory of Consciousness](https://iep.utm.edu/int-info)
- [Wikipedia: Integrated information theory](https://Www.wikipedia.org/wiki/Integrated_Information_Theory)
- [Cerullo, The Problem with Phi (PMC4574706)](https://pmc.ncbi.nlm.nih.gov/articles/PMC4574706)
- [Balduzzi & Tononi, Integrated Information in Discrete Dynamical Systems (PMC2386970)](https://www.ncbi.nlm.nih.gov/pmc/articles/PMC2386970/)
- [Cerullo, philarchive](https://philarchive.org/archive/CERTPW)
