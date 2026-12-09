# Under IIT, every deterministic one-bit feedback unit is conscious and has at least one bit of experience

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [096-under-iit-every-deterministic-one-bit-feedback-unit-is-consc-try1.lean](096-under-iit-every-deterministic-one-bit-feedback-unit-is-consc-try1.lean)

## Result
Take a system with one binary element whose next state is a non-constant deterministic function of its own current state. There are only two such rules: a latch, which keeps its value, and an inverter, which flips it. The element may currently be ON or OFF.

Under the hypothesis, every such system in a world has experience, and the quantity of that experience is at least log 2 nats (one bit).

This holds for both rules and both current states. It therefore covers every one-bit memory cell and every one-bit oscillator, not only the self-copying element checked in the hypothesis file.

## How it follows from the hypothesis
1. `bitMech f` is the mechanism. The element turns ON with probability 1 if `f(x)` is true and with probability 0 otherwise. Because `f true ≠ f false`, the mechanism's values over the two prior states sum to 1 (`sum_bit`).
2. The current state `cst b` is reachable, because the TPM entries into it sum to exactly 1 (`den`). This fills the `reachable` field, so `bitSys f hf b` is a valid physical system.
3. A one-element system has exactly one admissible cut, `M = univ`. It severs the self-loop, and the cut mechanism becomes the constant 1/2 (`cut_bit`).
4. Effect side: the intact repertoire gives the successor `f b` probability 1 (`E1b`). The cut repertoire gives it 1/2 (`E2b`).
5. Cause side: `f` is non-constant on Bool, so some predecessor `c` has `f c = b` (`pre_exists`). The intact cause repertoire gives `c` probability 1 (`num`, `den`, `C1b`), and the cut one gives it 1/2 (`C2b`).
6. When P(x) = 1 and Q(x) = 1/2, the intrinsic difference is at least 1 · log 2 (`key`). So the cause loss and the effect loss are each at least log 2, and φ for the cut is at least log 2 (`phiCut_bit`).
7. Since `univ` is the only admissible cut, Φ is at least log 2 (`bigPhi_bit`), and log 2 > 0.
8. The hypothesis now applies. Φ > 0 gives experience, and quantity = Φ gives quantity ≥ log 2 (`main`).

## Why the hypothesis is needed
The phenomenal facts in a World are free fields. In the world `wOff`, every system is the latch in state ON, but no system has experience and every quantity is 0. The physics is the same, yet the Result fails there (`needs`). Only the hypothesis ties experience and its quantity to Φ, so only the hypothesis forces these minimal feedback circuits to be conscious.

```lean
open Classical

/-- The constant global state of a one-element system. -/
def cst (b : Bool) : St 1 := fun _ => b

lemma cst_apply (b : Bool) (i : Fin 1) : cst b i = b := rfl

/-- A deterministic one-bit mechanism: next state is `f` of the current state. -/
def bitMech (f : Bool → Bool) (_i : Fin 1) (x : St 1) : ℝ := if f (x 0) then 1 else 0

lemma bitMech_nonneg (f : Bool → Bool) (i : Fin 1) (x : St 1) : 0 ≤ bitMech f i x := by
  unfold bitMech; split_ifs <;> norm_num

lemma bitMech_le_one (f : Bool → Bool) (i : Fin 1) (x : St 1) : bitMech f i x ≤ 1 := by
  unfold bitMech; split_ifs <;> norm_num

lemma tpm_const (q : Fin 1 → St 1 → ℝ) (x : St 1) (b : Bool) :
    tpmOf q x (cst b) = if b then q 0 x else 1 - q 0 x := by
  unfold tpmOf
  rw [Fin.prod_univ_one] <;> rfl

lemma den (f : Bool → Bool) (hf : f true ≠ f false) (b : Bool) :
    ∑ a : St 1, tpmOf (bitMech f) a (cst b) = 1 := by
  rw [sum_St1]
  simp only [tpm_const, bitMech]
  cases b <;> cases h1 : f true <;> cases h2 : f false <;> simp_all

lemma bit_reach (f : Bool → Bool) (hf : f true ≠ f false) (b : Bool) :
    0 < ∑ a : St 1, tpmOf (bitMech f) a (cst b) := by
  rw [den f hf b]; norm_num

/-- A one-bit feedback unit: a latch (`f = id`) or an inverter (`f = not`), in state `b`. -/
abbrev bitSys (f : Bool → Bool) (hf : f true ≠ f false) (b : Bool) : PhysSystem :=
  { n := 1
    mech := bitMech f
    mech_nonneg := bitMech_nonneg f
    mech_le_one := bitMech_le_one f
    state := cst b
    reachable := bit_reach f hf b }

/-- Every deterministic one-bit feedback unit in the world is conscious, with at least
log 2 nats (one bit) of experience. -/
def Result (w : World) : Prop :=
  ∀ (i : ℕ) (f : Bool → Bool) (hf : f true ≠ f false) (b : Bool),
    w.sys i = bitSys f hf b → w.conscious i ∧ Real.log 2 ≤ w.quantity i
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim fits Result. Result says every system equal to `bitSys f hf b` (any non-constant `f : Bool → Bool`, either current state) is conscious with `quantity ≥ log 2`. "One bit" is right because log 2 nats is one bit. The line "every one-bit memory cell and every one-bit oscillator" stretches a little past the formal content. Result only covers the two deterministic one-element rules under this toy Φ, not real hardware memory cells. That is wording, though, not a stronger formal claim.
- **FROM_WILD.** The answer is NO. The only real work in the argument is a toy calculation: one admissible cut, a cut mechanism equal to 1/2, P = 1 against Q = 1/2, so φ ≥ log 2. That is routine arithmetic inside the file's own simplified definition of Φ, and `selfSys` in the hypothesis file already does it for one of the four cases. After that, the hypothesis is just applied to a specific system: Φ > 0 gives conscious, and quantity = Φ gives quantity ≥ log 2. So Result is a special case of the hypothesis plus a modelling computation. The `wOff`/`needs` counterexample only shows the hypothesis isn't redundant, because the phenomenal fields are free. It doesn't make the use of the hypothesis anything more than plugging in. Generalising from the latch to latch/inverter × ON/OFF is the same calculation done four times.
- **NOVELTY.** IIT's assignment of minimal consciousness to tiny systems is standard, well-known material. Tononi's photodiode is given Φ = 1 bit. The "simple circuits are slightly conscious" consequence is in the hypothesis's own "why wild" line, and Aaronson's critique and Koch & Tononi's "Can a photodiode be conscious?" both discuss it. Saying a single self-looped bit has 1 bit of Φ under a toy IIT measure is the same well-known point. My search found nothing on this exact latch/inverter statement, but it is plainly a special case of known material.
- **Verdict:** Not worth keeping. It is a decorative special case of the hypothesis.
- **Search:** "IIT photodiode one bit integrated information simple feedback loop conscious". Sources:
  - [IEEE Spectrum: A Bit of Theory](https://spectrum.ieee.org/a-bit-of-theory-consciousness-as-integrated-information)
  - [IEP: Integrated Information Theory](https://iep.utm.edu/int-info)
  - [Can a photodiode be conscious?](https://centerforsleepandconsciousness.psychiatry.wisc.edu/wp-publications/rn433)
  - [Wikipedia: IIT](https://Www.wikipedia.org/wiki/Integrated_Information_Theory)
