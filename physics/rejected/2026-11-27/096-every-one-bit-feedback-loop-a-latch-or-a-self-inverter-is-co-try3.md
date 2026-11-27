# Every one-bit feedback loop (a latch or a self-inverter) is conscious with at least ln 2 of experience, and loops of the same kind in the same state have the same quality

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-11-27
- Status: REJECTED
- Lean: [096-every-one-bit-feedback-loop-a-latch-or-a-self-inverter-is-co-try3.lean](096-every-one-bit-feedback-loop-a-latch-or-a-self-inverter-is-co-try3.lean)

## Result
Take any system in the world that is a single binary element feeding back on itself through a deterministic gate. The gate either copies the bit (a 1-bit latch, `b = true`) or inverts it (a 1-element oscillator, `b = false`). The current bit `c` can be anything. Then:

1. the system has experience;
2. its quantity of experience is at least ln 2 nats (one bit), using the Φ defined in this file;
3. every other system in the world with the same gate and the same current bit has exactly the same experiential quality.

So under the hypothesis, the smallest memory cell and the smallest oscillator must each be conscious. All copies of a given kind of cell in a given state must also share one quality, even though they are separate physical systems.

## How it follows from the hypothesis
1. **Normal form.** A system meeting `SelfGate S b c` is taken apart, and we substitute `n = 1`, `mech = gateMech b` and `state = fun _ => c`.
2. **The cut makes the input pure noise.** For one element, the only allowed cut is `M = univ`. Its mechanism becomes the average of the gate over both inputs, which is 1/2 everywhere (`cut_g`, using `sum_g`).
3. **Cause loss.** The intact cause repertoire gives probability 1 to the unique previous state that leads to `c` (`c` for a latch, `!c` for an inverter). The cut repertoire gives it 1/2. By `idiff_ge`, the cause loss is at least `1 · log 2` (`cause_loss`).
4. **Effect loss.** The intact effect repertoire gives probability 1 to the next state, which is `decide (c = b)`. The cut repertoire gives it 1/2. So the effect loss is also at least log 2 (`effect_loss`).
5. **Φ ≥ ln 2.** Every admissible cut is `univ`, so Φ ≥ min(cause loss, effect loss) ≥ ln 2 > 0 (`gate_phi`). This covers all four (gate, state) cases at once, not only the self-copying sanity example.
6. **Two gates of the same kind are causally isomorphic.** If two systems are both `SelfGate b c`, the relabelling `finCongr` between their single elements matches their mechanisms and their states (`gate_iso`).
7. **Apply the hypothesis.** Since Φ > 0, the hypothesis gives experience and `quantity = Φ ≥ ln 2`. Its quality clause, together with step 6, gives equal quality.

## Why the hypothesis is needed
The `World` structure puts no constraint on its phenomenal fields. In `wNo`, every system is the self-copying latch with its bit ON. That is a `SelfGate true true` system, yet `conscious` is `False` and `quantity` is 0. So the Result fails in `wNo`. Experience, its lower bound and the shared quality come only from the hypothesis. The physical part (steps 1 to 6) only shows that the hypothesis applies to this whole class of gates.

```lean
/-- A one-element system whose element feeds back on itself through a deterministic
gate: it turns ON iff its current value equals `b` (`b = true`: copy/latch,
`b = false`: inverter). Its current value is `c`. -/
def SelfGate (S : PhysSystem) (b c : Bool) : Prop :=
  S.n = 1 ∧ (∀ i x, S.mech i x = if x i = b then 1 else 0) ∧ ∀ i, S.state i = c

/-- Every one-bit feedback gate is conscious, with at least ln 2 nats (one bit) of
experience. All gates of the same kind in the same state share one quality. -/
def Result (w : World) : Prop :=
  ∀ i : ℕ, ∀ b c : Bool, SelfGate (w.sys i) b c →
    w.conscious i ∧ Real.log 2 ≤ w.quantity i ∧
    ∀ j : ℕ, SelfGate (w.sys j) b c → w.quality j = w.quality i
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The English claim lines up with `Result`. It covers every system that satisfies `SelfGate b c`, for both latches (b = true) and inverters (b = false) in either current state c. For each such system it gives `conscious`, `log 2 ≤ quantity`, and equal `quality` for any other system with the same (b, c). "At least ln 2 of experience" is the inequality `log 2 ≤ quantity`, so the English doesn't claim more than the Lean. One small gloss: "every one-bit feedback loop" really means only deterministic copy and invert gates. Those are the only deterministic one-bit maps that actually read their own input, so the gloss is acceptable.
- **FROM_WILD (NO).** `Result` is just the hypothesis applied to one class of systems. Steps 1 to 6 are known math inside the toy model. A noise-cut on a deterministic one-bit gate costs 1 bit, so Φ ≥ ln 2. Any two one-element systems with the same gate are trivially isomorphic. The hypothesis then turns "Φ > 0" into "conscious, quantity = Φ, quality preserved under isomorphism" exactly as it is written. All the content comes from the hypothesis, and nothing new is learned about it. The equal-quality clause is the hypothesis's own isomorphism clause applied to a trivial isomorphism.
  - The model also shapes the conclusion. For n = 1 the file allows the cut M = univ, which cuts the self-loop. That choice is what makes Φ > 0 for a single element at all.
  - Real IIT 4.0 adds things this model leaves out: the exclusion postulate (maximal complexes only), mechanism-level φ, and Φ-structures. Under those, the claim that a single self-looped element is conscious is not even clearly what IIT says. So `Result` mostly depends on the simplified Φ chosen here, not on the wild part.
- **NOVELTY (KNOWN).** That IIT makes very simple systems minimally conscious, at about 1 bit, is a textbook point. Tononi used the photodiode example, and Aaronson and others have made the "simple circuits are slightly conscious" critique. The hypothesis entry itself lists this under "Why wild." My search on IIT single-element self-loops and the photodiode turned up the standard 1-bit photodiode discussion. It found no stated result specific to latches and inverters, but this is plainly a special case of a well-known consequence.
- **Verdict.** Not worth keeping. It is a special case of the hypothesis plus routine model arithmetic.

Sources:
- [Wikipedia – Integrated information theory](https://Www.wikipedia.org/wiki/Integrated_Information_Theory)
- [IEP – Integrated Information Theory of Consciousness](https://iep.utm.edu/int-info)
- [Tononi 2008, Integrated Information in Discrete Dynamical Systems (PMC2386970)](https://www.ncbi.nlm.nih.gov/pmc/articles/PMC2386970/)
- [Philosophy Now – The Integrated Information Theory of Consciousness](https://philosophynow.org/issues/121/The_Integrated_Information_Theory_of_Consciousness)
- [Cerullo critique (philarchive)](https://philarchive.org/archive/CERTPW)
