# Under IIT, a one-bit memory has experience of exactly ln 2, whatever bit it stores

- Hypothesis: #96 Consciousness is integrated information ([file](../../hypotheses/096-consciousness-is-integrated-information.md), [Lean](../../formal/H096.lean))
- Date: 2026-12-13
- Status: REJECTED
- Lean: [096-under-iit-a-one-bit-memory-has-experience-of-exactly-ln-2-wh-try3.lean](096-under-iit-a-one-bit-memory-has-experience-of-exactly-ln-2-wh-try3.lean)

## Result
Take any world that satisfies the hypothesis. Suppose one of its systems is a single binary element that copies its own state forward, so it is a one-bit memory. It does not matter whether that bit is currently ON or OFF. Then the system has experience, and the quantity of that experience is exactly ln 2 nats, which is one bit. The value is the same for both stored contents. It is pinned to the exact number, not just shown to be positive.

## How it follows from the hypothesis
1. **TPM of one element (`tpm1`).** For a one-element system, the transition probability `x → y` equals `q 0 x` if `y` is ON and `1 - q 0 x` otherwise.
2. **The memory system (`memSys s`).** The memory with stored state `s` is reachable for both values of `s`, so it is a valid physical system. The only admissible directed cut severs its self-loop. That makes the cut mechanism the constant 1/2 (`cut_sl`).
3. **Intact repertoires (`eff_vals`, `eff_self`, `cause_vals`, `cause_self`).** The intact effect and cause repertoires take only the values 0 and 1. Both put probability 1 on the stored state `s`.
4. **Cut repertoires (`eff_cut`, `cause_cut`).** Both cut repertoires are uniform: they equal 1/2 at every state.
5. **Exact intrinsic difference (`idiff_le_log2`, `idiff_eq_log2`).** If P takes only the values 0 and 1, Q is identically 1/2, and P = 1 somewhere, then the intrinsic difference max_x P·log(P/Q) is exactly ln 2. States with P = 0 contribute 0 and states with P = 1 contribute ln 2.
6. **φ of the one cut (`phiCut_mem`).** So φ for that cut is min(ln 2, ln 2) = ln 2.
7. **Φ of the memory (`bigPhi_mem`).** Every admissible cut equals `univ`. So the infimum over cuts is attained at that cut, and Φ = ln 2 exactly.
8. **Applying IIT (`main`).** Since ln 2 > 0, the hypothesis applies. It gives that the system is conscious and that its quantity equals Φ, which is ln 2.

## Why the hypothesis is needed
Nothing in the physics constrains the phenomenal fields. In the world `wMemNo` every system is an ON one-bit memory, yet none has experience and every quantity is 0. That world is physically fine, but the Result fails in it. The exact value ln 2 comes only from the hypothesis's claim that the quantity of experience is Φ.

```lean
lemma tpm1 (q : Fin 1 → St 1 → ℝ) (x y : St 1) :
    tpmOf q x y = if y 0 then q 0 x else 1 - q 0 x := by
  unfold tpmOf
  rw [Fin.prod_univ_one]

lemma mem_reach (s : St 1) : 0 < ∑ a : St 1, tpmOf slMech a s := by
  simp only [tpm1, sum_St1, slMech]
  cases hs : s 0 <;> norm_num

/-- A one-bit memory: one element that copies its own state, currently storing `s`. -/
def memSys (s : St 1) : PhysSystem :=
  { n := 1
    mech := slMech
    mech_nonneg := slMech_nonneg
    mech_le_one := slMech_le_one
    state := s
    reachable := mem_reach s }

/-- Every one-bit memory, whatever bit it stores, has experience, and its quantity
is exactly ln 2 (one bit). -/
def Result (w : World) : Prop :=
  ∀ (i : ℕ) (s : St 1), w.sys i = memSys s →
    w.conscious i ∧ w.quantity i = Real.log 2
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English says what Result says. A one-element self-copying system, storing either bit value, is conscious and has quantity ln 2. "ln 2 nats = one bit" is just a unit conversion. The English mentions the "same value for both stored contents," but that follows from Result quantifying over all `s`. It claims nothing about quality, so it doesn't overclaim.
- **FROM_WILD:** NO. The hypothesis is only instantiated. Hypothesis says Φ > 0 implies conscious and quantity = Φ. Result applies that to one particular system, memSys s, so it is a special case of the hypothesis. All the real work is computing Φ(memSys s) = ln 2, and that is plain arithmetic inside the modelling choices: one admissible cut, uniform noise, and the max-form intrinsic difference. It is not physics. The ln 2 value is also an artefact of those choices. Pick a different difference measure (KL, EMD as in IIT 3.0) or different cut rules and the number changes. Formal IIT also has rules this toy model leaves out, such as exclusion and whether a lone self-loop counts as a complex. "Why the hypothesis is needed" shows only that the phenomenal fields are free variables. It does not show that Result tells us anything about the wild claim beyond restating it for one system.
- **NOVELTY:** KNOWN. Tononi's own 2004 paper uses a binary photodiode with 1 bit of integrated information, a "wisp of consciousness," as its canonical minimal example. It appears again in his 2008 *Biological Bulletin* paper and his 2012 book *PHI*. "A one-bit system under IIT has one bit of experience" is a textbook IIT illustration. Search: "Tononi 2004 photodiode integrated information 1 bit consciousness."
- **Verdict:** Not worth keeping. It is a worked toy example of the hypothesis, a result the literature already has.

Sources:
- [Tononi 2004, BMC Neuroscience](https://www.biomedcentral.com/1471-2202/5/42) / [PMC543470](https://pmc.ncbi.nlm.nih.gov/articles/PMC543470/)
- [Tononi 2008, Biological Bulletin](https://www.journals.uchicago.edu/doi/reader/10.2307/25470707)
- [Cerullo 2015, "The Problem with Phi"](https://pmc.ncbi.nlm.nih.gov/articles/PMC4574706)
- [Scientific American excerpt of *PHI*](https://www.scientificamerican.com/article/what-is-fundamental-nature-consciousness-giulio-tononi-excerpt/)
