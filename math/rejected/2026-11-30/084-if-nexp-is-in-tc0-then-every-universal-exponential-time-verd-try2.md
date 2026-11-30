# If NEXP is in TC0, then every universal exponential-time verdict has polynomial-size TC0 circuits

- Hypothesis: #84 NEXP is contained in TC0 ([file](../../hypotheses/084-nexp-is-contained-in-tc0.md), [Lean](../../formal/H084.lean))
- Date: 2026-11-30
- Status: REJECTED
- Lean: [084-if-nexp-is-in-tc0-then-every-universal-exponential-time-verd-try2.lean](084-if-nexp-is-in-tc0-then-every-universal-exponential-time-verd-try2.lean)

## Result
Take any nondeterministic Turing machine M whose computation paths all have length at most 2^(n^k+k), and any set A of its states. The set of inputs x on which **every** halting computation of M ends in a state of A has polynomial-size, constant-depth threshold circuits.

This is a universal (coNEXP-style) statement: it quantifies over all exponentially long computations rather than asking for one. Two cases:
- Taking A to be the accepting states gives "every halting run accepts".
- Taking A empty gives "M has no halting run at all".

The result is equivalent to the hypothesis. The `reverse` theorem below proves the other direction.

## How it follows from the hypothesis
1. **Flip the accepting set.** Let M' be M with its accepting set replaced by the complement of A. M' has the same transitions, so its reachability relation is the same (`NTM.reach_withAcc`) and so is its exponential time bound. M' accepts x exactly when some halting run of M ends outside A. So this language is in NEXP.
2. **Apply the hypothesis.** It gives a threshold circuit family for that language with depth d and size n^c+c.
3. **Evaluation in levelled circuits is well defined.**
   - Two consistent valuations agree everywhere. This is proved by induction on gate level (`cons_unique`), using the fact that a gate's value depends only on its input wires (`Gate.holds_congr`).
   - A consistent valuation always exists. Evaluation with a fuel bound stops changing once the fuel passes every level (`evalAux_stable`, `exists_cons`).
4. **Negate the output.** Add one negation gate above the output, with wires relabelled along `Fin.castSucc`. By step 3, the new circuit accepts exactly when the old one rejects (`negOut_accepts`). Depth becomes d+1 and size becomes at most n^(c+2)+(c+2).
5. **Match the languages.** "Every halting run ends in A" is exactly the complement of the language from step 1. So TC0 is closed under complement (`tc0_compl`), which finishes the proof.
6. **Reverse direction.** Apply the Result with A equal to the complement of the accepting states. Its language is the complement of L, and complementing again (step 4) gives back L.

## Why the hypothesis is needed
With A equal to the non-accepting states, the Result says that every coNEXP language is in non-uniform TC0. This needs the hypothesis's full exponential power. It does not just cover a small subclass: the Result handles a universal quantifier over exponentially long computation paths, and `reverse` shows it gives back the whole hypothesis. So the Result is equivalent to NEXP ⊆ TC0, which is an open problem, and proving it outright would settle that problem.

```lean
/-- Every halting computation of `M` on input `x` ends in a state from `A`. -/
def NTM.AllHaltIn (M : NTM) (A : Set (Fin M.states)) (x : List Bool) : Prop :=
  ∀ (t : ℕ) (c : M.Cfg), M.Reach t (M.init x) c → (∀ c' : M.Cfg, ¬ M.Step c c') → c.1 ∈ A

/-- For every exponential-time NTM and every set of states `A`, the inputs on which
all halting computations end in `A` form a language with polynomial-size
constant-depth threshold circuits. -/
def Result : Prop :=
  ∀ (M : NTM) (k : ℕ) (A : Set (Fin M.states)),
    (∀ (x : List Bool) (t : ℕ) (c : M.Cfg), M.Reach t (M.init x) c →
        t ≤ 2 ^ (x.length ^ k + k)) →
    InTC0 {x | M.AllHaltIn A x}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English claim says what Result says. `AllHaltIn A x` means every halting run from `init x` ends in a state of A. The two special cases in the English are right: A = accepting states gives "every halting run accepts", and A = ∅ gives "no halting run". The English also notes that both readings are coNEXP-style. It does not claim more than Result.
- **FROM_WILD:** NO, because Result is the hypothesis restated. Choosing A as the complement of the accepting states turns Result into "coNEXP ⊆ non-uniform TC0". Since non-uniform TC0 is closed under complement, that is the same statement as NEXP ⊆ TC0.
  - Closure under complement is textbook: put one NOT gate on the output, which adds one level and one gate.
  - The rest of the proof is bookkeeping. Changing the accepting set leaves the transitions alone, so reachability and the time bound carry over. The other steps show that a levelled circuit has exactly one consistent valuation.
  - The `reverse` theorem proves the two statements are equivalent. That confirms this is a reformulation, not a new consequence. "If NEXP ⊆ TC0 then coNEXP ⊆ TC0" is folklore and gives no new information.
- **NOVELTY:** NEXP ⊄ TC0 is still a well-known open frontier. Williams's method proved NEXP ⊄ ACC0, but it has not reached TC0, and even NEXP ⊄ THR∘THR is open. The equivalence with coNEXP ⊆ TC0 follows from TC0 being closed under complement, which is standard. My search found no source that states it explicitly, so the "known/folklore" call comes from that standard fact, not from a citation.
- **Verdict:** Not worth keeping. It is a correct restatement of the hypothesis through complementation and adds no new mathematical content.

Sources:
- [Chen, arXiv 1805.10698](https://arxiv.org/abs/1805.10698v1)
- [ECCC 2017/145](https://eccc.weizmann.ac.il/report/2017/145/download)
- [Williams, Weak Uniformity](https://people.csail.mit.edu/rrw/WeakUniformity-journal-rev.pdf)
- [lacker.io ACC0 frontier](https://lacker.io/complexity/problems/acc0-frontier-beyond-nqp.html)
- [Wikipedia TC0](https://en.wikipedia.org/wiki/TC0)
