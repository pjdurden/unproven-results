# P = PSPACE gives every PSPACE problem a decider that is polynomial in both time and space

- Hypothesis: #87 P = PSPACE ([file](../../hypotheses/087-p-pspace.md), [Lean](../../formal/H087.lean))
- Date: 2026-12-18
- Status: REJECTED
- Lean: [087-p-pspace-gives-every-pspace-problem-a-decider-that-is-polyno-try2.lean](087-p-pspace-gives-every-pspace-problem-a-decider-that-is-polyno-try2.lean)

## Result
Assume every problem decidable in polynomial space is decidable in polynomial time. Then every PSPACE problem has one finite TM2 machine that does both of the following:
- it halts with the correct answer within polynomially many steps;
- every configuration on its run uses at most polynomially many stack cells.

So PSPACE is contained in TISP(poly, poly). The proof also gives an explicit space bound for the new machine: at most n + C·t(n) cells. Here t is the machine's time polynomial and C is the total number of `push` instructions in its program.

## How it follows from the hypothesis
1. Take f in PSPACE. The hypothesis gives a TM2 machine M that computes f within time t(|a|).
2. (`stkSize_update`) Replacing one stack S k by a list L changes the total stack size by exactly |L| minus |S k|.
3. (`stepAux_size`) This step is an induction on TM2 statements. Running a statement q raises the total stack size by at most `pushes q`, the number of `push` instructions in q. A `push` adds one cell, a `pop` never adds a cell, and the other instructions leave the stacks unchanged.
4. (`step_size`) So one machine step adds at most C cells, where C is the sum over labels l of `pushes (m l)`. This is a finite constant because the label set is finite.
5. (`iter_size`) By induction, any configuration reached after n steps has size at most (initial size) + n·C.
6. (`initList_size`) The initial configuration has size exactly |a|.
7. (`iter_none`, `halt_bound`) A halted configuration steps to `none`, and iterating from `none` stays at `none`. So if M halts after s steps, every configuration that is actually reached has index n ≤ s ≤ t(|a|).
8. Putting these together, every reached configuration has size at most |a| + C·t(|a|). That is the polynomial X + C·t, and step 1 gives the time bound.

## Why the hypothesis is needed
Without the hypothesis, putting every polynomial-space problem into simultaneous polynomial time and space requires a polynomial running time for every PSPACE problem, and that is exactly the open question. A generic polynomial-space decider can run for exponentially many steps, and no known simulation shortens that. The hypothesis supplies the fast machine. Steps 2 to 7 then show that a fast TM2 machine is automatically space-bounded on every configuration of its run, which is the measure used in the frozen PSPACE definition.

```lean
/-- `f` is decided by one finite TM2 machine that halts within polynomially many steps and
whose every configuration on its run uses polynomially many stack cells. -/
def InPTimeAndSpace (f : List Bool → Bool) : Prop :=
  ∃ (M : Turing.TM2ComputableAux Bool Bool) (t p : Polynomial ℕ),
    ∀ a : List Bool,
      Nonempty (Turing.TM2OutputsInTime M.tm (a.map M.inputAlphabet.symm)
        (some [M.outputAlphabet.symm (f a)]) (t.eval a.length)) ∧
      ∀ (n : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ),
        (flip bind (Turing.TM2.step M.tm.m))^[n]
            (some (Turing.initList M.tm (a.map M.inputAlphabet.symm))) = some c →
          cfgSize M.tm c ≤ p.eval a.length

/-- Every polynomial-space decision problem is decided by a machine that is simultaneously
polynomial-time and polynomial-space. -/
def Result : Prop :=
  ∀ f : List Bool → Bool, InPSPACE f → InPTimeAndSpace f
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH.** The main English claim (PSPACE ⊆ TISP(poly, poly) under P = PSPACE) matches `Result`. But the English also asserts an explicit space bound of n + C·t(n), with C the number of `push` instructions. `Result` contains no such bound; it only says some polynomial p exists. Since the English must claim no more than `Result`, and I'm unsure this extra bound can be dismissed as proof commentary, I answer NO.
- **FROM_WILD.** `Result` is a restatement of `Hypothesis`. The machine `InPTimeAndSpace` gives is already a polynomial-time decider, so `Result → Hypothesis` is immediate, modulo matching up the encodings. Going the other way, `Hypothesis → Result` only adds "a machine that halts in t steps never uses more than n + O(t) cells." That fact is textbook (DTIME(t) ⊆ DSPACE(t)) and is a property of the TM2 model, not of the open conjecture. So the hypothesis is passed straight through, and the only real work in the proof (`stepAux_size`, `iter_size`, `halt_bound`) is model bookkeeping that holds unconditionally. Nothing new is learned about P vs PSPACE.
- **NOVELTY.** "Time bounds space" is a standard elementary inclusion, and "P = PSPACE ⇒ PSPACE = TISP(poly, poly)" follows from it in one line. Search: "DTIME(t) subset DSPACE(t) … TISP poly poly". The search turned up nothing specific on TISP, but the core inclusion is covered in standard lecture notes:
  - [Liverpool COMP309 lecture](https://cgi.csc.liv.ac.uk/~michele/TEACHING/COMP309/2005/Lec9.2.4.pdf)
  - [Oxford CC slides 7](https://www.cs.ox.ac.uk/people/paul.goldberg/CC/2021-22/slides7.pdf)
  - [UMass CS601 lecture 5](https://people.cs.umass.edu/~immerman/cs601/lect5.pdf)
  - [UMD time classes notes](https://cs.umd.edu/~gasarch/COURSES/452/S25/notes/timeclasses.pdf)
- **Verdict:** not worth keeping. It is a decorative wrapper around a known lemma, and the hypothesis is used only by restating it.
