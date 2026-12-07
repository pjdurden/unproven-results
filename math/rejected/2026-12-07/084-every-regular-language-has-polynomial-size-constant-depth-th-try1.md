# Every regular language has polynomial-size constant-depth threshold circuits

- Hypothesis: #84 NEXP is contained in TC0 ([file](../../hypotheses/084-nexp-is-contained-in-tc0.md), [Lean](../../formal/H084.lean))
- Date: 2026-12-07
- Status: REJECTED
- Lean: [084-every-regular-language-has-polynomial-size-constant-depth-th-try1.lean](084-every-regular-language-has-polynomial-size-constant-depth-th-try1.lean)

## Result
Take any deterministic finite automaton over the binary alphabet. It has states `Fin s`, a start state `q0`, a transition map `tr : Fin s → Bool → Fin s` and a set `F` of accepting states. The language it recognises, `{x | x.foldl tr q0 ∈ F}`, is in non-uniform TC0. That means there are constants `d` and `c` such that, for every input length `n`, some threshold circuit decides the language on inputs of length `n` with at most `n^c + c` gates and depth below `d`.

This matters because some regular languages are known to be complete for NC1. The standard example is the word problem of the group S5. So the Result would put that language in TC0 and collapse non-uniform NC1 into TC0, which is a well-known open problem.

## How it follows from the hypothesis
1. For a given automaton, build a Turing machine `dfaTM`. It is formally nondeterministic but actually deterministic. It has the automaton's states, no extra work symbols, and the same start and accepting states. In state `q` reading input bit `b`, it rewrites `b`, goes to state `tr q b` and moves right. On a blank it has no transition, so it halts.
2. Define a tape invariant `Good y T`: the head symbol together with the right part of `T` spells out the unread input `y`. The initial tape satisfies `Good x` (`good_init`). Reading one bit keeps the invariant for the rest of the input (`good_cons`).
3. Pin down the step relation exactly. If the unread input is empty, there is no step (`step_nil`). If it starts with `b`, the only step is the automaton move on `b` (`step_cons`).
4. Induct on the unread input `y` (`reach_good`). Every path from a `Good y` configuration has length at most `|y|`, and any halting configuration it reaches has state `y.foldl tr q`.
5. Induct again (`reach_exists`). There is a path of exactly `|y|` steps to a halting configuration whose state is `y.foldl tr q`.
6. Steps 4 and 5 give `Accepts x ↔ x.foldl tr q0 ∈ F` (`dfaTM_accepts`).
7. Every path has length at most `|x| ≤ |x|^1 + 1 ≤ 2^(|x|^1+1)` (`le_two_pow`). So the language is in `InNEXP` with `k = 1` (`dfa_nexp`).
8. Applying the hypothesis to this NEXP language gives the TC0 circuits.

## Why the hypothesis is needed
Without the hypothesis, the Result says every regular language is in non-uniform TC0. Proving that outright would put an NC1-complete regular language, such as the S5 word problem, into TC0. That would settle the open question of whether TC0 equals NC1.

All the circuit-level content comes from the hypothesis. The unconditional part of the argument only shows that finite automata are simulated by very fast Turing machines. Nobody knows how to make constant-depth circuits multiply an input-length sequence of elements of a finite monoid, and that is what the Result requires.

```lean
/-- Every language recognised by a deterministic finite automaton over `Bool`
(states `Fin s`, start `q0`, transition `tr`, accepting set `F`) is in non-uniform TC0. -/
def Result : Prop :=
  ∀ (s : ℕ) (q0 : Fin s) (tr : Fin s → Bool → Fin s) (F : Set (Fin s)),
    InTC0 {x : List Bool | x.foldl tr q0 ∈ F}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES: **Match.** The Lean `Result` says that every DFA language over `Bool` is in non-uniform TC0, with polynomial size and constant depth. The English body says the same and names the binary alphabet. The heading says "every regular language" without that qualifier, which is a minor overstatement, but the body is accurate. I see no loophole in the formalization. A circuit needs at least one gate (because of `out : Fin size`), levels make it acyclic, and unweighted majority gates are enough for TC0. A proof of `Result` without the hypothesis would therefore put a binary-encoded S5 word problem in TC0, which would give non-uniform NC1 ⊆ TC0. That is a genuine open problem.

**From wild: no.** The hypothesis is used once, on a single language that is trivially in NEXP: a DFA run as a linear-time Turing machine. Steps 1–7 only check that regular languages are in NEXP, and step 8 applies the hypothesis to that one instance. So the Result is just the hypothesis restricted to the class REG, which is tiny compared with NEXP. That is the "special case / instantiated" pattern exactly. The difficulty comes entirely from the open question "NC1 ⊆ TC0?", which the hypothesis simply assumes away along with everything else in NEXP. The Result is also much weaker than consequences already known to follow from NEXP ⊆ P/poly-type assumptions. No new idea links the exponential-time part of the hypothesis to the conclusion.

**Novelty: known.** Regular languages are in NC1 (Barrington–Compton–Straubing–Thérien), and the S5 word problem is NC1-complete under AC0 reductions (Barrington). So "REG ⊆ TC0 iff NC1 ⊆ TC0" follows in one line, and since REG ⊆ NEXP, NEXP ⊆ TC0 implies REG ⊆ TC0 immediately. I didn't find a source that states this verbatim, but it is standard. The Lean work only formalizes the easy containment of REG in NEXP.

Search: "regular languages in TC0 iff NC1 = TC0 word problem S5 Barrington".

Sources:
- [Barrington guest lecture (UMass)](https://people.cs.umass.edu/~immerman/cs601/BarringtonGuestLecture.pdf)
- [Regular languages in NC1 (BCST)](https://deepblue.lib.umich.edu/handle/2027.42/30017?show=full)
- [What Formal Languages Can Transformers Express? A Survey (arXiv 2311.00208)](https://arxiv.org/pdf/2311.00208)
- [NC (complexity), Wikipedia](https://www.Wikipedia.org/wiki/NC0)
- [Regan lecture notes](https://cse.buffalo.edu/~regan/cse681/notes/lectureA05.pdf)
