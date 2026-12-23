# Every regular language has polynomial-size constant-depth threshold circuits

- Hypothesis: #84 NEXP is contained in TC0 ([file](../../hypotheses/084-nexp-is-contained-in-tc0.md), [Lean](../../formal/H084.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [084-every-regular-language-has-polynomial-size-constant-depth-th-try2.lean](084-every-regular-language-has-polynomial-size-constant-depth-th-try2.lean)

## Result
Take any deterministic finite automaton over the binary alphabet with any finite set of states. The language it accepts, meaning the strings whose run ends in an accepting state, is in non-uniform TC0. So for each input length there is one threshold circuit of constant depth and polynomial size that decides it.

## How it follows from the hypothesis
1. Relabel the automaton's states as `Fin n` using a bijection `e`. The relabelled automaton reaches the image under `e` of the state the original reaches. So both accept the same language (`foldl_equiv` and the set equality `hset`).
2. Build a single-tape machine `dfaNTM` from an automaton on `Fin n`. When it reads an input bit, it updates its state with the transition function, writes the same symbol back and moves right. It has no move on a blank. Its accepting states are the automaton's accepting states.
3. Tape bookkeeping. Suppose the head is on a cell holding bit `b` and the rest of the input follows. Then the machine has exactly one step: it reads `b`, updates the state and leaves the head on the next input cell (`tape_head_cons`, `tape_next`, `dfaNTM_step_iff`, `dfaNTM_step_cons`). On the blank after the input there is no step (`dfaNTM_step_nil`).
4. Induction on the remaining input gives two facts. Every computation path has length at most the input length. Every reachable halting configuration has the automaton's final state (`dfaNTM_reach`).
5. A second induction shows that a run of length exactly the input length exists. It ends in a configuration with no step, and its state is the automaton's final state (`dfaNTM_run`).
6. The input length `n` is at most `2^(n^1+1)`, so the machine meets the time bound with `k = 1`. Together with steps 4 and 5, this puts the automaton's language in NEXP (`dfaNTM_nexp`).
7. Apply the hypothesis to this language and transfer back along step 1. This gives the TC0 circuits (`main`).

## Why the hypothesis is needed
Regular languages lie in NC1. By Barrington's theorem (1989), the word problem for the symmetric group S5 is complete for NC1 under projections. That word problem is a regular language, and projections preserve non-uniform TC0. So Result is equivalent to NC1 being contained in non-uniform TC0, which is a well-known open problem, and a direct proof of Result would settle it. The hypothesis is what does the work here. A finite automaton becomes a trivial exponential-time machine, and the hypothesis turns that machine into shallow threshold circuits. Result itself says nothing about NEXP, only about finite automata.

```lean
/-- Every language accepted by a deterministic finite automaton `M` over the binary
alphabet (the strings whose run from the start state ends in an accepting state)
has polynomial-size constant-depth threshold circuits. -/
def Result : Prop :=
  ∀ (σ : Type) [Fintype σ] (M : DFA Bool σ),
    InTC0 {x : List Bool | x.foldl M.step M.start ∈ M.accept}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** Result says every binary-alphabet DFA language has non-uniform TC0 circuits: constant depth, size at most n^c + c, built from unweighted threshold, AND, OR and NOT gates. The body of the English claim says "binary alphabet", so it matches. The heading "every regular language" is a little broader, because Result covers only the binary alphabet. That gap goes away once you encode symbols in binary, since padding and projections keep you inside TC0. The claim does not overstate Result.
- **FROM_WILD = NO.** Result is just the hypothesis restricted to a small subclass. Every regular language trivially runs in linear time, so it is in NEXP. The proof only checks that the DFA simulation is a valid NTM with time bound n ≤ 2^(n+1), then applies the hypothesis directly. Nothing about nondeterministic exponential search is used. The step "Regular ⊆ NEXP ⊆ TC0 ⇒ Regular ⊆ TC0" is a direct special case, the kind of use the rubric excludes. The formalised result is equivalent to NC1 ⊆ non-uniform TC0, by Barrington's theorem (the S5 word problem is NC1-complete). That is a genuinely open problem, but a much weaker one than the hypothesis, and anyone who knows Regular ⊆ NC1 ⊆ … ⊆ NEXP already knows the implication. The proof doesn't use or need anything specific to the wild part of the hypothesis.
- **Novelty.** It is well known that NEXP ⊆ TC0 would collapse everything below it, including NC1 = TC0 non-uniformly, and that regular languages capture NC1 (Barrington 1989; Barrington–Compton–Straubing–Thérien 1992). The search "regular languages TC0 NC1 Barrington open problem" confirmed the standard inclusions and that NC1 ⊆ TC0 is open. It found nothing new about this implication, which is a textbook consequence.
- **Verdict: not worth keeping.** This is a weak, decorative instantiation of the hypothesis.

Sources:
- [Regular languages in NC1 (Barrington et al., 1992)](https://deepblue.lib.umich.edu/handle/2027.42/30017?show=full)
- [Barrington guest lecture (UMass)](https://people.cs.umass.edu/~immerman/cs601/BarringtonGuestLecture.pdf)
- [NC (complexity), Wikipedia](https://www.Wikipedia.org/wiki/NC0)
- [What Formal Languages Can Transformers Express? A Survey](https://arxiv.org/pdf/2311.00208)
