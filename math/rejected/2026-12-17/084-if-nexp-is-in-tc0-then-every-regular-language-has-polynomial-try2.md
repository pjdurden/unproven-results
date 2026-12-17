# If NEXP is in TC0, then every regular language has polynomial-size constant-depth threshold circuits

- Hypothesis: #84 NEXP is contained in TC0 ([file](../../hypotheses/084-nexp-is-contained-in-tc0.md), [Lean](../../formal/H084.lean))
- Date: 2026-12-17
- Status: REJECTED
- Lean: [084-if-nexp-is-in-tc0-then-every-regular-language-has-polynomial-try2.lean](084-if-nexp-is-in-tc0-then-every-regular-language-has-polynomial-try2.lean)

## Result
Take any deterministic finite automaton over the alphabet {0,1}, with any finite number of states. Under the hypothesis, the language it accepts has threshold circuits of polynomial size and constant depth. So every regular language is in non-uniform TC0.

Whether this is true is a well-known open question. Some regular languages are complete for NC1. One example is the word problem of the symmetric group S5. By Barrington's theorem, NC1 is exactly the class of problems that reduce to such automata. So the Result says, in effect, that NC1 collapses into TC0.

## How it follows from the hypothesis
1. `dfaNTM` turns the automaton into a single-tape Turing machine with no extra work symbols. In state q, when it reads the input bit b, it writes b back, moves right and goes to state δ(q, b). On a blank it has no move, so it halts. Its accepting states are the automaton's accepting states. The machine is deterministic, which is a special case of nondeterministic.
2. `dfa_mem_trans` and `dfa_step_iff` describe one step exactly. A step from (q, T) exists only when the head reads some input bit b. That step leads to (δ(q, b), T moved right). Writing the symbol that is already under the head leaves the tape unchanged.
3. `dfa_head_cons`, `dfa_head_nil` and `dfa_move_cons` track the tape as `mk' L (rest of the input)`. The head shows the next input bit, or a blank once the input is used up. Moving right consumes one bit. All three facts hold by definitional unfolding.
4. `dfa_reach_inv` is an induction on the unread input r. Every computation path from such a configuration has length at most |r|. Any halting configuration on such a path is in the state you get by folding δ over r.
5. `dfa_reach_exists` is the matching existence statement. After exactly |r| steps the machine reaches a halting configuration, and its state is the fold of δ over r.
6. `dfa_inNEXP`: the initial configuration `init x` is the configuration of step 3 with nothing to the left of the head. So every path has length at most |x| ≤ 2^(|x|^1 + 1), which is `dfa_le_two_pow`. By steps 4 and 5, the machine accepts x exactly when the automaton does. So the automaton's language is in NEXP.
7. `main`: applying the hypothesis to this language gives the TC0 circuits.

## Why the hypothesis is needed
Proving the Result without the hypothesis would put the S5 word problem, which is NC1-complete, into non-uniform TC0. That would settle TC0 versus NC1, which is open. The proof shows nothing about threshold circuits on its own. All of their power comes from the assumption that NEXP is in TC0. The proof's own work is building a Turing machine for any finite automaton and checking it step by step, so that the hypothesis applies.

```lean
/-- The language of a deterministic finite automaton over the alphabet `Bool`
with states `Fin s`, transition `δ`, start state `q₀` and accepting set `F`. -/
def DFAAccepts {s : ℕ} (δ : Fin s → Bool → Fin s) (q₀ : Fin s) (F : Set (Fin s)) :
    Set (List Bool) :=
  {x | x.foldl δ q₀ ∈ F}

/-- Every regular language has polynomial-size constant-depth threshold circuits. -/
def Result : Prop :=
  ∀ (s : ℕ) (δ : Fin s → Bool → Fin s) (q₀ : Fin s) (F : Set (Fin s)),
    InTC0 (DFAAccepts δ q₀ F)
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN

NOTES:
- **MATCH:** The English claim and the Lean `Result` say the same thing. For every binary-alphabet DFA (`Fin s`, `δ`, `q₀`, `F`), the language `{x | foldl δ q₀ x ∈ F}` is in non-uniform `InTC0`: some depth `d` and size `n^c + c` work for every input length `n`, including `n = 0`. The S5 and Barrington remarks are context only. The S5 word problem needs a binary encoding of a larger alphabet, but the claim doesn't depend on that, so it doesn't overreach.
- **FROM_WILD ,  NO:** The proof applies the hypothesis to one very weak case. It never uses anything specific to NEXP. The proof shows that a DFA language is in `InNEXP`, using a machine that runs in linear time and is deterministic. Then it applies `Hypothesis` to that one language. Regular ⊆ NC1 ⊆ L ⊆ P ⊆ NEXP, so the Result is just the hypothesis restricted to the regular languages. In effect it is "NC1 ⊆ TC0 (non-uniform)", which follows from the much weaker assumption NC1 ⊆ TC0/poly or P ⊆ TC0/poly. Exponential time and nondeterminism, the wild part of the hypothesis, do no work. All the formal effort goes into a modelling lemma: a DFA can be simulated by the given NTM definition. The conclusion is just the hypothesis applied to a subset of NEXP, so it isn't worth keeping.
- **NOVELTY ,  KNOWN:** "NEXP ⊆ TC0 ⇒ NC1 ⊆ TC0" follows immediately from the standard class inclusions above and is folklore. My search ("NEXP in TC0 implies NC1 = TC0 regular languages threshold circuits") found no paper stating this exact implication. That is expected: it is too trivial to publish. The search did find related work on NEXP vs TC0 and on NC1 vs TC0, e.g. Chen–Tell's bootstrapping results and Murray–Williams on NC1 ⊂ TC0/poly. None of it changes the verdict.

Sources:
- [Chen–Tell, STOC 2019 TC0 slides](https://chen-lijie.github.io/STOC_2019_TC0_slides.pdf)
- [ECCC TR18-199 (Chen–Tell, Bootstrapping results for threshold circuits)](https://eccc.weizmann.ac.il/report/2018/199/)
- [Murray–Williams, weak uniformity (journal version)](https://people.csail.mit.edu/rrw/WeakUniformity-journal-rev.pdf)
- [Oded Goldreich's choices #256 on bootstrapping for TC0](https://www.wisdom.weizmann.ac.il/~oded/MC/256.html)
- [Quantified derandomization of linear threshold circuits (arXiv 1709.07635)](https://arxiv.org/pdf/1709.07635)
