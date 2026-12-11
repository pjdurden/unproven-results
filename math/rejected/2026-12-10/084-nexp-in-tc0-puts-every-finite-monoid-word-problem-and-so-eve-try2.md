# NEXP in TC0 puts every finite-monoid word problem, and so every regular language, in non-uniform TC0

- Hypothesis: #84 NEXP is contained in TC0 ([file](../../hypotheses/084-nexp-is-contained-in-tc0.md), [Lean](../../formal/H084.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [084-nexp-in-tc0-puts-every-finite-monoid-word-problem-and-so-eve-try2.lean](084-nexp-in-tc0-puts-every-finite-monoid-word-problem-and-so-eve-try2.lean)

## Result
Assume the hypothesis. Take any finite monoid G, any map φ : Bool → G and any subset F ⊆ G. Then the language {x ∈ {0,1}* : φ(x₁)φ(x₂)⋯φ(xₙ) ∈ F} has polynomial-size, constant-depth threshold circuits.

Every regular language has this form. Take its syntactic monoid, or the transition monoid of a DFA that recognises it. So under the hypothesis, every regular language is in non-uniform TC0.

This matters because of Barrington's theorem. The word problem of the group S5 is a regular language, and it is NC1-complete under projections. So the Result implies NC1 ⊆ non-uniform TC0, which is open. The argument only needs a one-pass automaton with constant memory. The collapse at the bottom of the circuit hierarchy comes from the hypothesis about exponential-time nondeterminism.

## How it follows from the hypothesis
1. Build an explicit NTM `monNTM φ F` with no work symbols and one state per element of G.
   - On input bit b in state m, it rewrites b unchanged, moves right and goes to state m·φ(b).
   - On a blank it has no moves, so it halts.
   - A state is accepting exactly when it lies in F.
2. Tape bookkeeping (`tape_step`): writing the current symbol and moving right turns the tape `mk' L (b :: w)` into `mk' (L.cons b) w`. So a configuration of the form "monoid value m, left part L, unread word w" (`cfg`) stays in that form after a step.
3. Step analysis (`step_cons`, `step_nil`): if the unread word is nonempty, the configuration has exactly one successor. If the unread word is empty, it has none.
4. Path analysis (`reach_cfg`, by induction on the word): any path of length t has t ≤ |w|. Its endpoint has monoid value m·φ(w₁⋯w_t) and unread word `drop t w`. Conversely (`reach_full`), the path of length |w| exists and ends at m·φ(w) with an empty unread word.
5. Halting and acceptance (`accepts_iff`): a halting endpoint must have an empty unread word. So the machine has read all of x, its state is φ(x₁)⋯φ(xₙ), and it accepts x exactly when that product lies in F.
6. Time bound: every path has length at most |x| ≤ 2^|x| ≤ 2^(|x|^1+1). So the language is in NEXP with k = 1 (`inNEXP`).
7. Applying the hypothesis to this language gives the threshold circuits (`main`).

## Why the hypothesis is needed
Nobody knows whether every regular language has polynomial-size, constant-depth threshold circuits, even non-uniformly. By Barrington's theorem this question is equivalent to NC1 ⊆ non-uniform TC0, a central open problem. No unconditional construction is known for S5 or for any NC1-complete regular language. In the proof, the hypothesis supplies the whole circuit construction. Everything else only shows that a finite-state scan counts as an exponential-time nondeterministic computation.

```lean
/-- For every finite monoid `G`, map `φ : Bool → G` and accepting set `F`, the word problem
`{x | φ(x₁)⋯φ(xₙ) ∈ F}` (hence every regular language) has polynomial-size constant-depth
threshold circuits. -/
def Result : Prop :=
  ∀ (G : Type) [Monoid G] [Fintype G] (φ : Bool → G) (F : Set G),
    InTC0 {x : List Bool | (x.map φ).prod ∈ F}
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The Lean Result says that for every finite monoid G, every map φ : Bool → G and every F ⊆ G, the language {x | φ(x₁)⋯φ(xₙ) ∈ F} is in non-uniform TC0. The English says the same thing. Its line "every regular language" means regular languages over the binary alphabet, and those are exactly what you get by taking G to be the syntactic monoid. That wording is a small loosening but not an overclaim. The remark about Barrington's theorem (Result ⇒ NC1 ⊆ non-uniform TC0) is commentary and is correct, because a binary encoding of the S5 word problem is regular and NC1-hard.
- **From the wild part.** This fails. The Result is a special case of the hypothesis. Regular languages are in DSPACE(O(1)), which sits inside NC1, P and NEXP. So "NEXP ⊆ TC0 ⇒ REG ⊆ TC0" just restricts the hypothesis to a tiny subclass. The proof applies the hypothesis once to a single instantiated language and supplies none of the circuit construction itself. The only real work is the bookkeeping that shows a one-pass DFA scan meets the NTM definition of NEXP, and that is modelling, not mathematics. The wild ingredient, exponential-time nondeterministic search, plays no part. What the Result really needs is NC1 ⊆ TC0, which is far weaker than the hypothesis and already the textbook corollary. The conclusion is still open unconditionally (TC0 vs NC1), but that doesn't help, because getting it from a vastly stronger assumption by restriction is the "restatement or special case" pattern.
- **Novelty.** It's folklore that NC1 ⊆ NEXP, so any collapse of NEXP into TC0 gives NC1 ⊆ TC0, and with it every regular language and the S5 word problem in TC0. The link between NC1-completeness of non-solvable monoid word problems and TC0 is Barrington's theorem together with Barrington–Thérien and Straubing. Sources from the search:
  - https://people.cs.umass.edu/~immerman/cs601/BarringtonGuestLecture.pdf
  - https://people.cs.umass.edu/~marius/class/cs501/lec33-nup.pdf
  - https://arxiv.org/pdf/1909.13781
  - https://cse.buffalo.edu/~regan/cse681/notes/lectureA05.pdf
  - https://www.Wikipedia.org/wiki/NC0
- **Verdict.** Not worth keeping. It's a correct but trivial special case of the hypothesis, and its interesting consequence (NC1 ⊆ TC0) is already a known corollary.
