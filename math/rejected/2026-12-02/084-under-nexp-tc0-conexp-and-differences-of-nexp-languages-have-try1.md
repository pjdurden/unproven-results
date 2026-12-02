# Under NEXP ⊆ TC0, coNEXP and differences of NEXP languages have constant-depth polynomial-size threshold circuits

- Hypothesis: #84 NEXP is contained in TC0 ([file](../../hypotheses/084-nexp-is-contained-in-tc0.md), [Lean](../../formal/H084.lean))
- Date: 2026-12-02
- Status: REJECTED
- Lean: [084-under-nexp-tc0-conexp-and-differences-of-nexp-languages-have-try1.lean](084-under-nexp-tc0-conexp-and-differences-of-nexp-languages-have-try1.lean)

## Result
Assume the hypothesis. Then:

1. **coNEXP is in TC0.** Suppose a nondeterministic exponential-time Turing machine accepts the complement of a language. Then the language itself has polynomial-size, constant-depth threshold circuits. So a constant-depth threshold circuit can detect that every exponential-length certificate fails.
2. **Differences of NEXP languages are in TC0.** For any L₁ and L₂ in NEXP, the language L₁ \ L₂ is in non-uniform TC0. In words: some path of one exponential-time machine accepts, and no path of a second machine accepts.

Taking L₂ = ∅ in part 2 gives the hypothesis back. So the Result is equivalent to the hypothesis, and `reverse` proves this.

## How it follows from the hypothesis
1. **Gate relabelling.** `Gate.map` moves a gate's wires along an embedding. `Gate.map_wires` and `Gate.holds_map` describe the relabelled gate; the threshold case needs injectivity. `Gate.holds_congr` says a gate's output depends only on its own wires.
2. **Uniqueness of consistent valuations** (`consistent_unique`). By induction on level, two consistent valuations of the same circuit are equal.
3. **Existence of a consistent valuation** (`consistent_exists`). By induction on level, a valuation that is correct below level m extends to one that is correct below level m+1.
4. **Circuits over any finite gate set** (`build`, `build_gate_holds`, `build_accepts`). A circuit can be described over any finite type of gate names and then moved to `Fin size` through `Fintype.equivFin`. Acceptance and levels stay the same.
5. **The combining circuit** (`comb`). Put C₁ and C₂ side by side and add two gates: a negation of C₂'s output, and a conjunction of C₁'s output with that negation. The size is s₁ + s₂ + 2.
6. **Correctness** (`comb_accepts`). The combined circuit accepts x exactly when C₁ accepts x and C₂ does not. The forward direction uses uniqueness (step 2). The backward direction uses existence (step 3).
7. **TC0 is closed under difference** (`tc0_diff`). The size bound is n^a + n^b ≤ n^(a+b+4) + 2 and the depth bound is d₁ + d₂ + 2.
8. **The two trivial languages are in NEXP** (`nexp_univ`, `nexp_empty`). Use a one-state machine with no transitions.
9. **Proof of `main`.** Apply the hypothesis to L₁ and L₂ and use step 7. For complements, write Lᶜ = univ \ L. For `reverse`, use L \ ∅ = L.

## Why the hypothesis is needed
Part 2 with L₂ = ∅, which is in NEXP, gives back the full hypothesis. So proving the Result outright would prove NEXP ⊆ TC0, which is an open problem. The proof uses nothing about circuits beyond what is constructed here.

```lean
def Result : Prop :=
  (∀ L : Set (List Bool), InNEXP L → InTC0 Lᶜ) ∧
  (∀ L₁ L₂ : Set (List Bool), InNEXP L₁ → InNEXP L₂ → InTC0 (L₁ \ L₂))
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match:** Part 1 of the English (coNEXP ⊆ TC0, written as "InNEXP L → InTC0 Lᶜ") and part 2 (L₁ \ L₂ ∈ TC0 for L₁, L₂ ∈ NEXP) say what `Result` says. The English also says the Result is equivalent to the Hypothesis. That isn't part of `Result`, but it is true and the writeup cites `reverse` as a proof. It doesn't overclaim.
- **From the wild part:** The Result is a rewording of the hypothesis. The writeup admits this: setting L₂ = ∅ gets the Hypothesis back. The only work is a closure fact about non-uniform TC0, which is standard: it is closed under complement (add a NOT gate) and under intersection (add an AND gate), at the cost of +2 size and +2 depth. The hypothesis is applied directly to L₁ and L₂, and then the closure lemma finishes the proof. The Result is just the hypothesis with an obvious closure property attached, so it is worth nothing on its own. The circuit-valuation lemmas (unique and existing consistent valuations, relabelling) are only setup for the formal model.
- **Novelty:** "NEXP ⊆ C ⇒ coNEXP ⊆ C" for any circuit class C closed under complement is standard folklore. No paper states this exact sentence because it's too trivial to state. Ryan Williams's work and Lijie Chen's STOC 2019 slides list NEXP ⊄ TC0 as the open frontier. That fits the claim being trivial, not new.
- **Searches:** I ran one search, "NEXP in TC0 implies coNEXP non-uniform TC0 closed under complement". It found no paper stating the implication word for word. The argument above is standard reasoning, not something a found source says directly. Results: [Chen STOC 2019 TC0 slides](https://chen-lijie.github.io/STOC_2019_TC0_slides.pdf), [Williams, weak uniformity](https://people.csail.mit.edu/rrw/WeakUniformity-journal-rev.pdf), [arXiv 2504.03320](https://arxiv.org/pdf/2504.03320), [arXiv 1904.01362](https://arxiv.org/pdf/1904.01362).
- **Verdict:** Discard. It's a restatement made with trivial closure properties.
