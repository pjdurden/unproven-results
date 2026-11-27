# Pessiland has an average-case hard theorem set with polynomial-size proofs, and every proof system for it can be reversed on random theorems infinitely often

- Hypothesis: #92 We live in Pessiland ([file](../../hypotheses/092-we-live-in-pessiland.md), [Lean](../../formal/H092.lean))
- Date: 2026-11-25
- Status: REJECTED
- Lean: [092-pessiland-has-an-average-case-hard-theorem-set-with-polynomi-try2.lean](092-pessiland-has-an-average-case-hard-theorem-set-with-polynomi-try2.lean)

## Result

There are a set L of strings and a polynomial-time sampler S such that all of the following hold.

1. Deciding membership in L on S-samples has no randomized errorless heuristic scheme.
2. L has a proof system with short proofs. That is, there are a polynomial-time map f from proofs to the statements they prove, and a polynomial P, such that y is in L exactly when some z of length below P(|y|) satisfies f(z) = y.
3. Every such proof system f for L, for any polynomial bound, can be reversed on random theorems. A probabilistic polynomial-time algorithm that sees only the theorem f(x) of a uniformly random proof x of length n (and 1^n) finds some proof of it with probability at least 1/n^c, for infinitely many n. The exponent c depends on f.

So theoremhood is intractable on sampled statements, while in every proof system for the same theorem set, choosing a random proof and publishing only its conclusion does not reliably hide a proof.

## How it follows from the hypothesis

1. Take the hard pair (L, S) from the first half of Pessiland, with verifier V and witness bound p.
2. Read a proof string z from left to right. A pair `true, b` contributes a witness bit, the first `false` in flag position is a separator, and the remaining bits are the statement. Both parts are stored reversed. One pass writes the legal encoding of (x, w) on V's input stack and x on a save stack. This decoding is total.
3. Build a stack machine with V embedded. It decodes, runs V, and checks that the output is exactly `[true]`. If so it outputs x. Otherwise it erases the save stack and outputs a fixed string.
4. Prove the simulation step by step. Bound V's output by its running time, and hence bound the total time by a polynomial.
5. The decoding satisfies 2|w| + |x| ≤ |z|, and the canonical proof has length 2|w| + |x| + 1. So proofs of length below 2p(|x|) + 2 + |x| capture exactly the witnesses of length at most p(|x|). The fixed string is chosen in L. If L is empty, the bound P = 0 works.
6. Hence L has a proof system. Any proof system f for L is polynomial-time computable, so it is not one-way. Unfolding the failure of one-wayness gives the inverter and infinitely many n.

## Why the hypothesis is needed

Hardness of L needs average-case hardness in NP, which is open and implies that P differs from NP. Reversibility of all proof systems of that same L needs the absence of one-way functions. The hard problem supplies the proof systems, and the absence of one-way functions then acts on them.

```lean
/-- `f` is a polynomial-time map from proofs to theorems, and `L` is exactly the set of
statements having a proof shorter than a polynomial in the length of the statement. -/
def IsProofSystem (L : Set (List Bool)) (f : List Bool → List Bool) : Prop :=
  (∃ F : List (List Bool) → List Bool, PolyTime F ∧ ∀ x, F [x] = f x) ∧
  ∃ P : Polynomial ℕ, ∀ y, y ∈ L ↔ ∃ z : List Bool, z.length < P.eval y.length ∧ f z = y

/-- Given only the theorem proved by a random proof, some probabilistic polynomial-time
algorithm finds a proof of it with inverse polynomial probability, infinitely often. -/
def Reversible (f : List Bool → List Bool) : Prop :=
  ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ) (c : ℕ), PolyTime A ∧
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
      1 / (n : ℝ) ^ c ≤ prob (n + q.eval n) (fun z =>
        f (A [unary n, f (z.take n), z.drop n]) = f (z.take n))

def Result : Prop :=
  ∃ (L : Set (List Bool)) (S : List (List Bool) → List Bool) (m : Polynomial ℕ),
    PolyTime S ∧ ¬ InAvgBPP L S m ∧
    (∃ f, IsProofSystem L f) ∧
    ∀ f, IsProofSystem L f → Reversible f
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**MATCH.** The numbered clauses 1–3 follow the Lean. The title and the closing prose claim more.
- **"Every proof system for it."** Lean quantifies only over polynomial-time f for which some polynomial P gives L exactly as the statements with proofs shorter than P(|y|). Proof systems for L in the usual Cook–Reckhow sense that are not polynomially bounded are not covered, yet the title and "in every proof system for the same theorem set" include them.
- **"Random theorem" and "theorem f(x)".** `IsProofSystem` does not require range(f) ⊆ L. A string z with |z| ≥ P(|f(z)|) may map outside L. For a random z of length n, f(z) therefore need not be a theorem of L.
- **"Finds some proof of it" and "hide a proof".** The inverter's output is any preimage, with no length bound. It may be too long to certify membership under P, or it may be a preimage of a non-theorem. Lean proves preimage-finding only.

**FROM_WILD.** Both halves of Pessiland are formally used, but only by instantiation.
- `Reversible f` is, up to trivial quantifier rearrangement, the negation of the inversion clause of `IsOneWay`. Since f is polynomial-time by definition, ¬∃OWF makes every polynomial-time f reversible.
- "f is a proof system for L" does no work in that step beyond supplying polynomial time. The quantifier "∀ f, IsProofSystem L f → Reversible f" is a restriction of ¬OWF to a subclass.
- The first half, `¬ InAvgBPP L S m`, is copied verbatim from `NPHardOnAverage`.
- The only added content is the direction InNP ⇒ a proof system exists, which is the textbook verifier-to-proof-system translation. It holds unconditionally, however much Turing machine work it took to formalise.
- The two halves never interact. Hardness of L plays no role in reversibility, and the absence of OWFs plays no role in hardness. The shared L is the only connection. Result is therefore "NPHardOnAverage ∧ a special case of ¬OWF", a weakened restatement.
- I found no modelling loophole that makes Result unconditional. The first conjunct is still average-case hardness, because `IsProofSystem` together with ¬InAvgBPP puts a hard L in NP. Mathlib's TM2 model also looks harmless: it allows infinite alphabets on other stacks, but finite state limits the symbols that can be pushed. The NO is for restatement or special case, not vacuity.

**NOVELTY.** I did not find the exact "every proof system" wording. The underlying statement is the standard gloss on Pessiland, and it appears on the hypothesis's own source page: "We can easily create hard NP problems, but not hard NP problems where we know the solution." Reversing random (proof, theorem) pairs is that sentence with "solution" renamed "proof". Deeper results about Pessiland exist and are not implied here.

Searches:
1. Pessiland, no OWF and inverted proof systems on random proofs
2. Five worlds and generating solved instances
3. Cook–Reckhow proof systems as functions and one-way functions

Two lecture/essay PDFs that I tried to open were unreadable, so I rely on the source blog for the quotation. The last two entries were seen only as search results.

Sources:
- [Impagliazzo's Five Worlds (blog)](https://blog.computationalcomplexity.org/2004/06/impagliazzos-five-worlds.html): definition and the quoted sentence
- [Wee, Finding Pessiland (TCC 2006)](https://www.iacr.org/archive/tcc2006/38760430/38760430.pdf): oracle with a hard-on-average language in NP ∩ coNP but no OWFs
- [Pass–Venkitasubramaniam, Is it Easier to Prove Theorems that are Guaranteed to be True?](https://arxiv.org/pdf/1906.10837): hard-on-average NP gives OWFs or average-case hard TFNP, so TFNP is hard on average in Pessiland
