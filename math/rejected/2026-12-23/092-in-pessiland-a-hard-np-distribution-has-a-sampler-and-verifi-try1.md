# In Pessiland, a hard NP distribution has a sampler and verifier that can both be inverted, and so can the sampler's inverter

- Hypothesis: #92 We live in Pessiland ([file](../../hypotheses/092-we-live-in-pessiland.md), [Lean](../../formal/H092.lean))
- Date: 2026-12-23
- Status: REJECTED
- Lean: [092-in-pessiland-a-hard-np-distribution-has-a-sampler-and-verifi-try1.lean](092-in-pessiland-a-hard-np-distribution-has-a-sampler-and-verifi-try1.lean)

## Result
Here "weakly invertible" means: some probabilistic polynomial-time algorithm finds a preimage of the function with probability at least `1/n^c`, for some fixed `c` and infinitely many `n`.

The Result says there is a language `L`, together with a polynomial-time verifier `V` and witness bound `p` that place `L` in NP, and a polynomial-time sampler `S` with seed length `m`, such that:

1. `(L, S)` is not in AvgBPP. Every randomized errorless heuristic fails on this distribution.
2. The sampler `S` is weakly invertible by a polynomial-time inverter `A`.
3. That inverter `A` is itself weakly invertible.
4. The verifier `V` is also weakly invertible.

So the machinery that produces and checks the hard instances never yields cryptographic hardness, not even one level up.

## How it follows from the hypothesis
1. Lemma `weak_of_noOWF`: suppose no one-way function exists. Then every polynomial-time `F` is weakly invertible, with the inverter as the witness. Proof: the function `x ↦ F [x]` meets the first condition of `IsOneWay`, using `F` itself as the machine. So the second condition must fail. Pushing the negation through the quantifiers gives a polynomial-time `A`, a polynomial `q` and an exponent `c` such that, for every `N`, some `n ≥ N` with `n ≥ 1` has success probability at least `1/n^c`.
2. Unpack the first half of the hypothesis. This gives `L`, `S`, `m`, a verifier `V` with bound `p` placing `L` in NP, the fact that `S` runs in polynomial time, and the fact that `(L, S, m)` is not in AvgBPP.
3. Apply the lemma to the polynomial-time sampler `S`. This gives an inverter `A` that is polynomial time.
4. `A` is polynomial time, so applying the lemma again shows `A` is weakly invertible.
5. Apply the lemma to the verifier `V`.
6. Put the pieces together.

## Why the hypothesis is needed
Both halves are used.

- **The "NP is hard on average" half.** It is the only source of an NP language with a samplable distribution that beats every AvgBPP heuristic. No such object can be exhibited without a hypothesis: doing so would separate average-case complexity classes.
- **The "no one-way functions" half.** It is the only reason the polynomial-time machines `S`, `A` and `V` must have efficient inverters. In a world with one-way functions (Cryptomania or Minicrypt), the sampler of a hard distribution could itself be one-way.
- **Both halves at once.** The Result needs the two properties on the same objects: a hard distribution whose sampler is weakly invertible.

```lean
/-- `A` (with coin-length polynomial `q`) inverts the one-input function `x ↦ F [x]` with
success probability at least `1/n^c`, for some fixed `c` and infinitely many `n`. -/
def InvertedBy (F A : List (List Bool) → List Bool) (q : Polynomial ℕ) : Prop :=
  ∃ c : ℕ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
    1 / (n : ℝ) ^ c ≤ prob (n + q.eval n) (fun z =>
      F [A [unary n, F [z.take n], z.drop n]] = F [z.take n])

/-- Some probabilistic polynomial-time algorithm weakly inverts `x ↦ F [x]`. -/
def WeaklyInvertible (F : List (List Bool) → List Bool) : Prop :=
  ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ), PolyTime A ∧ InvertedBy F A q

def Result : Prop :=
  ∃ (L : Set (List Bool)) (S : List (List Bool) → List Bool) (m : Polynomial ℕ)
    (V : List (List Bool) → List Bool) (p : Polynomial ℕ),
    PolyTime V ∧ PolyTime S ∧
    (∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V [x, w] = [true]) ∧
    ¬ InAvgBPP L S m ∧
    (∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ),
        PolyTime A ∧ InvertedBy S A q ∧ WeaklyInvertible A) ∧
    WeaklyInvertible V
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH (NO):** `InvertedBy F A q` asks for an inverse of the one-input map `x ↦ F [x]`. But the sampler is really used as `S [unary n, s]` (two inputs), and the verifier as `V [x, w]`. So "the sampler is weakly invertible" in Result means inverting `S` on a list with one entry. That is not the sampling map, so it says nothing about recovering seeds from the hard instances. The same goes for `V`: Result inverts `x ↦ V [x]` with no witness slot, which has nothing to do with verification. The English talks about "the sampler" and "the verifier" being invertible, so it claims something Result doesn't say. The summary sentence, "the machinery that produces and checks the hard instances never yields cryptographic hardness, not even one level up", also goes further than Result: it only covers these three specific maps, and only weakly and infinitely often.
- **FROM_WILD (NO):** All the work is done by one lemma, `weak_of_noOWF`. It just unfolds definitions: "no OWF" negated becomes "every poly-time F is weakly invertible i.o.", which holds by the definition of `IsOneWay`. That lemma is used three times, on S, A and V. The NP-hard-on-average half is unpacked and passed straight through to the conclusion. The two halves never interact, so the claimed "both at once" link is only putting two facts side by side. Result is a weakening of Hypothesis plus three instances of the contrapositive of the OWF definition. The wild content is restated, not used.
- **NOVELTY (KNOWN):** "No OWF ⇒ every efficiently computable function is invertible i.o. with non-negligible probability" is the textbook negation of the definition. Inverting the sampler of a samplable distribution is the standard step in Impagliazzo–Levin-style arguments and in the Pessiland literature. Search: "Pessiland no one-way functions every polynomial-time function invertible infinitely often samplable distribution inverting sampler". Relevant results: Wee, "Finding Pessiland" (TCC'06) https://www.di.ens.fr/~wee/pubs/pessiland-tcc06.pdf ; Livne (ECCC 2009/143) https://eccc.weizmann.ac.il/report/2009/143/download ; Hirahara–Nanashima, "A Sharp Characterization of Pessiland" (ECCC 2026/052) https://eccc.weizmann.ac.il/report/2026/052/revision/1/download ; Impagliazzo's five worlds https://blog.computationalcomplexity.org/2004/06/impagliazzos-five-worlds.html. None of them states this exact packaging, because it adds nothing beyond the definitions.
- **Verdict:** not worth keeping.
