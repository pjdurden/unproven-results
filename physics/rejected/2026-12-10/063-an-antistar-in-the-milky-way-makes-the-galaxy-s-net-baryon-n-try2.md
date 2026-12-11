# An antistar in the Milky Way makes the galaxy's net baryon number undercount its stellar baryons by at least 2

- Hypothesis: #63 Antistars exist in our galaxy ([file](../../hypotheses/063-antistars-exist-in-our-galaxy.md), [Lean](../../formal/H063.lean))
- Date: 2026-12-10
- Status: REJECTED
- Lean: [063-an-antistar-in-the-milky-way-makes-the-galaxy-s-net-baryon-n-try2.lean](063-an-antistar-in-the-milky-way-makes-the-galaxy-s-net-baryon-n-try2.lean)

## Result
Add up the net baryon number B of every source inside the Milky Way. Also add up the absolute values |B| of those same sources, which counts every baryon and antibaryon in them. The first total plus 2 is at most the second total. So if you count the galaxy's stars using the conserved net baryon number alone, you get too little matter, and the shortfall is at least 2. In a matter-only galaxy the two totals are equal.

## How it follows from the hypothesis
1. The hypothesis gives a source s inside the Milky Way with B(s) < 0.
2. Because s is in the Milky Way, it belongs to the finite set of Milky Way sources (`mwSet`).
3. For every source t, |B(t)| − B(t) ≥ 0. So the sum over Milky Way sources of |B| − B is at least that one term: |B(s)| − B(s).
4. Since B(s) < 0, we have |B(s)| = −B(s). That makes the term equal to −2B(s). B is an integer, so B(s) ≤ −1 and the term is at least 2.
5. Split the sum into Σ|B| − ΣB. This gives ΣB + 2 ≤ Σ|B|.

## Why the hypothesis is needed
In `plainWorld` there is one ordinary star with B = 1, so both totals are 1, and 1 + 2 ≤ 1 is false. The converse also holds (`reverse`). If no Milky Way source had B < 0, then |B| = B for every one of them and the two totals would be equal. So the shortfall exists exactly when a Milky Way source has negative baryon number. The `inherit` field then says its birth domain has η < 0. In other words, the census shortfall is equivalent to the wild claim.

```lean
/-- The finite set of sources lying inside the Milky Way. -/
def mwSet (w : World) : Finset (Fin w.nSrc) :=
  Finset.univ.filter (fun s => ‖w.pos s‖ ≤ w.galRadius)

/-- Net (conserved) baryon number of the Milky Way's sources. -/
def netBaryon (w : World) : ℤ := ∑ s ∈ mwSet w, w.baryonNumber s

/-- Total count of baryons plus antibaryons in the Milky Way's sources. -/
def totalBaryon (w : World) : ℤ := ∑ s ∈ mwSet w, |w.baryonNumber s|

/-- The galaxy's net baryon number falls short of its total baryon count by at least 2. -/
def Result (w : World) : Prop := netBaryon w + 2 ≤ totalBaryon w
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:

**Match.** The main English sentence says what `Result` says: Σ_{MW} B + 2 ≤ Σ_{MW} |B|. Two parts of the prose go further than `Result`, though neither breaks the match. The line "in a matter-only galaxy the two totals are equal" refers to the converse (`reverse`), which `Result` does not state. The phrase "you get too little matter" treats an integer baryon count as if it were matter or mass, but the `mass` field is never used. I'd strike both lines.

**From wild: no.** This adds nothing to the hypothesis.
- **What it actually uses.** The proof needs only one fact: some source in the Milky Way has an integer `baryonNumber` < 0. It then applies the fact that x ≤ |x| for every term, and that x < 0 with x an integer gives |x| − x = −2x ≥ 2. That is elementary arithmetic on integer sums. The physics content of the wild claim is never touched: surviving antimatter domains, patchy baryogenesis, η < 0, annihilation luminosity, and the antihelium flux all go unused. The η < 0 conjunct is redundant anyway, because the `inherit` modelling assumption already makes it equivalent to B < 0.
- **It's a restatement.** The write-up itself admits the result is *equivalent* to the hypothesis ("the census shortfall is equivalent to the wild claim"). "Some term is negative" ⇔ "Σx < Σ|x|" is a tautology about sums of integers. Renaming it a "census shortfall" makes no physical prediction. It doesn't touch any observable that Fermi or AMS-02 could test, such as γ-ray flux or the antihelium-to-helium ratio.
- **The physics framing is also off.** "Net baryon number undercounts stellar baryons" is just the definition of net versus gross baryon number. Nobody estimates stellar mass from net baryon number, so no real census is shown to be biased.

**Novelty: known.** It follows from |x| ≥ x and the textbook distinction between net and total baryon number. I searched for antistar, net-baryon and antimatter-domain constraints. The literature works with gamma-ray, CMB/BBN and antihelium observables, not this identity, because the identity has no content.

**Verdict:** discard it. It's a trivial algebraic restatement of the hypothesis, with no physical consequence.

Sources:
- [Dupourqué et al. 2021, arXiv:2103.10073](https://www.arxiv.org/pdf/2103.10073)
- [Antimatter in the universe and laboratory, arXiv:1411.2280](https://arxiv.org/pdf/1411.2280)
- [Matter and Antimatter in the Universe, arXiv:1204.4186](https://arxiv.org/pdf/1204.4186)
- [Antimatter as a probe for physical processes in the early Universe, astro-ph/0111524](https://arxiv.org/pdf/astro-ph/0111524)
- [Antimatter Regions in the Early Universe and BBN, astro-ph/0006448](https://arxiv.org/pdf/astro-ph/0006448)
- [astro-ph/0702350](https://web3.arxiv.org/pdf/astro-ph/0702350v2)
