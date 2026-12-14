# A mirror world at least doubles the total squared gauge charge

- Hypothesis: #81 A mirror universe shares our space ([file](../../hypotheses/081-a-mirror-universe-shares-our-space.md), [Lean](../../formal/H081.lean))
- Date: 2026-12-14
- Status: REJECTED
- Lean: [081-a-mirror-world-at-least-doubles-the-total-squared-gauge-char-try3.lean](081-a-mirror-world-at-least-doubles-the-total-squared-gauge-char-try3.lean)

## Result

Square every coupling of every species to every gauge force and add them all up. Under the mirror hypothesis, this total is at least twice the same total taken over only the visible species and visible forces:

2 · Σ_{(p,f) ∈ ordinary × ordinaryForces} charge(p,f)² ≤ Σ_{(q,g) ∈ species × forces} charge(q,g)².

Sums of squared couplings over the charged spectrum appear in quantities such as one-loop gauge running coefficients and total scattering strengths. The result says the unseen sector carries at least as much coupling content as everything we see. It does not say which hidden pairs carry it. It holds for any charge assignment, including signed or uneven charges, and it does not depend on the abundances.

## How it follows from the hypothesis

1. Pair each visible coupling slot (p, f) with a hidden slot (σ p, τ f). This defines a map on ordinary × ordinaryForces.
2. σ is injective on ordinary species and τ is injective on ordinary forces, so the pairing is injective. Its image M therefore has the same number of slots as the visible block V.
3. The twin-charge clause charge(σ p, τ f) = charge(p, f) lets a sum over M be rewritten term by term as a sum over V. So the squared charges in M add up to the visible total.
4. M and V do not overlap. A twin σ p is never ordinary, so no slot in M has an ordinary first entry.
5. Both V and M lie inside species × forces. V does because the ordinary species and forces are contained in the full sets. M does because σ p is a species and τ f is a force.
6. Squares are nonnegative, so the sum over all of species × forces is at least the sum over V ∪ M. That sum equals the sum over V plus the sum over M, which is twice the visible total.

## Why the hypothesis is needed

Take a world with species {0, 1}, ordinary species {0}, a single force {0} that is ordinary, and charge(p, f) = 1 − p. The visible block contributes 1, so twice it is 2. The whole world also contributes only 1, because the dark species 1 is neutral and there is no hidden force. The inequality fails. Without a mirror copy of the visible charge spectrum, nothing forces the hidden sector to match the visible coupling content.

```lean
/-- The total squared gauge coupling of the whole world is at least twice the total squared
coupling of the visible block (ordinary species under ordinary forces). -/
def Result (w : World) : Prop :=
  2 * ∑ x ∈ w.ordinary ×ˢ w.ordinaryForces, w.charge x.1 x.2 ^ 2 ≤
    ∑ x ∈ w.species ×ˢ w.forces, w.charge x.1 x.2 ^ 2
```

## Check report (separate AI call)
MATCH: YES
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **Match.** The English formula is exactly Result. It is also correct that the result ignores abundances and holds for signed charges. The headline "at least doubles" fairly describes 2·visible ≤ total. The counterexample is valid: charge(p, f) = 1 − p gives a visible total of 1, so twice it is 2, but the whole world also totals 1, so the inequality fails.
- **From the wild part: no.** The wild claim is that mirror matter *is the dark matter* (`∑ abundance(σ p) = dmDensity`). That clause is never used. The mass clause isn't used either. Result needs only three things: σ and τ are injective, twins are non-ordinary, and charge(σ p, τ f) = charge(p, f). Those clauses *define* "a mirror copy of the visible charge table." The rest is bookkeeping with nonnegative squares: an injective copy of V, disjoint from V and contained in the full set, contributes the same sum again. So Result is a near-restatement of the twin-charge clause. It amounts to "a duplicated spectrum has a duplicated sum of squares." The Lean model's assumptions supply all the content. It doesn't depend on mirror matter being dark matter, or on anything physical about mirror worlds.
- **Physics.** In real mirror models, a mirror particle has zero charge under the ordinary forces and its mirror copy runs its own copy of the beta functions. That doubling of field content is the founding assumption of the Lee–Yang, Kobzarev–Okun–Pomeranchuk and Foot–Volkas models, not a consequence of them. The "at least" adds nothing: any extra hidden charge just adds nonnegative terms. Even the claim that this bears on "one-loop running coefficients" is wrong: mirror fields don't change the coefficients of the ordinary gauge groups. They only make the total over all gauge groups bigger.
- **Searches.** One search: "mirror matter twin sector doubles particle content gauge couplings sum of squared charges beta function". It didn't turn up this exact inequality, which is too trivial for anyone to write down. It did confirm that the mirror sector is a Z2 copy of the visible one with identical couplings. I'm calling it KNOWN because it is simply the defining property of mirror models.
- **Verdict: don't keep it.** It's a trivial consequence of the "copy" part of the definition, and it never touches the dark-matter or experimental claims.

Sources:
- [Mirror World and its Cosmological Consequences (hep-ph/0312335)](https://arxiv.org/pdf/hep-ph/0312335)
- [Mirror dark matter: Cosmology, galaxy structure and direct detection (1401.3965)](https://arxiv.org/pdf/1401.3965)
- [Breaking Mirror Twin Color (2004.10761)](https://arxiv.org/pdf/2004.10761)
- [Matter-Dark Matter Coincidence and Mirror World (2502.14981)](https://arxiv.org/pdf/2502.14981)
- [Beautiful Mirrors, Unification of Couplings (hep-ph/0308001)](https://arxiv.org/pdf/hep-ph/0308001)
