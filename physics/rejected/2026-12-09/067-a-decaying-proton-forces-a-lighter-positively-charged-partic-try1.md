# A decaying proton forces a lighter positively charged particle and a finite proton lifetime

- Hypothesis: #67 Protons decay ([file](../../hypotheses/067-protons-decay.md), [Lean](../../formal/H067.lean))
- Date: 2026-12-09
- Status: REJECTED
- Lean: [067-a-decaying-proton-forces-a-lighter-positively-charged-partic-try1.lean](067-a-decaying-proton-forces-a-lighter-positively-charged-partic-try1.lean)

## Result
In any World where protons decay with baryon-number violation, two things hold. The proton has a strictly positive total decay width, so its mean lifetime 1/Γ is finite. There is also a particle species with positive electric charge that is strictly lighter than the proton. So the proton cannot be the lightest positively charged particle. A world where it is (for example, one with no positron-like state) cannot have proton decay. This is why every proton decay mode must contain something like a positron, an antimuon or a charged meson lighter than 938.272 MeV.

## How it follows from the hypothesis
1. From the Hypothesis, pick a channel F in the channel set whose proton decay rate is positive.
2. The total width is a sum of nonnegative rates over the channels, and F is one of those channels. So the width is at least rate(p → F) > 0.
3. By charge conservation, the charges of the products in F sum to the proton's charge, which is 1. That sum is positive.
4. A finite multiset of integers with positive sum has a positive element (proved by induction on the multiset). So some product b in F has charge(b) > 0.
5. Masses are nonnegative, so any single member of a multiset of masses is at most the total (proved by induction, using a nonnegativity lemma for sums). So mass(b) ≤ sum of the masses in F.
6. By the kinematic condition, the masses in F sum to less than the proton's mass. So mass(b) < m_p.

## Why the hypothesis is needed
Take a world containing only the proton, with no decay channels and all rates zero. It satisfies every modelling assumption. Its width is 0, and the only positively charged species is the proton itself, which is not lighter than itself. So Result fails there.

```lean
/-- The proton has a finite lifetime (positive total width), and some positively charged
species is strictly lighter than the proton. -/
def Result (w : World) : Prop :=
  0 < width w w.proton ∧ ∃ b : Fin w.n, 0 < w.charge b ∧ w.mass b < w.mass w.proton
```

## Check report (separate AI call)
MATCH: NO
FROM_WILD: NO
NOVELTY: KNOWN
NOTES:
- **MATCH:** The English says more than Result does. Result only says that some positively charged species lighter than the proton exists somewhere in the world. The English adds that "every proton decay mode must contain something like a positron, an antimuon or a charged meson." That is a claim about every channel, and Result says nothing about channels. Calling 1/Γ the "mean lifetime" is just interpretation and is fine. The other overreach is the line "this is why…".
- **FROM_WILD:** Baryon-number violation, the part that makes the hypothesis wild, is never used. The proof needs only three things: one channel with a positive proton rate, the charge-conservation assumption and the kinematic assumption. Any proton decay at all gives the same Result, including a baryon-conserving one in a world that has a lighter baryon. The first part, Tendsto survival → 0, already forces width > 0 on its own, and the ∃-channel part does too. So the hypothesis is used only to pick one positive-rate channel. After that, Result follows from the modelling assumptions plus trivial lemmas about multisets: positive sum implies a positive element, and one nonnegative element is at most the total. The non-trivial physics is just this: "a decay that conserves charge and energy needs a lighter charged product." That is textbook material.
- **NOVELTY:** This is standard textbook reasoning, the same argument that explains why the electron is stable as the lightest charged particle. Wikipedia and HyperPhysics both say charge and energy allow p → e⁺ + γ/π⁰ and that only baryon number forbids it. That is exactly why the positron is the canonical product of proton decay. Search: "proton decay requires lighter positively charged particle charge conservation positron…".
  - [Proton decay – Wikipedia](https://en.wikipedia.org/wiki/Proton_decay)
  - [HyperPhysics: Conservation of Baryon Number](https://hyperphysics.phy-astr.gsu.edu/hbase/Astro/wcbar.html)
  - [ar5iv physics/9802048](https://ar5iv.arxiv.org/html/physics/9802048)
- **Verdict:** Don't keep it. The result is trivial, it doesn't actually depend on the wild part of the hypothesis, and the English claims more than Result says.
