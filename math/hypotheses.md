# 100 wild unproved hypotheses in mathematics

As of 2026-11-24. Markers: [theorem: conditional result known] means the consequence is a known implication or follows directly from the claim; [speculative] means a guess at what would follow. Why-wild lines are opinion.

Screening: 2026 saw a wave of claimed resolutions, many AI-generated and not yet accepted. Candidates were checked against https://en.wikipedia.org/wiki/List_of_mathematical_discoveries_made_with_artificial_intelligence , https://github.com/openai/math/blob/main/CONTENTS.md , https://vibemathed.com and https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics . Items whose full statement has a pending claimed resolution there (for example RH and Dirichlet GRH, Navier-Stokes, Unique Games) were left out. Open means no accepted resolution and no pending full-resolution claim was found, not a guarantee that none exists.

## Number theory

**1. abc conjecture** (Oesterle and Masser, 1985)
- Claim: For every eps > 0 only finitely many coprime positive integers with a + b = c satisfy c > rad(abc)^(1+eps).
- Why wild: Addition alone would nearly forbid three related numbers from all being built out of few primes.
- If true: The Mordell conjecture follows directly (Elkies), and the Erdos-Ulam problem has a negative answer (Pasten). [theorem: conditional result known]
- Status: disputed claim: Mochizuki claims a proof via IUT; a July 2026 formalization project report still suspends judgment, https://ncatlab.org/nlab/files/LANAProject-Report-July2026.pdf
- Source: https://en.wikipedia.org/wiki/Abc_conjecture ; https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Ulam_problem

**2. Schanuel's conjecture** (Schanuel)
- Claim: If z1,...,zn are complex numbers linearly independent over Q, then Q(z1,...,zn,e^z1,...,e^zn) has transcendence degree at least n over Q.
- Why wild: One line would settle nearly every transcendence question about exp and log at once.
- If true: The first-order theory of the real field with exponentiation is decidable (Macintyre and Wilkie), and e and pi are algebraically independent. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Schanuel's_conjecture

**3. Kontsevich-Zagier period conjecture** (Kontsevich, Zagier)
- Claim: Whenever two integral representations define the same period, one can be turned into the other using only additivity, change of variables and the Newton-Leibniz formula, with all data algebraic.
- Why wild: It says numerical coincidences between integrals never happen without an elementary geometric reason.
- If true: There would be a route to an equality test for periods, as already exists for algebraic numbers. [speculative]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Period_(number_theory)

**4. Grand Riemann hypothesis beyond Dirichlet L-functions** (proposer not attributed here)
- Claim: Every nontrivial zero of every automorphic L-function, not only Dirichlet L-functions, has real part 1/2.
- Why wild: It extends perfect square-root cancellation from primes to every automorphic object.
- If true: Primes, class groups and coefficients of automorphic forms would all have essentially optimal error terms. [speculative]
- Status: open for general automorphic L-functions; only the Dirichlet case is covered by the November 2026 Alpoge Lean proof, https://en.wikipedia.org/wiki/Millennium_Prize_Problems
- Source: https://en.wikipedia.org/wiki/Grand_Riemann_hypothesis

**5. Linear independence of zeta zeros** (proposer not attributed here)
- Claim: The positive ordinates of the nontrivial zeros of the Riemann zeta function are linearly independent over the rationals.
- Why wild: The zeros would carry no arithmetic relation among themselves whatsoever.
- If true: The normalized Mertens function M(x)/sqrt(x) is unbounded in both directions (Ingham). [theorem: conditional result known]
- Status: open.
- Source: https://arxiv.org/pdf/1209.3843

**6. Elliott-Halberstam conjecture** (Elliott and Halberstam, 1968)
- Claim: For every theta < 1 and A > 0, the sum over q <= x^theta of the maximal error in the count of primes up to x in reduced classes mod q is O(x/(log x)^A).
- Why wild: It is stronger on average than GRH can give for individual moduli, whose limit is theta = 1/2.
- If true: There are infinitely many pairs of consecutive primes differing by at most 12 (Maynard). [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Elliott%E2%80%93Halberstam_conjecture

**7. Schinzel's hypothesis H** (Schinzel)
- Claim: Any finite set of irreducible integer polynomials with positive leading coefficients and no fixed prime divisor of their product is simultaneously prime at infinitely many integers.
- Why wild: Every prime pattern not killed by an obvious congruence would occur infinitely often.
- If true: There are infinitely many twin primes. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Schinzel's_hypothesis_H

**8. Cramer's prime gap conjecture (big-O form)** (Cramer, 1936)
- Claim: Consecutive primes satisfy p(n+1) - p(n) = O((log p(n))^2).
- Why wild: It caps all prime deserts at a size exponentially smaller than anything provable.
- If true: Testing successive integers finds a prime of n digits deterministically in polynomial time (combine with polynomial-time primality testing). [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Cram%C3%A9r's_conjecture

**9. All irrational algebraic numbers are normal** (Borel, 1950)
- Claim: Every irrational algebraic number is normal in every integer base b >= 2.
- Why wild: The digits of sqrt(2) would contain every finite text with the exact random frequency, yet no irrational algebraic number is known normal in any base.
- If true: Every finite string occurs infinitely often, with its expected frequency, in the decimal expansion of sqrt(2). [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Normal_number

**10. Vojta's main conjecture** (Vojta)
- Claim: For a smooth projective variety X over a number field, normal crossings divisor D, ample A and eps > 0, the sum over finitely many places of local heights for D plus h_K is at most eps*h_A + O(1) outside a proper Zariski-closed set.
- Why wild: It transplants Nevanlinna theory of holomorphic curves to rational points.
- If true: It contains the Bombieri-Lang conjecture for varieties of general type. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Vojta's_conjecture

**11. Bombieri-Lang conjecture** (Bombieri, Lang)
- Claim: Rational points on a variety of general type over a number field are not Zariski dense.
- Why wild: Pure geometry would dictate where rational solutions can live.
- If true: The number of rational points on a genus g >= 2 curve over a degree d number field is bounded by a constant depending only on g and d (Caporaso, Harris, Mazur, Pacelli). [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Bombieri%E2%80%93Lang_conjecture

**12. Full Birch and Swinnerton-Dyer conjecture** (Birch and Swinnerton-Dyer)
- Claim: For every elliptic curve over Q, the order of vanishing of L(E,s) at s = 1 equals the rank, with the leading coefficient given by the predicted formula.
- Why wild: An analytic function would count rational points it was never told about.
- If true: Every positive integer congruent to 5, 6 or 7 mod 8 is the area of a right triangle with rational sides. [theorem: conditional result known]
- Status: open in general; OpenAI claims the full formula in Selmer coranks 0 and 1 (2026), https://github.com/openai/math/blob/main/CONTENTS.md
- Source: https://en.wikipedia.org/wiki/Birch_and_Swinnerton-Dyer_conjecture

**13. All but finitely many elliptic curves have rank at most 21** (Park, Poonen, Voight, Wood)
- Claim: Only finitely many elliptic curves over Q have rank greater than 21.
- Why wild: Experts have no consensus on boundedness, and individual curves of rank at least 32 are now known.
- If true: Ranks of elliptic curves over Q are uniformly bounded. [theorem: conditional result known]
- Status: open.
- Source: https://arxiv.org/abs/1602.01431

**14. An odd perfect number exists** (proposer not attributed here)
- Claim: There is an odd integer N equal to the sum of its proper divisors.
- Why wild: It is the contrarian side of a question going back centuries, and any example exceeds 10^1500.
- If true: The classification of perfect numbers through Mersenne primes is incomplete, with at least one monster outside it. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Perfect_number

**15. Some aliquot sequence diverges** (Guy and Selfridge)
- Claim: Some iteration of n -> (sum of proper divisors of n) is unbounded.
- Why wild: It says a simple deterministic map escapes to infinity although its start may be tiny, against the Catalan-Dickson conjecture.
- If true: The Catalan-Dickson conjecture is false. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Aliquot_sequence

**16. F4 is the last Fermat prime** (proposer not attributed here)
- Claim: 2^(2^n) + 1 is composite for every n > 4.
- Why wild: A doubly exponential sequence starts with five primes and then never produces another.
- If true: Regular polygons with an odd number of sides that can be built with straightedge and compass form a finite list, the products of distinct known Fermat primes. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Fermat_number

**17. Lehmer's conjecture** (Lehmer, 1933)
- Claim: There is mu > 1 such that every integer polynomial has Mahler measure equal to 1 or at least mu.
- Why wild: A forbidden gap in algebraic complexity would exist, and the record 1.17628... may already be optimal.
- If true: The possible entropies of ergodic automorphisms of compact metrizable abelian groups form a countable set rather than all of (0, infinity] (Lind). [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Lehmer's_conjecture

**18. Littlewood conjecture** (Littlewood)
- Claim: For all real a and b, liminf over n of n*||n a||*||n b|| equals 0, where ||.|| is distance to the nearest integer.
- Why wild: It is known except on a set of Hausdorff dimension zero, and yet is not known for all pairs.
- If true: The full rigidity picture for higher-rank diagonal actions would gain its simplest arithmetic instance. [speculative]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Littlewood_conjecture

**19. A dense rational-distance set exists** (Ulam, Erdos)
- Claim: There is a dense subset of the plane all of whose pairwise distances are rational.
- Why wild: One picture in the plane would topple the main conjectures of Diophantine geometry.
- If true: Both the Bombieri-Lang and the abc conjectures are false. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Ulam_problem

**20. Infinitely many real quadratic fields of class number one** (Gauss)
- Claim: Infinitely many real quadratic fields have class number one.
- Why wild: Unique factorization would recur forever, although we cannot even prove infinitely many number fields of any degree have it.
- If true: Infinitely many real quadratic discriminants would have a fundamental unit of near maximal size. [speculative]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Class_number_problem

**21. Fontaine-Mazur conjecture** (Fontaine and Mazur, 1995)
- Claim: Every irreducible p-adic Galois representation of Q that is ramified at finitely many primes and potentially semistable at p comes from algebraic geometry, up to Tate twist.
- Why wild: A local condition at p would force a global geometric origin.
- If true: Galois representations satisfying the local conditions could be classified by motives. [speculative]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Fontaine%E2%80%93Mazur_conjecture

**22. Langlands functoriality over number fields** (Langlands)
- Claim: Every homomorphism of L-groups of reductive groups over number fields induces a transfer of automorphic representations compatible with L-functions.
- Why wild: All of number theory and harmonic analysis would be one system of dictionaries.
- If true: Reciprocity, the case of a trivial group, implies the Artin holomorphy conjecture, given entireness for cuspidal L-functions. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Langlands_program ; https://en.wikipedia.org/wiki/Artin_L-function

**23. Zilber-Pink conjecture** (Zilber, Pink)
- Claim: A subvariety of a mixed Shimura or semiabelian variety contains only finitely many maximal atypical intersections with special subvarieties.
- Why wild: It claims every unlikely coincidence of special points has a structural cause.
- If true: It implies Mordell-Lang and Manin-Mumford for semiabelian varieties and Andre-Oort for Shimura varieties. [theorem: conditional result known]
- Status: open in general; OpenAI claims the abelian case and some Siegel threefold cases, https://github.com/openai/math/blob/main/CONTENTS.md
- Source: https://en.wikipedia.org/wiki/Zilber%E2%80%93Pink_conjecture

**24. Montgomery pair correlation conjecture** (Montgomery, 1973)
- Claim: The normalized spacings between pairs of zeta zeros have density 1 - (sin(pi u)/(pi u))^2.
- Why wild: Zeros of zeta would repel exactly as energy levels of random Hermitian matrices do.
- If true: A spectral operator behind the zeros would have to break time-reversal symmetry. [speculative]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Montgomery's_pair_correlation_conjecture

**25. An odd covering system exists** (Erdos and Selfridge)
- Claim: There is a finite covering of the integers by congruence classes whose moduli are distinct, odd and greater than 1.
- Why wild: It asserts the opposite of the Erdos-Selfridge belief, and one finite list would settle it.
- If true: Some modulus is divisible by 3 (Hough and Nielsen) and the moduli are not all squarefree (Balister, Bollobas, Morris, Sahasrabudhe, Tiba). [theorem: conditional result known]
- Status: open.
- Source: https://www.erdosproblems.com/7

**26. Second Hardy-Littlewood conjecture** (Hardy and Littlewood, 1923)
- Claim: For all x, y >= 2, pi(x + y) <= pi(x) + pi(y).
- Why wild: It says no interval is ever richer in primes than the first one, and it contradicts the prime tuples conjecture from the same authors.
- If true: The first Hardy-Littlewood (prime k-tuples) conjecture is false. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Second_Hardy%E2%80%93Littlewood_conjecture

## Algebra and algebraic geometry

**27. Hodge conjecture** (Hodge)
- Claim: On every smooth complex projective variety, every rational (p,p) cohomology class is a rational combination of classes of algebraic subvarieties.
- Why wild: A condition visible only to analysis would manufacture algebraic equations.
- If true: The Lefschetz and Kunneth standard conjectures and conjecture D hold in characteristic zero. [theorem: conditional result known]
- Status: open in general; OpenAI claims the case of CM abelian varieties, and withdrew three other Hodge manuscripts, https://github.com/openai/math/blob/main/history.md
- Source: https://en.wikipedia.org/wiki/Standard_conjectures_on_algebraic_cycles

**28. Tate conjecture** (Tate, 1963)
- Claim: For a smooth projective variety over a finitely generated field, Galois-invariant l-adic classes are spanned over Q_l by algebraic cycles.
- Why wild: Symmetry under Galois would be enough to summon a subvariety.
- If true: In characteristic 0 it implies semisimplicity of the Galois representations on cohomology (Moonen). [theorem: conditional result known]
- Status: open in general; OpenAI claims abelian varieties over finite fields.
- Source: https://en.wikipedia.org/wiki/Tate_conjecture

**29. Grothendieck standard conjectures** (Grothendieck)
- Claim: The Lefschetz-type and Hodge-type standard conjectures hold for algebraic cycles on smooth projective varieties over every field.
- Why wild: One statement about cycles would make all cohomology theories shadows of a single object.
- If true: Pure motives form a semisimple abelian category, and the hardest Weil conjecture follows formally. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Standard_conjectures_on_algebraic_cycles

**30. Inverse Galois problem, positive answer** (proposer not attributed here)
- Claim: Every finite group is the Galois group of some Galois extension of Q.
- Why wild: Every finite symmetry would already be hidden inside rational polynomials.
- If true: Every remaining finite group, including each unrealized small simple group, would have an explicit polynomial awaiting discovery. [speculative]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Inverse_Galois_problem

**31. Shafarevich freeness conjecture** (Shafarevich)
- Claim: The absolute Galois group of the maximal abelian extension of Q is a free profinite group.
- Why wild: After adding all roots of unity, the symmetries of algebraic numbers would obey no relations.
- If true: Every finite group is a Galois group over the maximal abelian extension of Q (immediate from freeness of infinite rank). [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Absolute_Galois_group

**32. Grothendieck-Teichmuller equality** (proposer not attributed here)
- Claim: The natural map from the absolute Galois group of Q into the profinite Grothendieck-Teichmuller group is an isomorphism.
- Why wild: Arithmetic symmetry would be defined by a few equations about braids.
- If true: The group of all symmetries of algebraic numbers would have a purely topological presentation. [speculative]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Grothendieck%E2%80%93Teichm%C3%BCller_group

**33. Section conjecture over number fields** (Grothendieck)
- Claim: For a smooth projective curve of genus at least 2 over a number field, rational points correspond bijectively to conjugacy classes of sections of its arithmetic fundamental group sequence.
- Why wild: Solving equations would become pure group theory.
- If true: Deciding the existence of rational points would reduce to splitting an exact sequence of profinite groups. [speculative]
- Status: open over number fields; OpenAI claims the p-adic version and the modular curves X_0(N) over Q, https://github.com/openai/math/blob/main/CONTENTS.md
- Source: https://en.wikipedia.org/wiki/Section_conjecture

**34. Andrews-Curtis conjecture fails** (Andrews and Curtis posed the original, 1965)
- Claim: Some balanced presentation of the trivial group cannot be reduced to the trivial presentation by Andrews-Curtis moves.
- Why wild: The original conjecture is widely believed false, yet no counterexample has been certified.
- If true: The Zeeman conjecture is false, since it implies Andrews-Curtis. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Andrews%E2%80%93Curtis_conjecture

**35. Plane Jacobian conjecture** (Keller, 1939)
- Claim: Every polynomial map of C^2 with constant nonzero Jacobian determinant has a polynomial inverse.
- Why wild: It fails in every dimension above 2 since 2026, so dimension 2 would be a lone island of rigidity.
- If true: Any noninvertible Keller map must involve at least three variables. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Jacobian_conjecture

**36. Homological mirror symmetry** (Kontsevich, 1994)
- Claim: For mirror Calabi-Yau manifolds X and Y, the derived category of coherent sheaves on X is equivalent to the derived Fukaya category of Y.
- Why wild: Complex algebra on one space would equal symplectic topology on a different space.
- If true: Counts of holomorphic curves would become derivable from pure algebra in every mirror pair. [speculative]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Homological_mirror_symmetry

**37. Resolution of singularities in characteristic p** (proposer not attributed here)
- Claim: Every variety over a field of positive characteristic, in every dimension, admits a proper birational map from a smooth variety.
- Why wild: Hironaka settled characteristic 0 in 1964, but the known methods break already in dimension 4.
- If true: Many theorems of birational geometry known only over the complex numbers would lose their main obstruction in characteristic p. [speculative]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Resolution_of_singularities

**38. Monster manifold** (Hirzebruch)
- Claim: There is a 24-dimensional closed smooth string manifold M with A-hat genus 1 and vanishing twisted genus A-hat(M, TM), on which the Monster group acts by diffeomorphisms.
- Why wild: The largest sporadic group would be the symmetry of an actual shape.
- If true: Moonshine characters would be explained as equivariant elliptic genera of M. [speculative]
- Status: open (the manifold exists; the Monster action is the open part).
- Source: https://www.math.uwaterloo.ca/~amilivoj/rationalHirzebruchmanifold.pdf ; https://arxiv.org/pdf/1911.10534

## Geometry and topology

**39. An exotic 4-sphere exists** (proposer not attributed here)
- Claim: There is a smooth closed 4-manifold homeomorphic but not diffeomorphic to the 4-sphere.
- Why wild: In the dimension of spacetime even the simplest closed space would have rival calculus structures.
- If true: The smooth and the PL four-dimensional Poincare conjectures both fail. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Generalized_Poincar%C3%A9_conjecture

**40. Slice-ribbon conjecture** (Fox)
- Claim: Every smoothly slice knot in the 3-sphere bounds a ribbon disk.
- Why wild: Any disk in four dimensions could be replaced by one with no local maxima.
- If true: Sliceness could be certified by a purely three-dimensional picture. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Ribbon_knot

**41. Novikov conjecture** (Novikov, 1965)
- Claim: For every discrete group, all higher signatures of closed oriented manifolds with that fundamental group are homotopy invariants.
- Why wild: Delicate curvature-type numbers would not notice any change except homotopy type.
- If true: Index-theoretic obstructions would constrain curvature on manifolds with arbitrary fundamental group. [speculative]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Novikov_conjecture

**42. Hopf sign conjecture** (Hopf)
- Claim: A compact 2d-dimensional Riemannian manifold with negative sectional curvature has Euler characteristic of sign (-1)^d, and one with positive curvature has positive Euler characteristic.
- Why wild: Local bending would fix a global counting number in all even dimensions.
- If true: Compact even-dimensional manifolds with zero Euler characteristic could have neither strictly positive nor strictly negative curvature. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Hopf_conjectures

**43. S2 x S2 has no positive curvature** (Hopf)
- Claim: The product of two 2-spheres carries no Riemannian metric of positive sectional curvature.
- Why wild: It is one of the simplest four-manifolds, and its curvature possibilities are still unknown.
- If true: Positive curvature would detect product structure even in this simplest simply connected case. [speculative]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Hopf_conjectures

**44. Whitehead asphericity conjecture** (Whitehead, 1941)
- Claim: Every connected subcomplex of a two-dimensional aspherical CW complex is aspherical.
- Why wild: Deleting cells could never create spherical holes.
- If true: The Eilenberg-Ganea conjecture is false (Bestvina and Brady). [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Whitehead_conjecture

**45. Zeeman collapsibility conjecture** (Zeeman)
- Claim: If K is a finite contractible 2-dimensional complex, some subdivision of K x [0,1] is collapsible.
- Why wild: It is a purely combinatorial statement strong enough to contain the three-dimensional Poincare conjecture.
- If true: The Andrews-Curtis conjecture holds. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Zeeman_conjecture

**46. Inscribed square conjecture** (Toeplitz, 1911)
- Claim: Every Jordan curve in the plane contains the four vertices of some square.
- Why wild: It remains open for rough curves even though the curve can be drawn by a child.
- If true: Arbitrarily fractal boundaries would obey a rigid Euclidean constraint. [speculative]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Inscribed_square_problem

**47. 11/8 conjecture** (proposer not attributed here)
- Claim: A closed smooth spin 4-manifold with nonzero intersection form satisfies b_2 >= (11/8)|signature|.
- Why wild: Smooth four-dimensional life would begin exactly at the K3 surface.
- If true: Together with existing constructions it would close the gap in which even indefinite forms are realized by simply connected smooth 4-manifolds. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/4-manifold

**48. The Jones polynomial detects the unknot** (proposer not attributed here)
- Claim: A knot whose Jones polynomial equals 1 is the unknot.
- Why wild: A single polynomial would see knottedness perfectly, as its categorification is known to do.
- If true: Equality of one computable polynomial with 1 decides unknottedness. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Jones_polynomial

**49. Ulam's packing conjecture** (Ulam)
- Claim: Among all convex bodies in three-space, the ball has the smallest maximal packing density.
- Why wild: The most symmetric body would be the worst one to ship.
- If true: Every convex body could be packed with density at least pi/sqrt(18), about 0.7405. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Ulam's_packing_conjecture

**50. Vassiliev invariants classify knots** (proposer not attributed here)
- Claim: Two knots in the 3-sphere with the same finite type invariants of all orders are isotopic.
- Why wild: An infinite list of perturbative numbers would capture all knotting, though it is not even known to detect the unknot.
- If true: The Kontsevich integral is a complete knot invariant. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Finite_type_invariant

## Analysis, PDE and mathematical physics

**51. Invariant subspaces on Hilbert space always exist** (proposer not attributed here)
- Claim: Every bounded linear operator on a separable infinite-dimensional complex Hilbert space has a nontrivial closed invariant subspace.
- Why wild: Banach-space counterexamples exist, so Hilbert space would be special for a reason nobody knows.
- If true: Every operator would admit at least one step of triangularization. [theorem: conditional result known]
- Status: disputed claim: Enflo's 2023 preprint asserts it but no acceptance was found and Wikipedia still lists it as open, https://arxiv.org/pdf/2305.15442.pdf
- Source: https://en.wikipedia.org/wiki/Invariant_subspace_problem

**52. Yang-Mills mass gap** (proposer not attributed here)
- Claim: For every compact simple gauge group, a nontrivial quantum Yang-Mills theory on R^4 exists and has a mass gap Delta > 0.
- Why wild: A theory of massless classical waves would have no quantum excitation lighter than a fixed mass.
- If true: The lightest particle of pure gauge theory is rigorously massive. [theorem: conditional result known]
- Status: open; an October 2026 OpenAI announcement concerns existence only, not the mass gap.
- Source: https://en.wikipedia.org/wiki/Yang%E2%80%93Mills_existence_and_mass_gap

**53. Weak cosmic censorship** (Penrose, 1969)
- Claim: For generic asymptotically flat vacuum initial data, no singularity of the Einstein evolution is visible from infinity.
- Why wild: Nature would hide every generic breakdown of general relativity, although special naked singularities have been built.
- If true: Physics outside black holes would never meet a generic singularity. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Cosmic_censorship_hypothesis

**54. Strong cosmic censorship (weak-solution form)** (Penrose, Christodoulou)
- Claim: For generic initial data, the maximal Cauchy development of Einstein vacuum spacetime cannot be extended even as a weak solution (locally square-integrable Christoffel symbols).
- Why wild: Determinism would survive only because spacetime tears itself apart at inner horizons; the continuous-metric version was disproved by Dafermos and Luk.
- If true: General relativity is generically deterministic at this regularity. [theorem: conditional result known]
- Status: open; OpenAI claims a proof only near two-ended Kerr data, https://github.com/openai/math/blob/main/CONTENTS.md
- Source: https://web.math.princeton.edu/~dafermos/research/structure-of-singularities/strong-cosmic-censorship.html ; https://en.wikipedia.org/wiki/Cosmic_censorship_hypothesis

**55. Quantum unique ergodicity** (Rudnick and Sarnak, 1994)
- Claim: On a compact manifold of negative curvature, all high-frequency Laplace eigenfunctions equidistribute in phase space.
- Why wild: Not one exceptional quantum state could remember a classical periodic orbit.
- If true: Scarring by a positive fraction of mass on periodic orbits is impossible in negative curvature. [theorem: conditional result known]
- Status: open.
- Source: https://arxiv.org/pdf/2606.12098

**56. Fuglede conjecture in dimensions 1 and 2** (Fuglede, 1974)
- Claim: A measurable set of finite positive measure in R or R^2 has an orthogonal basis of exponentials exactly when it tiles by translations.
- Why wild: Music and floor tiling would be the same property, but only in low dimension.
- If true: In the plane, translational tiling could be tested by Fourier analysis. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Fuglede's_conjecture

**57. Erdos similarity conjecture** (Erdos)
- Claim: For every infinite set A of reals there is a measurable set of positive measure containing no affine copy x + tA with t nonzero.
- Why wild: No infinite pattern, however fast it shrinks, would be unavoidable in measure.
- If true: Every uncountable Cantor set, however thin, fails to be universal in measure. [theorem: conditional result known]
- Status: open; a 2026 preprint and an OpenAI manuscript cover geometric cases, https://arxiv.org/pdf/2607.03584
- Source: https://arxiv.org/pdf/2412.11062

## Combinatorics

**58. Union-closed sets conjecture** (Frankl, 1979)
- Claim: Every finite union-closed family of sets, other than the one containing only the empty set, has an element in at least half of the sets.
- Why wild: A one-line closure condition would force a popular element.
- If true: Its lattice-theoretic form holds: every nontrivial finite lattice has a join-irreducible element with at most half of the elements above it. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Union-closed_sets_conjecture

**59. Sunflower conjecture** (Erdos and Rado, 1960)
- Claim: For each r there is a constant C(r) such that any family of more than C(r)^k sets of size k contains r sets with identical pairwise intersections.
- Why wild: Factorially large disorder would collapse to single-exponential disorder.
- If true: Bounds in many structural arguments that find sunflowers would improve to single exponential. [speculative]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Sunflower_(mathematics)

**60. Erdos-Hajnal conjecture** (Erdos and Hajnal)
- Claim: For every graph H there is delta > 0 such that every n-vertex graph with no induced H has a clique or independent set of size at least a constant times n^delta.
- Why wild: Forbidding any one small pattern would push Ramsey behavior from logarithmic to polynomial.
- If true: Every H-free graph contains a perfect induced subgraph of polynomial size. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Hajnal_conjecture

**61. Reconstruction conjecture** (Kelly, Ulam)
- Claim: Every finite simple graph on at least 3 vertices is determined up to isomorphism by the multiset of its one-vertex-deleted subgraphs.
- Why wild: Losing any one vertex in every possible way would lose no information.
- If true: Every graph invariant is determined by the deck. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Reconstruction_conjecture

**62. Tutte 5-flow conjecture** (Tutte)
- Claim: Every bridgeless graph has a nowhere-zero 5-flow.
- Why wild: Five values would suffice to run a current through every bridgeless network.
- If true: By flow-coloring duality, it extends the planar five-color phenomenon to all bridgeless graphs. [speculative]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Nowhere-zero_flow

**63. Lonely runner conjecture** (Wills, 1967)
- Claim: If k runners with distinct constant speeds start together on a unit circular track, each is at some time at distance at least 1/k from all the others.
- Why wild: Every runner gets maximal solitude, yet only up to 13 runners are known.
- If true: The corresponding view-obstruction problem is solved in every dimension. [speculative]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Lonely_runner_conjecture

**64. The degree-57 Moore graph exists** (proposer not attributed here)
- Claim: There is a graph of girth 5, diameter 2, degree 57 and 3250 vertices.
- Why wild: The last possible such graph would exist but with strangely little symmetry.
- If true: It is not vertex-transitive, since its automorphism group has order at most 375. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Moore_graph

**65. Prime power conjecture for projective planes** (proposer not attributed here)
- Claim: Every finite projective plane has prime power order.
- Why wild: Pure incidence axioms would force the arithmetic of finite fields.
- If true: There is no projective plane of order 12. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Projective_plane

**66. The plane needs seven colors** (proposer not attributed here)
- Claim: Every coloring of the Euclidean plane with six colors has two points at distance 1 with the same color.
- Why wild: The trivial hexagon coloring from the start would be unbeatable.
- If true: Some finite unit distance graph has chromatic number 7 (de Bruijn and Erdos, using choice). [theorem: conditional result known]
- Status: open; OpenAI claims a proof that five colors do not suffice, leaving 6 or 7, https://github.com/openai/math/blob/main/CONTENTS.md
- Source: https://en.wikipedia.org/wiki/Hadwiger%E2%80%93Nelson_problem

**67. Erdos-Turan conjecture on additive bases** (Erdos and Turan, 1941)
- Claim: If every sufficiently large integer is a sum of two elements of A, then the number of such representations is unbounded.
- Why wild: Perfectly even coverage by pair sums would be impossible.
- If true: No basis of order two can be economical with bounded redundancy. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Tur%C3%A1n_conjecture_on_additive_bases

**68. Hadamard conjecture** (Hadamard, Paley)
- Claim: For every positive integer k there is a 4k by 4k matrix with entries 1 and -1 and mutually orthogonal rows.
- Why wild: Perfect orthogonal designs would exist at every conceivable multiple of four, with no known uniform reason.
- If true: The extremal value n^(n/2) of the determinant for entries of size at most 1 is attained by sign matrices at every n divisible by 4. [theorem: conditional result known]
- Status: open; the last missing orders below 2000 were constructed in August 2026.
- Source: https://en.wikipedia.org/wiki/Hadamard_matrix

## Logic and set theory

**69. ZFC is inconsistent** (proposer not attributed here)
- Claim: A contradiction can be derived from the axioms of ZFC.
- Why wild: The standard foundation would prove every statement, true and false.
- If true: Every statement becomes provable in ZFC, so mathematics would need to retreat to a weaker system. [theorem: conditional result known]
- Status: open; if ZFC is consistent, ZFC cannot prove its own consistency.
- Source: https://en.wikipedia.org/wiki/Zermelo%E2%80%93Fraenkel_set_theory

**70. Reinhardt cardinals are consistent with ZF** (Reinhardt)
- Claim: The theory ZF plus a nontrivial elementary embedding of the universe V into itself is consistent.
- Why wild: The universe could be a proper mirror image of itself once choice is dropped.
- If true: The axiom of choice would be the precise obstacle to the strongest symmetry of V, because ZFC refutes it. [theorem: conditional result known]
- Status: consistency strength: beyond the axioms known compatible with choice; a 2026 inconsistency claim was withdrawn.
- Source: https://en.wikipedia.org/wiki/Reinhardt_cardinal

**71. V = Ultimate L** (Woodin)
- Claim: There is a proper class of Woodin cardinals, and every Sigma_2 sentence true in V is true in HOD of L(A,R) for some universally Baire set A of reals.
- Why wild: Nearly all set-theoretic independence would vanish in one canonical universe.
- If true: The continuum hypothesis holds (Woodin). [theorem: conditional result known]
- Status: independent of ZFC in the sense of not provable from a consistent ZFC; consistency strength: at least a proper class of Woodin cardinals, and its compatibility with the largest cardinals is conjectural.
- Source: https://arxiv.org/pdf/2011.14724

**72. HOD conjecture** (Woodin)
- Claim: ZFC plus a supercompact cardinal proves that a proper class of regular uncountable cardinals is not omega-strongly measurable in HOD.
- Why wild: The definable part of the universe would have to be close to the whole universe.
- If true: ZFC with an extendible cardinal below an exacting cardinal is inconsistent. [theorem: conditional result known]
- Status: open.
- Source: https://arxiv.org/abs/2411.11568

**73. Vopenka's principle** (Vopenka)
- Claim: For every proper class of structures of the same binary-relation type, one elementarily embeds into another.
- Why wild: No proper class of mathematical objects could be entirely diverse.
- If true: The category of ordinals cannot be fully embedded in the category of graphs. [theorem: conditional result known]
- Status: consistency strength: large cardinal principle not provable in ZFC if ZFC is consistent.
- Source: https://en.wikipedia.org/wiki/Vop%C4%9Bnka's_principle

**74. An I0 cardinal exists** (Woodin)
- Claim: There is a nontrivial elementary embedding of L(V_(lambda+1)) into itself with critical point below lambda.
- Why wild: It sits at the edge of Kunen inconsistency and was once suspected to be contradictory.
- If true: There is an I1 cardinal. [theorem: conditional result known]
- Status: consistency strength: near the top of the hierarchy not known inconsistent with ZFC.
- Source: https://en.wikipedia.org/wiki/Rank-into-rank

**75. Strongly compact and supercompact are equiconsistent** (proposer not attributed here)
- Claim: ZFC plus a strongly compact cardinal is equiconsistent with ZFC plus a supercompact cardinal.
- Why wild: Two ideas that differ in some models of set theory would cost the same to believe in.
- If true: Strong compactness would carry the full consistency strength of supercompactness, far above a Woodin cardinal. [theorem: conditional result known]
- Status: open metamathematical statement about consistency strength.
- Source: https://en.wikipedia.org/wiki/Strongly_compact_cardinal

**76. Sharp aleph-omega bound** (Shelah)
- Claim: If aleph-omega is a strong limit cardinal, then 2^(aleph-omega) < aleph-(omega_1).
- Why wild: Cardinal arithmetic is wild at regular cardinals but would be strictly capped at the first singular one.
- If true: The proven ceiling aleph-(omega_4) improves to aleph-(omega_1). [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Pcf_theory

**77. Vaught conjecture** (Vaught, 1961)
- Claim: A complete first-order theory in a countable language has either at most countably many or exactly continuum many countable models.
- Why wild: Even if the continuum is huge, counting models would skip aleph-1.
- If true: No countable complete theory has exactly aleph-1 countable models when the continuum hypothesis fails. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Vaught_conjecture

**78. Cherlin-Zilber algebraicity conjecture** (Cherlin, Zilber)
- Claim: Every infinite simple group of finite Morley rank is an algebraic group over an algebraically closed field.
- Why wild: A bare notion of logical dimension would conjure up algebraic geometry.
- If true: Bad groups do not exist. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Stable_group

**79. Complex exponentiation is quasiminimal (Zilber field)** (Zilber)
- Claim: The complex exponential field is isomorphic to the Zilber pseudo-exponential field of size continuum.
- Why wild: Analysis on the complex numbers would be uniquely determined by algebraic axioms.
- If true: Both Schanuel conjecture and exponential-algebraic closedness hold. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Schanuel's_conjecture

**80. Martin's conjecture** (Martin)
- Claim: Assume AD and dependent choice. Every Turing-invariant function on reals is constant on a cone or increasing on a cone, and the increasing ones are prewellordered (mod cones) with successor given by the Turing jump.
- Why wild: Every natural operation on information would be an iterate of the halting problem.
- If true: The halting problem is canonical: nothing degree-invariant lies strictly between identity and jump on a cone. [theorem: conditional result known]
- Status: open.
- Source: https://arxiv.org/html/2305.19646v3

**81. Friedman's grand conjecture** (Friedman, 1999)
- Claim: Every theorem published in the Annals of Mathematics about finitary objects can be proved in elementary function arithmetic.
- Why wild: Infinite machinery would be eliminable from all mainstream concrete mathematics.
- If true: Fermat's Last Theorem is provable in elementary function arithmetic. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Elementary_function_arithmetic

## Complexity theory

**82. P = NP** (Cook and Levin, 1971)
- Claim: Some polynomial-time algorithm decides satisfiability of Boolean formulas.
- Why wild: Finding a solution would never be essentially harder than checking one.
- If true: One-way functions do not exist. [theorem: conditional result known]
- Status: open; the 2026 claimed refutation of the exponential time hypothesis and proof of VP != VNP do not settle it, https://en.wikipedia.org/wiki/List_of_mathematical_discoveries_made_with_artificial_intelligence
- Source: https://en.wikipedia.org/wiki/P_versus_NP_problem

**83. NP = coNP** (proposer not attributed here)
- Claim: Every unsatisfiable Boolean formula has a polynomial-size, polynomial-time checkable certificate of unsatisfiability.
- Why wild: Every universal finite truth would have a short proof.
- If true: Tautologies have a propositional proof system with polynomial-size proofs. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Co-NP

**84. NEXP is contained in TC0** (proposer not attributed here)
- Claim: Every problem in nondeterministic exponential time has polynomial-size, constant-depth threshold circuits.
- Why wild: Constant-depth neural-style circuits with a free advice table would handle exponential search, and nobody can rule it out.
- If true: NEXP has polynomial-size circuits. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/TC0

**85. NEXP = BPP** (proposer not attributed here)
- Claim: Nondeterministic exponential time equals bounded-error probabilistic polynomial time.
- Why wild: Coin flips would beat exponential nondeterministic search, which Williams calls embarrassing to leave open.
- If true: P is different from NP, because P = NP would give BPP = P and then NEXP = P, against the time hierarchy. [theorem: conditional result known]
- Status: open.
- Source: https://people.csail.mit.edu/rrw/nexp-v-bpp.pdf

**86. NP is contained in BQP** (proposer not attributed here)
- Claim: Quantum computers solve NP-complete problems in bounded-error polynomial time.
- Why wild: Quantum mechanics would break all classical search, not just factoring.
- If true: Quantum attackers can invert every classically computable one-way function. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/BQP

**87. P = PSPACE** (proposer not attributed here)
- Claim: Every problem solvable in polynomial space is solvable in polynomial time.
- Why wild: Perfect play in generalized board games would be easy, and no known theorem forbids it.
- If true: P = NP, and the polynomial hierarchy collapses to P. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/PSPACE

**88. Matrix multiplication exponent equals 2** (proposer not attributed here)
- Claim: For every eps > 0, n by n matrices can be multiplied in O(n^(2+eps)) arithmetic operations.
- Why wild: Multiplying matrices would cost about as much as reading them.
- If true: Inverting matrices and computing determinants also have exponent 2. [theorem: conditional result known]
- Status: open; OpenAI claims exponent at most 9/4, https://github.com/openai/math/blob/main/CONTENTS.md
- Source: https://en.wikipedia.org/wiki/Computational_complexity_of_matrix_multiplication

**89. Quantum PCP conjecture** (proposer not attributed here)
- Claim: Approximating the ground energy density of local Hamiltonians to some constant accuracy is QMA-hard.
- Why wild: Matter at constant temperature could hide quantum-hard information.
- If true: Unless QMA equals NP, some Hamiltonian families have no classically describable low-energy states. [theorem: conditional result known]
- Status: open.
- Source: https://arxiv.org/html/2606.09588v1

**90. Berman-Hartmanis isomorphism conjecture** (Berman and Hartmanis)
- Claim: All NP-complete languages are isomorphic by polynomial-time bijections.
- Why wild: All hardest problems would be one problem relabeled.
- If true: P is different from NP. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Berman%E2%80%93Hartmanis_conjecture

**91. Hartmanis-Stearns conjecture** (Hartmanis and Stearns)
- Claim: Every real number whose base-b digits are computable in real time is rational or transcendental.
- Why wild: Irrational algebraic numbers such as sqrt(2) would be strictly harder to print than some transcendentals.
- If true: There is no O(n) algorithm for integer multiplication. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Hartmanis%E2%80%93Stearns_conjecture

**92. We live in Pessiland** (Impagliazzo, 1995)
- Claim: NP problems are hard on average, yet one-way functions do not exist.
- Why wild: It combines every disadvantage: hard problems without any cryptography.
- If true: P is different from NP, and no candidate one-way function is secure. [theorem: conditional result known]
- Status: open.
- Source: https://blog.computationalcomplexity.org/2004/06/impagliazzos-five-worlds.html

**93. Graph isomorphism is in P** (proposer not attributed here)
- Claim: Some polynomial-time algorithm decides whether two finite graphs are isomorphic.
- Why wild: The most famous natural candidate strictly between P and NP-complete would turn out easy.
- If true: The whole class GI equals P. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Graph_isomorphism_problem

## Dynamics and probability

**94. Collatz conjecture** (Collatz, 1937)
- Claim: Iterating n -> n/2 for even n and n -> 3n+1 for odd n takes every positive integer to 1.
- Why wild: One multiplication and one halving would tame every integer.
- If true: The map has no nontrivial positive cycle and no divergent orbit. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Collatz_conjecture

**95. Mandelbrot set is locally connected (MLC)** (Douady and Hubbard)
- Claim: The Mandelbrot set is locally connected.
- Why wild: The most intricate fractal would have a complete combinatorial address book.
- If true: Hyperbolic quadratic polynomials are dense among complex quadratic polynomials. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Mandelbrot_set

**96. Furstenberg times 2 times 3 conjecture** (Furstenberg)
- Claim: Every ergodic Borel probability measure on the circle invariant under multiplication by 2 and by 3 is Lebesgue measure or is supported on a finite set.
- Why wild: Binary and ternary structure would be incompatible except in total order or total randomness.
- If true: No positive-dimensional fractal measure is simultaneously invariant in bases 2 and 3 except Lebesgue. [theorem: conditional result known]
- Status: open.
- Source: https://arxiv.org/pdf/2110.05989

**97. Finiteness of central configurations** (Smale 6th problem)
- Claim: For every choice of positive masses, the n-body problem has only finitely many central configurations up to similarity.
- Why wild: Newtonian gravity would permit only finitely many rigid shapes for any list of masses.
- If true: Smale's sixth problem is answered yes for every n. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Central_configuration

**98. Sarnak Mobius disjointness conjecture** (Sarnak)
- Claim: The Mobius function is asymptotically uncorrelated with every sequence produced by a continuous zero-entropy dynamical system.
- Why wild: No deterministic low-complexity process could predict the parity of prime factors.
- If true: The logarithmically averaged Chowla conjecture holds (Tao). [theorem: conditional result known]
- Status: open.
- Source: https://arxiv.org/pdf/1710.04039

**99. Self-avoiding walk converges to SLE(8/3)** (proposer not attributed here)
- Claim: The scaling limit of planar self-avoiding walk is Schramm-Loewner evolution with parameter 8/3.
- Why wild: A purely combinatorial non-crossing rule would acquire exact conformal symmetry.
- If true: Planar self-avoiding walk scaling limits are conformally invariant and independent of the lattice. [theorem: conditional result known]
- Status: open.
- Source: https://en.wikipedia.org/wiki/Self-avoiding_walk

**100. Palis global finitude conjecture** (Palis)
- Claim: Systems with finitely many attractors whose basins cover almost all of the manifold are dense among smooth dynamical systems.
- Why wild: Almost every future of almost every system would be one of finitely many statistical fates.
- If true: A typical system would have a finite list of statistical descriptions for long-run behavior. [speculative]
- Status: open.
- Source: https://www.numdam.org/item/AST_2000__261__335_0.pdf
