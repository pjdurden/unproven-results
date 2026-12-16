-- @@ Hyp
/-- A finite multi-path ("multi-slit") interference experiment, described only
through its observed detection statistics.

* `nPaths`: number of paths (slits) through which a particle can travel.
* `nOut`: number of detector outcomes (detector pixels).
* `prob S o`: the probability that one emitted particle is recorded at outcome `o`
  when exactly the slits in `S` are open. This is the quantum measure of the
  event "the particle went through `S` and landed at `o`". It is not normalised
  for each configuration, because blocked slits absorb particles.

The fields are only kinematic modelling assumptions. No probability rule
(squared amplitudes or anything else) is assumed, so the answer to whether
irreducible three-path interference exists is left open. -/
structure World : Type where
  nPaths : ℕ
  nOut : ℕ
  prob : Finset (Fin nPaths) → Fin nOut → ℝ
  /-- probabilities are nonnegative -/
  nonneg : ∀ S o, 0 ≤ prob S o
  /-- with every slit closed, nothing reaches the detector -/
  blocked : ∀ o, prob ∅ o = 0
  /-- at most one detection per emitted particle -/
  subnormalized : ∀ S, ∑ o, prob S o ≤ 1

/-- Sorkin's second-order interference term (ordinary two-path interference). -/
def I2 (w : World) (A B : Finset (Fin w.nPaths)) (o : Fin w.nOut) : ℝ :=
  w.prob (A ∪ B) o - w.prob A o - w.prob B o

/-- Sorkin's third-order interference term. It is identically zero (on disjoint
path sets) in every theory where probability is the squared modulus of a sum of
amplitudes (the Born rule), i.e. in quantum theory. -/
def I3 (w : World) (A B C : Finset (Fin w.nPaths)) (o : Fin w.nOut) : ℝ :=
  w.prob (A ∪ B ∪ C) o - w.prob (A ∪ B) o - w.prob (B ∪ C) o - w.prob (A ∪ C) o
    + w.prob A o + w.prob B o + w.prob C o

/-- The claim of genuine third-order interference (Sorkin 1994): in this world,
some three mutually disjoint sets of paths interfere in a way that cannot be
reduced to pairwise interference. That is, Sorkin's third-order term is nonzero
at some detector outcome. -/
def Hypothesis (w : World) : Prop :=
  ∃ (A B C : Finset (Fin w.nPaths)) (o : Fin w.nOut),
    Disjoint A B ∧ Disjoint B C ∧ Disjoint A C ∧ I3 w A B C o ≠ 0

/-- Detection statistics of a toy three-slit world: a click only when all three
slits are open. -/
def p3 (S : Finset (Fin 3)) (_ : Fin 1) : ℝ := if S = Finset.univ then 1 else 0

lemma p3_I3 :
    p3 ({0} ∪ {1} ∪ {2}) 0 - p3 ({0} ∪ {1}) 0 - p3 ({1} ∪ {2}) 0 - p3 ({0} ∪ {2}) 0
      + p3 {0} 0 + p3 {1} 0 + p3 {2} 0 = 1 := by
  have h1 : ({0} ∪ {1} ∪ {2} : Finset (Fin 3)) = Finset.univ := by decide
  have h2 : ({0} ∪ {1} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have h3 : ({1} ∪ {2} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have h4 : ({0} ∪ {2} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have h5 : ({0} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have h6 : ({1} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have h7 : ({2} : Finset (Fin 3)) ≠ Finset.univ := by decide
  unfold p3
  simp only [h1, h2, h3, h4, h5, h6, h7, if_true, if_false]
  norm_num

/-- A post-quantum toy world. -/
def w3 : World where
  nPaths := 3
  nOut := 1
  prob := p3
  nonneg := by
    intro S o
    unfold p3
    split_ifs <;> norm_num
  blocked := by
    intro o
    have h : (∅ : Finset (Fin 3)) ≠ Finset.univ := by decide
    unfold p3
    simp only [h, if_false]
  subnormalized := by
    intro S
    rw [Fin.sum_univ_one]
    unfold p3
    split_ifs <;> norm_num

lemma w3_I3 :
    I3 w3 ({0} : Finset (Fin 3)) ({1} : Finset (Fin 3)) ({2} : Finset (Fin 3))
      (0 : Fin 1) = 1 := p3_I3

lemma d01 : Disjoint ({0} : Finset (Fin 3)) {1} := by simp
lemma d12 : Disjoint ({1} : Finset (Fin 3)) {2} := by simp
lemma d02 : Disjoint ({0} : Finset (Fin 3)) {2} := by simp

theorem sat : ∃ w, Hypothesis w :=
  ⟨w3, ({0} : Finset (Fin 3)), ({1} : Finset (Fin 3)), ({2} : Finset (Fin 3)),
    (0 : Fin 1), d01, d12, d02, ne_of_eq_of_ne w3_I3 one_ne_zero⟩

/-- A world where no particle is ever detected, so it has no interference of any order. -/
def w0 : World where
  nPaths := 3
  nOut := 1
  prob := fun _ _ => 0
  nonneg := fun _ _ => le_refl 0
  blocked := fun _ => rfl
  subnormalized := by intro S; simp

theorem notAlways : ∃ w, ¬ Hypothesis w := by
  refine ⟨w0, ?_⟩
  rintro ⟨A, B, C, o, -, -, -, h⟩
  apply h
  simp [I3, w0]

-- @@ Stmt
/-- The set of slits that are really open when the experimenter asks for `S` and the
shutters have jam pattern `φ`: `none` means the shutter works, `some true` means it
is jammed open, `some false` means it is jammed shut. -/
def effective {n : ℕ} (φ : Fin n → Option Bool) (S : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => φ i = some true ∨ (φ i = none ∧ i ∈ S))

/-- The observed rate at pixel `o` when the experimenter asks for `S` and the jam
pattern is drawn with probabilities `μ` for each particle. -/
def faultyRate (w : World) (μ : (Fin w.nPaths → Option Bool) → ℝ)
    (S : Finset (Fin w.nPaths)) (o : Fin w.nOut) : ℝ :=
  ∑ φ : Fin w.nPaths → Option Bool, μ φ * w.prob (effective φ S) o

/-- A general pairwise rule: a background plus a contribution from every ordered
pair of open slits (the diagonal terms are the single-slit contributions). -/
def pairRule {n : ℕ} (c : ℝ) (D : Fin n → Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  c + ∑ i ∈ S, ∑ j ∈ S, D i j

/-- There are a pixel and a constant `δ > 0` such that, for every distribution of
shutter jams and every pairwise rule, some slit setting shows a misfit of at least
`δ` times the probability that no shutter jams. -/
def Result (w : World) : Prop :=
  ∃ (o : Fin w.nOut) (δ : ℝ), 0 < δ ∧
    ∀ μ : (Fin w.nPaths → Option Bool) → ℝ,
      (∀ φ, 0 ≤ μ φ) → (∑ φ : Fin w.nPaths → Option Bool, μ φ = 1) →
      ∀ (c : ℝ) (D : Fin w.nPaths → Fin w.nPaths → ℝ),
        ∃ S : Finset (Fin w.nPaths),
          δ * μ (fun _ => none) ≤ |faultyRate w μ S o - pairRule c D S|

-- @@ Proof
/-- The Born rule for one particle is a pairwise rule. -/
lemma born_is_pairRule {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ψ : Fin n → H) (S : Finset (Fin n)) :
    ‖∑ i ∈ S, ψ i‖ ^ 2 = pairRule 0 (fun i j => inner ℝ (ψ i) (ψ j)) S := by
  have h := real_inner_self_eq_norm_sq (∑ i ∈ S, ψ i)
  rw [sum_inner] at h
  simp only [inner_sum] at h
  show _ = 0 + ∑ i ∈ S, ∑ j ∈ S, inner ℝ (ψ i) (ψ j)
  rw [zero_add]
  exact h.symm

/-- Alternating sum over the subsets of `T`. -/
def mob {n : ℕ} (f : Finset (Fin n) → ℝ) (T : Finset (Fin n)) : ℝ :=
  ∑ S ∈ T.powerset, (-1 : ℝ) ^ S.card * f S

lemma mob_congr {n : ℕ} {f g : Finset (Fin n) → ℝ} {T : Finset (Fin n)}
    (h : ∀ S, S ⊆ T → f S = g S) : mob f T = mob g T := by
  simp only [mob]
  apply Finset.sum_congr rfl
  intro S hS
  rw [h S (Finset.mem_powerset.mp hS)]

lemma mob_sub {n : ℕ} (f g : Finset (Fin n) → ℝ) (T : Finset (Fin n)) :
    mob f T - mob g T = mob (fun S => f S - g S) T := by
  simp only [mob]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  ring

lemma mob_insert {n : ℕ} (f : Finset (Fin n) → ℝ) {a : Fin n} {T : Finset (Fin n)}
    (h : a ∉ T) :
    mob f (insert a T) = mob f T - mob (fun S => f (insert a S)) T := by
  have key : ∑ S ∈ T.powerset, (-1 : ℝ) ^ (insert a S).card * f (insert a S)
      = - ∑ S ∈ T.powerset, (-1 : ℝ) ^ S.card * f (insert a S) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro S hS
    have haS : a ∉ S := fun ha => h (Finset.mem_powerset.mp hS ha)
    have hc : (insert a S).card = S.card + 1 := by simp [haS]
    rw [hc, pow_succ]
    ring
  simp only [mob]
  rw [Finset.sum_powerset_insert h, key]
  ring

lemma mob_diff {n : ℕ} (f : Finset (Fin n) → ℝ) {a : Fin n} {T : Finset (Fin n)}
    (h : a ∉ T) :
    mob f (insert a T) = mob (fun S => f S - f (insert a S)) T := by
  rw [mob_insert f h]
  exact mob_sub f (fun S => f (insert a S)) T

lemma mob_inert {n : ℕ} (f : Finset (Fin n) → ℝ) {a : Fin n} {T : Finset (Fin n)}
    (ha : a ∈ T) (h : ∀ S, f (insert a S) = f S) : mob f T = 0 := by
  have h1 := mob_insert f (show a ∉ T.erase a by simp)
  rw [Finset.insert_erase ha] at h1
  have h2 : mob (fun S => f (insert a S)) (T.erase a) = mob f (T.erase a) :=
    mob_congr (fun S _ => h S)
  linarith

lemma pair_insert {n : ℕ} (k : ℝ) (D : Fin n → Fin n → ℝ) {a : Fin n}
    {S : Finset (Fin n)} (h : a ∉ S) :
    pairRule k D (insert a S)
      = pairRule k D S + D a a + ∑ j ∈ S, (D a j + D j a) := by
  simp only [pairRule, Finset.sum_insert h, Finset.sum_add_distrib]
  ring

lemma mob_pair {n : ℕ} (k : ℝ) (D : Fin n → Fin n → ℝ) {a b c : Fin n}
    {U : Finset (Fin n)} (ha : a ∉ insert b (insert c U)) (hb : b ∉ insert c U)
    (hc : c ∉ U) :
    mob (pairRule k D) (insert a (insert b (insert c U))) = 0 := by
  have h1 : mob (pairRule k D) (insert a (insert b (insert c U)))
      = mob (fun S => -(D a a + ∑ j ∈ S, (D a j + D j a))) (insert b (insert c U)) := by
    rw [mob_diff _ ha]
    apply mob_congr
    intro S hS
    have haS : a ∉ S := fun h => ha (hS h)
    show pairRule k D S - pairRule k D (insert a S)
      = -(D a a + ∑ j ∈ S, (D a j + D j a))
    rw [pair_insert k D haS]
    ring
  have h2 : mob (fun S => -(D a a + ∑ j ∈ S, (D a j + D j a))) (insert b (insert c U))
      = mob (fun _ => D a b + D b a) (insert c U) := by
    rw [mob_diff _ hb]
    apply mob_congr
    intro S hS
    have hbS : b ∉ S := fun h => hb (hS h)
    show -(D a a + ∑ j ∈ S, (D a j + D j a))
      - -(D a a + ∑ j ∈ insert b S, (D a j + D j a)) = D a b + D b a
    rw [Finset.sum_insert hbS]
    ring
  have h3 : mob (fun _ : Finset (Fin n) => D a b + D b a) (insert c U) = 0 :=
    mob_inert _ (Finset.mem_insert_self c U) (fun _ => rfl)
  rw [h1, h2, h3]

lemma pop {n N : ℕ} {T : Finset (Fin n)} (h : N + 1 ≤ T.card) :
    ∃ (a : Fin n) (U : Finset (Fin n)), a ∉ U ∧ T = insert a U ∧ N ≤ U.card := by
  have hpos : 0 < T.card := by omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  refine ⟨a, T.erase a, by simp, (Finset.insert_erase ha).symm, ?_⟩
  rw [Finset.card_erase_of_mem ha]
  omega

lemma mob_pair' {n : ℕ} (k : ℝ) (D : Fin n → Fin n → ℝ) {T : Finset (Fin n)}
    (h : 3 ≤ T.card) : mob (pairRule k D) T = 0 := by
  obtain ⟨a, T1, ha, e1, h1⟩ := pop (N := 2) h
  obtain ⟨b, T2, hb, e2, h2⟩ := pop (N := 1) h1
  obtain ⟨c, T3, hc, e3, _⟩ := pop (N := 0) h2
  subst e3
  subst e2
  subst e1
  exact mob_pair k D ha hb hc

lemma mob_shift {n : ℕ} (f : Finset (Fin n) → ℝ) (G : Finset (Fin n)) :
    ∀ T : Finset (Fin n), Disjoint T G → (∀ T', T ⊂ T' → mob f T' = 0) →
      mob (fun S => f (S ∪ G)) T = mob f T := by
  refine Finset.induction_on G ?_ ?_
  · intro T _ _
    apply mob_congr
    intro S _
    show f (S ∪ ∅) = f S
    rw [Finset.union_empty]
  · intro g K hg ih T hd hmax
    have hgT : g ∉ T := fun h =>
      Finset.disjoint_left.mp hd h (Finset.mem_insert_self g K)
    have hdK : Disjoint T K := Finset.disjoint_left.mpr (fun x hx hxK =>
      Finset.disjoint_left.mp hd hx (Finset.mem_insert_of_mem hxK))
    have hss : T ⊂ insert g T := Finset.ssubset_insert hgT
    have hd2 : Disjoint (insert g T) K := Finset.disjoint_insert_left.mpr ⟨hg, hdK⟩
    have h1 := ih T hdK hmax
    have h2 : mob (fun S => f (S ∪ K)) (insert g T) = 0 := by
      rw [ih (insert g T) hd2 (fun T' hT' => hmax T' (hss.trans hT'))]
      exact hmax _ hss
    have h3 : mob (fun S => f (S ∪ K)) (insert g T)
        = mob (fun S => f (S ∪ K)) T - mob (fun S => f (insert g S ∪ K)) T :=
      mob_insert (fun S => f (S ∪ K)) hgT
    have h4 : mob (fun S => f (S ∪ insert g K)) T
        = mob (fun S => f (insert g S ∪ K)) T := by
      apply mob_congr
      intro S _
      have e : S ∪ insert g K = insert g S ∪ K := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
      show f (S ∪ insert g K) = f (insert g S ∪ K)
      rw [e]
    linarith

lemma eff_jam {n : ℕ} (φ : Fin n → Option Bool) {a : Fin n} (h : φ a ≠ none)
    (S : Finset (Fin n)) : effective φ (insert a S) = effective φ S := by
  ext i
  simp only [effective, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro (h1 | ⟨h1, h2 | h2⟩)
    · exact Or.inl h1
    · rw [h2] at h1
      exact absurd h1 h
    · exact Or.inr ⟨h1, h2⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, Or.inr h2⟩

/-- Indicator that all shutters in `T` work. -/
def works {n : ℕ} (T : Finset (Fin n)) (φ : Fin n → Option Bool) : ℝ :=
  if (∀ a ∈ T, φ a = none) then 1 else 0

lemma works_nonneg {n : ℕ} (T : Finset (Fin n)) (φ : Fin n → Option Bool) :
    0 ≤ works T φ := by
  unfold works
  split_ifs <;> norm_num

lemma works_none {n : ℕ} (T : Finset (Fin n)) :
    works T (fun _ => none) = 1 := by
  unfold works
  exact if_pos (fun _ _ => rfl)

lemma mob_eff {n : ℕ} (f : Finset (Fin n) → ℝ) (T : Finset (Fin n))
    (hmax : ∀ T', T ⊂ T' → mob f T' = 0) (φ : Fin n → Option Bool) :
    mob (fun S => f (effective φ S)) T = works T φ * mob f T := by
  by_cases h : ∀ a ∈ T, φ a = none
  · have hw : works T φ = 1 := by
      unfold works
      exact if_pos h
    have hd : Disjoint T (Finset.univ.filter (fun i => φ i = some true)) := by
      apply Finset.disjoint_left.mpr
      intro x hx hG
      have h2 : φ x = some true := (Finset.mem_filter.mp hG).2
      rw [h x hx] at h2
      cases h2
    have h1 := mob_shift f (Finset.univ.filter (fun i => φ i = some true)) T hd hmax
    have h3 : mob (fun S => f (effective φ S)) T
        = mob (fun S => f (S ∪ Finset.univ.filter (fun i => φ i = some true))) T := by
      apply mob_congr
      intro S hS
      have e : effective φ S
          = S ∪ Finset.univ.filter (fun i => φ i = some true) := by
        ext i
        simp only [effective, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union]
        constructor
        · rintro (h5 | ⟨_, h5⟩)
          · exact Or.inr h5
          · exact Or.inl h5
        · rintro (h5 | h5)
          · exact Or.inr ⟨h i (hS h5), h5⟩
          · exact Or.inl h5
      show f (effective φ S)
        = f (S ∪ Finset.univ.filter (fun i => φ i = some true))
      rw [e]
    rw [h3, h1, hw, one_mul]
  · have hw : works T φ = 0 := by
      unfold works
      exact if_neg h
    obtain ⟨a, ha, hne⟩ : ∃ a, a ∈ T ∧ φ a ≠ none := by
      by_contra hc
      apply h
      intro a ha
      by_contra hn
      exact hc ⟨a, ha, hn⟩
    rw [hw, zero_mul]
    apply mob_inert _ ha
    intro S
    show f (effective φ (insert a S)) = f (effective φ S)
    rw [eff_jam φ hne S]

lemma mob_sum {n : ℕ} (μ : (Fin n → Option Bool) → ℝ)
    (F : (Fin n → Option Bool) → Finset (Fin n) → ℝ) (T : Finset (Fin n)) :
    mob (fun S => ∑ φ : Fin n → Option Bool, μ φ * F φ S) T
      = ∑ φ : Fin n → Option Bool, μ φ * mob (F φ) T := by
  simp only [mob, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro φ _
  apply Finset.sum_congr rfl
  intro S _
  ring

lemma mob_faulty {n : ℕ} (f : Finset (Fin n) → ℝ) (μ : (Fin n → Option Bool) → ℝ)
    (T : Finset (Fin n)) (hmax : ∀ T', T ⊂ T' → mob f T' = 0) :
    mob (fun S => ∑ φ : Fin n → Option Bool, μ φ * f (effective φ S)) T
      = (∑ φ : Fin n → Option Bool, μ φ * works T φ) * mob f T := by
  have e : mob (fun S => ∑ φ : Fin n → Option Bool, μ φ * f (effective φ S)) T
      = ∑ φ : Fin n → Option Bool, μ φ * mob (fun S => f (effective φ S)) T :=
    mob_sum μ (fun φ S => f (effective φ S)) T
  rw [e, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro φ _
  rw [mob_eff f T hmax φ]
  ring

lemma mob_lt {n : ℕ} (g : Finset (Fin n) → ℝ) (T : Finset (Fin n)) (t : ℝ)
    (h : ∀ S, |g S| < t) : |mob g T| < 2 ^ T.card * t := by
  have h1 : |mob g T| ≤ ∑ S ∈ T.powerset, |(-1 : ℝ) ^ S.card * g S| := by
    unfold mob
    exact Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ S ∈ T.powerset, |(-1 : ℝ) ^ S.card * g S| = ∑ S ∈ T.powerset, |g S| := by
    apply Finset.sum_congr rfl
    intro S _
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have h3 : ∑ S ∈ T.powerset, |g S| < ∑ _S ∈ T.powerset, t :=
    Finset.sum_lt_sum_of_nonempty ⟨∅, Finset.empty_mem_powerset T⟩ (fun S _ => h S)
  have h4 : ∑ _S ∈ T.powerset, t = 2 ^ T.card * t := by
    rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
    norm_num
  linarith

/-- The pair terms read off from one-slit and two-slit data. -/
def pd {n : ℕ} (f : Finset (Fin n) → ℝ) (i j : Fin n) : ℝ :=
  if i = j then f {i} else (f {i, j} - f {i} - f {j}) / 2

lemma pd_self {n : ℕ} (f : Finset (Fin n) → ℝ) (i : Fin n) : pd f i i = f {i} := by
  unfold pd
  exact if_pos rfl

lemma pd_ne {n : ℕ} (f : Finset (Fin n) → ℝ) {i j : Fin n} (h : i ≠ j) :
    pd f i j = (f {i, j} - f {i} - f {j}) / 2 := by
  unfold pd
  exact if_neg h

lemma pair_of_mob {n : ℕ} (f : Finset (Fin n) → ℝ) (h0 : f ∅ = 0)
    (hz : ∀ T : Finset (Fin n), 3 ≤ T.card → mob f T = 0) :
    ∀ S, f S = pairRule 0 (pd f) S := by
  have key : ∀ N : ℕ, ∀ S : Finset (Fin n), S.card = N →
      f S - pairRule 0 (pd f) S = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro S hS
      by_cases h3 : 3 ≤ S.card
      · have h1 := mob_sub f (pairRule 0 (pd f)) S
        rw [hz S h3, mob_pair' 0 (pd f) h3, sub_zero] at h1
        have h2 : mob (fun U => f U - pairRule 0 (pd f) U) S
            = (-1 : ℝ) ^ S.card * (f S - pairRule 0 (pd f) S) := by
          simp only [mob]
          refine Finset.sum_eq_single S ?_ ?_
          · intro U hU hne
            have hlt : U.card < S.card := Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hU, hne⟩)
            have hU0 := ih U.card (by omega) U rfl
            simp only [hU0, mul_zero]
          · intro hn
            exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl S)) hn
        have h4 : (-1 : ℝ) ^ S.card * (f S - pairRule 0 (pd f) S) = 0 := by
          rw [← h2]
          exact h1.symm
        have h5 : (-1 : ℝ) ^ S.card ≠ 0 := pow_ne_zero _ (by norm_num)
        exact (mul_eq_zero.mp h4).resolve_left h5
      · have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
        rcases hcases with h | h | h
        · rw [Finset.card_eq_zero.mp h]
          simp [pairRule, h0]
        · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
          rw [ha]
          have e : pairRule 0 (pd f) {a} = f {a} := by
            unfold pairRule
            rw [Finset.sum_singleton, Finset.sum_singleton, pd_self, zero_add]
          rw [e, sub_self]
        · obtain ⟨x, y, hxy, he⟩ := Finset.card_eq_two.mp h
          rw [he]
          have e : pairRule 0 (pd f) {x, y} = f {x, y} := by
            unfold pairRule
            simp only [Finset.sum_pair hxy]
            rw [pd_self, pd_self, pd_ne f hxy, pd_ne f hxy.symm, Finset.pair_comm y x]
            ring
          rw [e, sub_self]
  intro S
  exact sub_eq_zero.mp (key S.card S rfl)

lemma I3_of_pair {n : ℕ} (f : Finset (Fin n) → ℝ) (D : Fin n → Fin n → ℝ)
    (hp : ∀ S, f S = pairRule 0 D S) {A B C : Finset (Fin n)}
    (hAB : Disjoint A B) (hBC : Disjoint B C) (hAC : Disjoint A C) :
    f (A ∪ B ∪ C) - f (A ∪ B) - f (B ∪ C) - f (A ∪ C) + f A + f B + f C = 0 := by
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  simp only [hp, pairRule, Finset.sum_union hABC, Finset.sum_union hAB,
    Finset.sum_union hBC, Finset.sum_union hAC, Finset.sum_add_distrib]
  ring

lemma exists_top {n : ℕ} (f : Finset (Fin n) → ℝ)
    (h : ∃ T : Finset (Fin n), 3 ≤ T.card ∧ mob f T ≠ 0) :
    ∃ T : Finset (Fin n), 3 ≤ T.card ∧ mob f T ≠ 0 ∧ ∀ T', T ⊂ T' → mob f T' = 0 := by
  classical
  obtain ⟨T0, h0⟩ := h
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun T : Finset (Fin n) => 3 ≤ T.card ∧ mob f T ≠ 0))
    (fun T => T.card) ⟨T0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
  have hT' := (Finset.mem_filter.mp hT).2
  refine ⟨T, hT'.1, hT'.2, fun U hU => ?_⟩
  by_contra hne
  have hc : T.card < U.card := Finset.card_lt_card hU
  have hle : U.card ≤ T.card :=
    hmax U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hT'.1 hc.le, hne⟩)
  exact absurd hle (not_le.mpr hc)

lemma final_step (m q p y : ℝ) (hy : 0 < y) (hp : 0 ≤ p) (hq : p ≤ q)
    (h : |q * m| < y * (|m| / y * p)) : False := by
  have e : y * (|m| / y * p) = |m| * p := by
    calc y * (|m| / y * p) = (y * y⁻¹) * (|m| * p) := by
          rw [div_eq_mul_inv]
          ring
      _ = |m| * p := by rw [mul_inv_cancel₀ hy.ne', one_mul]
  rw [abs_mul, abs_of_nonneg (le_trans hp hq), e] at h
  have h2 : |m| * p ≤ |m| * q := mul_le_mul_of_nonneg_left hq (abs_nonneg m)
  have h3 : q * |m| = |m| * q := mul_comm _ _
  linarith

lemma chance_le {n : ℕ} (μ : (Fin n → Option Bool) → ℝ) (hμ : ∀ φ, 0 ≤ μ φ)
    (T : Finset (Fin n)) :
    μ (fun _ => none) ≤ ∑ φ : Fin n → Option Bool, μ φ * works T φ := by
  have h1 : μ (fun _ => none) * works T (fun _ => none)
      ≤ ∑ φ : Fin n → Option Bool, μ φ * works T φ :=
    Finset.single_le_sum (f := fun φ : Fin n → Option Bool => μ φ * works T φ)
      (fun φ _ => mul_nonneg (hμ φ) (works_nonneg T φ))
      (Finset.mem_univ (fun _ : Fin n => (none : Option Bool)))
  rw [works_none, mul_one] at h1
  exact h1

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨A, B, C, o, hAB, hBC, hAC, h⟩ := hw
  have hex : ∃ T : Finset (Fin w.nPaths),
      3 ≤ T.card ∧ mob (fun S => w.prob S o) T ≠ 0 := by
    by_contra hno
    have hz : ∀ T : Finset (Fin w.nPaths), 3 ≤ T.card →
        mob (fun S => w.prob S o) T = 0 := by
      intro T hT
      by_contra hn
      exact hno ⟨T, hT, hn⟩
    have hp := pair_of_mob (fun S => w.prob S o) (w.blocked o) hz
    exact h (I3_of_pair (fun S => w.prob S o) _ hp hAB hBC hAC)
  obtain ⟨T, h3, hne, hmax⟩ := exists_top (fun S => w.prob S o) hex
  have hy : (0 : ℝ) < 2 ^ T.card := by positivity
  refine ⟨o, |mob (fun S => w.prob S o) T| / 2 ^ T.card,
    div_pos (abs_pos.mpr hne) hy, ?_⟩
  intro μ hμ _ c D
  by_contra hcon
  have hall : ∀ S, |(fun S => faultyRate w μ S o - pairRule c D S) S|
      < |mob (fun S => w.prob S o) T| / 2 ^ T.card * μ (fun _ => none) := by
    intro S
    by_contra hS
    exact hcon ⟨S, not_lt.mp hS⟩
  have hlt := mob_lt (fun S => faultyRate w μ S o - pairRule c D S) T _ hall
  have e1 : mob (fun S => faultyRate w μ S o - pairRule c D S) T
      = mob (fun S => faultyRate w μ S o) T - mob (pairRule c D) T :=
    (mob_sub (fun S => faultyRate w μ S o) (pairRule c D) T).symm
  have e2 : mob (fun S => faultyRate w μ S o) T
      = (∑ φ : Fin w.nPaths → Option Bool, μ φ * works T φ)
        * mob (fun S => w.prob S o) T :=
    mob_faulty (fun S => w.prob S o) μ T hmax
  rw [e1, mob_pair' c D h3, sub_zero, e2] at hlt
  exact final_step _ _ _ _ hy (hμ _) (chance_le μ hμ T) hlt

lemma pair_of_I3 {n : ℕ} (f : Finset (Fin n) → ℝ) (h0 : f ∅ = 0)
    (h : ∀ A B C : Finset (Fin n), Disjoint A B → Disjoint B C → Disjoint A C →
      f (A ∪ B ∪ C) - f (A ∪ B) - f (B ∪ C) - f (A ∪ C) + f A + f B + f C = 0) :
    ∀ S, f S = pairRule 0 (pd f) S := by
  have step : ∀ (a : Fin n) (S : Finset (Fin n)), a ∉ S →
      f (insert a S) = f {a} + f S + ∑ j ∈ S, (f {a, j} - f {a} - f {j}) := by
    intro a S
    refine Finset.induction_on S ?_ ?_
    · intro _
      simp [h0]
    · intro b K hb ih ha
      have haK : a ∉ K := fun hx => ha (Finset.mem_insert_of_mem hx)
      have hab : a ∉ ({b} : Finset (Fin n)) := by
        intro hx
        apply ha
        rw [Finset.mem_singleton.mp hx]
        exact Finset.mem_insert_self b K
      have h1 := h {a} K {b} (Finset.disjoint_singleton_left.mpr haK)
        (Finset.disjoint_singleton_right.mpr hb) (Finset.disjoint_singleton_left.mpr hab)
      have e1 : ({a} ∪ K ∪ {b} : Finset (Fin n)) = insert a (insert b K) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] <;> tauto
      have e2 : ({a} ∪ K : Finset (Fin n)) = insert a K := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] <;> tauto
      have e3 : (K ∪ {b} : Finset (Fin n)) = insert b K := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] <;> tauto
      have e4 : ({a} ∪ {b} : Finset (Fin n)) = {a, b} := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] <;> tauto
      rw [e1, e2, e3, e4] at h1
      have h2 := ih haK
      rw [Finset.sum_insert hb]
      linarith
  intro S
  refine Finset.induction_on S ?_ ?_
  · simp [pairRule, h0]
  · intro a K ha ih
    have hs : ∑ j ∈ K, (pd f a j + pd f j a)
        = ∑ j ∈ K, (f {a, j} - f {a} - f {j}) := by
      apply Finset.sum_congr rfl
      intro j hj
      have haj : a ≠ j := by
        intro e
        apply ha
        rw [e]
        exact hj
      rw [pd_ne f haj, pd_ne f haj.symm, Finset.pair_comm j a]
      ring
    have h1 := step a K ha
    have h2 := pair_insert 0 (pd f) ha
    rw [hs, pd_self] at h2
    linarith

/-- The distribution of perfectly reliable shutters. -/
def sure (n : ℕ) (φ : Fin n → Option Bool) : ℝ :=
  if φ = (fun _ => none) then 1 else 0

lemma sure_none (n : ℕ) : sure n (fun _ => none) = 1 := by
  unfold sure
  exact if_pos rfl

lemma sure_nonneg (n : ℕ) (φ : Fin n → Option Bool) : 0 ≤ sure n φ := by
  unfold sure
  split_ifs <;> norm_num

lemma sure_sum (n : ℕ) (X : (Fin n → Option Bool) → ℝ) :
    ∑ φ : Fin n → Option Bool, sure n φ * X φ = X (fun _ => none) := by
  have h : ∑ φ : Fin n → Option Bool, sure n φ * X φ
      = sure n (fun _ => none) * X (fun _ => none) := by
    refine Finset.sum_eq_single (fun _ => none) ?_ ?_
    · intro φ _ hφ
      have hz : sure n φ = 0 := by
        unfold sure
        exact if_neg hφ
      simp only [hz, zero_mul]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  rw [h, sure_none, one_mul]

lemma eff_none {n : ℕ} (S : Finset (Fin n)) : effective (fun _ => none) S = S := by
  ext i
  simp [effective]

theorem reverse : ∀ w : World, Result w → Hypothesis w := by
  intro w hR
  obtain ⟨o, δ, hδ, h⟩ := hR
  by_contra hH
  have hp := pair_of_I3 (fun S => w.prob S o) (w.blocked o) (by
    intro A B C hAB hBC hAC
    by_contra hne
    exact hH ⟨A, B, C, o, hAB, hBC, hAC, hne⟩)
  have hsum : ∑ φ : Fin w.nPaths → Option Bool, sure w.nPaths φ = 1 := by
    have h1 := sure_sum w.nPaths (fun _ => 1)
    simpa only [mul_one] using h1
  obtain ⟨S, hS⟩ := h (sure w.nPaths) (sure_nonneg w.nPaths) hsum 0
    (pd (fun S => w.prob S o))
  have e : faultyRate w (sure w.nPaths) S o = w.prob S o := by
    have h1 : faultyRate w (sure w.nPaths) S o
        = w.prob (effective (fun _ => none) S) o :=
      sure_sum w.nPaths (fun φ => w.prob (effective φ S) o)
    rw [h1, eff_none]
  have e2 : faultyRate w (sure w.nPaths) S o
      - pairRule 0 (pd (fun S => w.prob S o)) S = 0 := by
    rw [e]
    exact sub_eq_zero.mpr (hp S)
  rw [e2, abs_zero, sure_none, mul_one] at hS
  exact absurd hS (not_le.mpr hδ)

theorem needs : ∃ w, ¬ Result w := by
  obtain ⟨w, hw⟩ := notAlways
  exact ⟨w, fun h => hw (reverse w h)⟩
