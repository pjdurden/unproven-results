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
/-- For a joint route `t` of `M` particles (particle `m` meets slit `(t m).2` of
apparatus copy `(t m).1`), the record of which of the slits met are open, when
the open slits of copy `l` are `S l`. -/
def passed {N M n : ℕ} (t : Fin M → Fin N × Fin n) (S : Fin N → Finset (Fin n)) :
    Fin M → Bool :=
  fun m => decide ((t m).2 ∈ S (t m).1)

/-- The detection rate in a general quantum experiment with `M` particles and `N`
copies of an `n`-slit apparatus: the squared norm of a sum of amplitudes over
joint routes. The amplitude of a route is a vector in a Hilbert space `H`
(detector and environment included) and may depend in any way on whether the
slits met on that route are open or closed. Entangled inputs, later
interactions, decoherence and absorption are all allowed. -/
def quantumRate {N M n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ : (Fin M → Fin N × Fin n) → (Fin M → Bool) → H)
    (S : Fin N → Finset (Fin n)) : ℝ :=
  ‖∑ t : Fin M → Fin N × Fin n, ψ t (passed t S)‖ ^ 2

/-- There is a pixel `o` such that, for every `N`, any `M`-particle quantum
experiment reproducing the rate at which `N` independent particles, each sent
through its own copy of the apparatus, all land on `o` (for all choices of open
slits) must use `M ≥ 3N/2` particles. -/
def Result (w : World) : Prop :=
  ∃ o : Fin w.nOut, ∀ (N M : ℕ) (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H]
    (ψ : (Fin M → Fin N × Fin w.nPaths) → (Fin M → Bool) → H),
    (∀ S : Fin N → Finset (Fin w.nPaths),
      quantumRate ψ S = ∏ l : Fin N, w.prob (S l) o) →
    3 * N ≤ 2 * M

-- @@ Proof
/-- Sign attached to a switch. -/
def sg (b : Bool) : ℝ := bif b then 1 else -1

lemma sg_true : sg true = 1 := rfl
lemma sg_false : sg false = -1 := rfl

lemma sg_not (b : Bool) : sg (!b) = - sg b := by
  cases b <;> simp [sg]

/-- A signed sum over all switch settings vanishes if one switch is not sensed. -/
lemma alt_zero {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι)
    (f : (ι → Bool) → ℝ)
    (hf : ∀ x : ι → Bool, f (Function.update x g (!x g)) = f x) :
    ∑ x : ι → Bool, (∏ i, sg (x i)) * f x = 0 := by
  have hinv : Function.Involutive
      (fun x : ι → Bool => Function.update x g (!x g)) := by
    intro x
    funext i
    by_cases h : i = g
    · subst h
      simp
    · simp [h]
  have hs : ∀ x : ι → Bool,
      ∏ i, sg (Function.update x g (!x g) i) = - ∏ i, sg (x i) := by
    intro x
    have h1 : sg (Function.update x g (!x g) g) *
        ∏ i ∈ Finset.univ.erase g, sg (Function.update x g (!x g) i)
        = ∏ i, sg (Function.update x g (!x g) i) :=
      Finset.mul_prod_erase Finset.univ
        (fun i => sg (Function.update x g (!x g) i)) (Finset.mem_univ g)
    have h2 : sg (x g) * ∏ i ∈ Finset.univ.erase g, sg (x i) = ∏ i, sg (x i) :=
      Finset.mul_prod_erase Finset.univ (fun i => sg (x i)) (Finset.mem_univ g)
    have h3 : ∏ i ∈ Finset.univ.erase g, sg (Function.update x g (!x g) i)
        = ∏ i ∈ Finset.univ.erase g, sg (x i) :=
      Finset.prod_congr rfl (fun i hi => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
    have h4 : sg (Function.update x g (!x g) g) = - sg (x g) := by
      rw [Function.update_self, sg_not]
    rw [← h1, ← h2, h3, h4, neg_mul]
  have h := Equiv.sum_comp (Function.Involutive.toPerm _ hinv)
    (fun x : ι → Bool => (∏ i, sg (x i)) * f x)
  have h' : ∑ x : ι → Bool, (∏ i, sg (x i)) * f x
      = ∑ x : ι → Bool, -((∏ i, sg (x i)) * f x) := by
    calc ∑ x : ι → Bool, (∏ i, sg (x i)) * f x
        = ∑ x : ι → Bool, (∏ i, sg (Function.update x g (!x g) i)) *
            f (Function.update x g (!x g)) := h.symm
      _ = ∑ x : ι → Bool, -((∏ i, sg (x i)) * f x) :=
          Finset.sum_congr rfl (fun x _ => by rw [hs x, hf x, neg_mul])
  rw [Finset.sum_neg_distrib] at h'
  linarith

/-- Slits opened in one copy by the switches `v` of the three groups `G`. -/
def openSet {n : ℕ} (G : Fin 3 → Finset (Fin n)) (v : Fin 3 → Bool) :
    Finset (Fin n) :=
  Finset.univ.filter (fun i => ∃ k, v k = true ∧ i ∈ G k)

/-- Slits opened in all copies by `3N` switches. -/
def cfg {N n : ℕ} (G : Fin 3 → Finset (Fin n)) (x : Fin N × Fin 3 → Bool) :
    Fin N → Finset (Fin n) :=
  fun l => openSet G (fun k => x (l, k))

lemma mem_cfg_flip {N n : ℕ} (G : Fin 3 → Finset (Fin n)) (c : Fin n → Fin 3)
    (hc : ∀ i k, i ∈ G k → k = c i) (x : Fin N × Fin 3 → Bool)
    (g : Fin N × Fin 3) (b : Bool) (l : Fin N) (i : Fin n) (hne : (l, c i) ≠ g) :
    i ∈ cfg G (Function.update x g b) l ↔ i ∈ cfg G x l := by
  unfold cfg openSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, hi⟩
    have e : k = c i := hc i k hi
    subst e
    rw [Function.update_of_ne hne] at hk
    exact ⟨c i, hk, hi⟩
  · rintro ⟨k, hk, hi⟩
    have e : k = c i := hc i k hi
    subst e
    refine ⟨c i, ?_, hi⟩
    rw [Function.update_of_ne hne]
    exact hk

lemma passed_flip {N M n : ℕ} (G : Fin 3 → Finset (Fin n)) (c : Fin n → Fin 3)
    (hc : ∀ i k, i ∈ G k → k = c i) (x : Fin N × Fin 3 → Bool)
    (g : Fin N × Fin 3) (b : Bool) (t : Fin M → Fin N × Fin n)
    (hne : ∀ m, ((t m).1, c (t m).2) ≠ g) :
    passed t (cfg G (Function.update x g b)) = passed t (cfg G x) := by
  funext m
  show decide ((t m).2 ∈ cfg G (Function.update x g b) (t m).1)
    = decide ((t m).2 ∈ cfg G x (t m).1)
  exact decide_eq_decide.mpr
    (mem_cfg_flip G c hc x g b (t m).1 (t m).2 (hne m))

lemma normsq_expand {κ : Type} [Fintype κ] {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (v : κ → H) :
    ‖∑ t, v t‖ ^ 2 = ∑ t, ∑ t', RCLike.re (inner ℂ (v t) (v t')) := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [sum_inner, map_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [inner_sum, map_sum]

/-- With `2M < 3N` the signed sum of any `M`-particle quantum rate vanishes. -/
lemma quantum_alt {N M n : ℕ} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H]
    (ψ : (Fin M → Fin N × Fin n) → (Fin M → Bool) → H)
    (G : Fin 3 → Finset (Fin n))
    (hG : ∀ i, ∃ c : Fin 3, ∀ k, i ∈ G k → k = c)
    (hlt : 2 * M < 3 * N) :
    ∑ x : Fin N × Fin 3 → Bool, (∏ i, sg (x i)) * quantumRate ψ (cfg G x) = 0 := by
  choose c hc using hG
  have h1 : ∀ x : Fin N × Fin 3 → Bool,
      (∏ i, sg (x i)) * quantumRate ψ (cfg G x)
        = ∑ t : Fin M → Fin N × Fin n, ∑ t' : Fin M → Fin N × Fin n,
            (∏ i, sg (x i)) * RCLike.re (inner ℂ (ψ t (passed t (cfg G x)))
              (ψ t' (passed t' (cfg G x)))) := by
    intro x
    unfold quantumRate
    rw [normsq_expand, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun t _ => Finset.mul_sum _ _ _)
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_comm]
  refine Finset.sum_eq_zero (fun t _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun t' _ => ?_)
  have hg : ∃ g : Fin N × Fin 3, ∀ m : Fin M ⊕ Fin M,
      Sum.elim (fun m => ((t m).1, c (t m).2))
        (fun m => ((t' m).1, c (t' m).2)) m ≠ g := by
    by_contra hne
    have hsurj : Function.Surjective
        (Sum.elim (fun m : Fin M => ((t m).1, c (t m).2))
          (fun m : Fin M => ((t' m).1, c (t' m).2))) := by
      intro g
      by_contra hno
      exact hne ⟨g, fun m hm => hno ⟨m, hm⟩⟩
    have hcard := Fintype.card_le_of_surjective _ hsurj
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at hcard
    omega
  obtain ⟨g, hg⟩ := hg
  have hgt : ∀ m, ((t m).1, c (t m).2) ≠ g := fun m => hg (Sum.inl m)
  have hgt' : ∀ m, ((t' m).1, c (t' m).2) ≠ g := fun m => hg (Sum.inr m)
  refine alt_zero g (fun x => RCLike.re (inner ℂ (ψ t (passed t (cfg G x)))
              (ψ t' (passed t' (cfg G x))))) ?_
  intro x
  have e1 := passed_flip G c hc x g (!x g) t hgt
  have e2 := passed_flip G c hc x g (!x g) t' hgt'
  simp only [e1, e2]

lemma prod_sum_pow (N : ℕ) (F : (Fin 3 → Bool) → ℝ) :
    ∑ x : Fin N × Fin 3 → Bool, ∏ l : Fin N, F (fun k => x (l, k))
      = (∑ v : Fin 3 → Bool, F v) ^ N := by
  have h1 : ∑ x : Fin N × Fin 3 → Bool, ∏ l : Fin N, F (fun k => x (l, k))
      = ∑ y : Fin N → Fin 3 → Bool, ∏ l : Fin N, F (y l) :=
    (Equiv.curry (Fin N) (Fin 3) Bool).sum_comp
      (fun y : Fin N → Fin 3 → Bool => ∏ l : Fin N, F (y l))
  rw [h1]
  exact (Fintype.sum_pow F N).symm

/-- The signed sum of the coincidence rate factorises over the copies. -/
lemma wild_alt (w : World) (G : Fin 3 → Finset (Fin w.nPaths)) (o : Fin w.nOut)
    (N : ℕ) :
    ∑ x : Fin N × Fin 3 → Bool,
        (∏ i, sg (x i)) * ∏ l : Fin N, w.prob (cfg G x l) o
      = (∑ v : Fin 3 → Bool, (∏ k, sg (v k)) * w.prob (openSet G v) o) ^ N := by
  have h1 : ∀ x : Fin N × Fin 3 → Bool,
      (∏ i, sg (x i)) * ∏ l : Fin N, w.prob (cfg G x l) o
        = ∏ l : Fin N, ((∏ k : Fin 3, sg (x (l, k))) *
            w.prob (openSet G (fun k => x (l, k))) o) := by
    intro x
    rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib] <;> rfl
  exact (Finset.sum_congr rfl (fun x _ => h1 x)).trans
    (prod_sum_pow N (fun v => (∏ k, sg (v k)) * w.prob (openSet G v) o))

def threeEquiv : (Fin 3 → Bool) ≃ Bool × Bool × Bool where
  toFun v := (v 0, v 1, v 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv := by
    intro v
    funext k
    fin_cases k <;> rfl
  right_inv := by
    rintro ⟨a, b, c⟩
    rfl

lemma sum_three (F : (Fin 3 → Bool) → ℝ) :
    ∑ v : Fin 3 → Bool, F v = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, F ![a, b, c] := by
  rw [← threeEquiv.symm.sum_comp F, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Fintype.sum_prod_type] <;> rfl

lemma mem_open {n : ℕ} (G : Fin 3 → Finset (Fin n)) (v : Fin 3 → Bool) (i : Fin n) :
    i ∈ openSet G v ↔
      (v 0 = true ∧ i ∈ G 0) ∨ (v 1 = true ∧ i ∈ G 1) ∨ (v 2 = true ∧ i ∈ G 2) := by
  unfold openSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, h⟩
    fin_cases k
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

lemma openSet_eq {n : ℕ} (A B C : Finset (Fin n)) (a b c : Bool) :
    openSet ![A, B, C] ![a, b, c]
      = (bif a then A else ∅) ∪ (bif b then B else ∅) ∪ (bif c then C else ∅) := by
  ext i
  rw [mem_open]
  show (a = true ∧ i ∈ A) ∨ (b = true ∧ i ∈ B) ∨ (c = true ∧ i ∈ C) ↔ _
  cases a <;> cases b <;> cases c <;> simp [or_assoc]

lemma sgn3 (a b c : Bool) :
    ∏ k : Fin 3, sg ((![a, b, c] : Fin 3 → Bool) k) = sg a * sg b * sg c := by
  rw [Fin.prod_univ_three] <;> rfl

/-- For one copy the signed sum is exactly Sorkin's third-order term. -/
lemma local_val (w : World) (A B C : Finset (Fin w.nPaths)) (o : Fin w.nOut) :
    ∑ v : Fin 3 → Bool, (∏ k, sg (v k)) * w.prob (openSet ![A, B, C] v) o
      = I3 w A B C o := by
  rw [sum_three]
  simp only [sgn3, openSet_eq, Fintype.sum_bool]
  simp only [sg_true, sg_false, cond_true, cond_false, Finset.union_empty,
    Finset.empty_union, w.blocked]
  unfold I3
  ring

lemma group_unique {n : ℕ} {A B C : Finset (Fin n)} (hAB : Disjoint A B)
    (hBC : Disjoint B C) (hAC : Disjoint A C) (i : Fin n) :
    ∃ c : Fin 3, ∀ k, i ∈ (![A, B, C] : Fin 3 → Finset (Fin n)) k → k = c := by
  by_cases ha : i ∈ A
  · refine ⟨0, fun k hk => ?_⟩
    fin_cases k
    · rfl
    · exact (Finset.disjoint_left.mp hAB ha hk).elim
    · exact (Finset.disjoint_left.mp hAC ha hk).elim
  · by_cases hb : i ∈ B
    · refine ⟨1, fun k hk => ?_⟩
      fin_cases k
      · exact (ha hk).elim
      · rfl
      · exact (Finset.disjoint_left.mp hBC hb hk).elim
    · refine ⟨2, fun k hk => ?_⟩
      fin_cases k
      · exact (ha hk).elim
      · exact (hb hk).elim
      · rfl

theorem main : ∀ w : World, Hypothesis w → Result w := by
  rintro w ⟨A, B, C, o, hAB, hBC, hAC, h3⟩
  refine ⟨o, ?_⟩
  intro N M H _ _ ψ hψ
  by_contra hcon
  have hlt : 2 * M < 3 * N := by omega
  have hz := quantum_alt ψ ![A, B, C] (group_unique hAB hBC hAC) hlt
  have hv := wild_alt w ![A, B, C] o N
  rw [local_val] at hv
  have he : ∑ x : Fin N × Fin 3 → Bool,
        (∏ i, sg (x i)) * ∏ l : Fin N, w.prob (cfg ![A, B, C] x l) o
      = ∑ x : Fin N × Fin 3 → Bool,
        (∏ i, sg (x i)) * quantumRate ψ (cfg ![A, B, C] x) :=
    Finset.sum_congr rfl (fun x _ => by rw [hψ (cfg ![A, B, C] x)])
  have h0 : I3 w A B C o ^ N = 0 := hv.symm.trans (he.trans hz)
  exact pow_ne_zero N h3 h0

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨w0, ?_⟩
  rintro ⟨o, h⟩
  have h2 : 3 * 1 ≤ 2 * 0 := h 1 0 ℂ (fun _ _ => 0) (by
    intro S
    have h1 : ∏ l : Fin 1, w0.prob (S l) o = 0 := by
      rw [Fin.prod_univ_one] <;> rfl
    rw [h1]
    simp [quantumRate])
  omega
