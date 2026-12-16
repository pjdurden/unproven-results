-- @@ Hyp
/-- The Euclidean plane, where Smale's sixth problem is posed. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Center of mass of the point masses `m i` placed at `x i`. -/
def centerOfMass {n : ℕ} (m : Fin n → ℝ) (x : Fin n → Plane) : Plane :=
  (∑ i, m i)⁻¹ • ∑ i, m i • x i

/-- `x` is a central configuration for the masses `m`: the bodies are at distinct
points, and there is one real constant `lam` such that, for every body, the Newtonian
acceleration (gravitational constant 1) equals `lam` times its position relative to
the center of mass. -/
def IsCentralConfiguration {n : ℕ} (m : Fin n → ℝ) (x : Fin n → Plane) : Prop :=
  Function.Injective x ∧
    ∃ lam : ℝ, ∀ i : Fin n,
      ∑ j ∈ Finset.univ.erase i, (m j / ‖x j - x i‖ ^ 3) • (x j - x i)
        = lam • (x i - centerOfMass m x)

/-- Two configurations are similar if one is obtained from the other by a
nonzero scaling, an isometry of the plane, and a translation. -/
def SimilarConfig {n : ℕ} (x y : Fin n → Plane) : Prop :=
  ∃ (a : ℝ) (R : Plane ≃ₗᵢ[ℝ] Plane) (b : Plane),
    a ≠ 0 ∧ ∀ i, y i = a • R (x i) + b

/-- Smale's sixth problem (finiteness of relative equilibria / central configurations):
for every `n` and every choice of positive masses, the planar central configurations
fall into only finitely many similarity classes. -/
def Hypothesis : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∃ S : Set (Fin n → Plane), S.Finite ∧
      ∀ x : Fin n → Plane, IsCentralConfiguration m x →
        ∃ y ∈ S, SimilarConfig y x

-- @@ Stmt
/-- If the positive masses of `n` bodies in the plane all lie in a subfield `K` of the
real numbers, then in every central configuration of these masses every ratio of two
mutual distances is algebraic over `K`. For rational masses, all such ratios are
algebraic numbers. -/
def Result : Prop :=
  ∀ (K : Subfield ℝ) (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) → (∀ i, m i ∈ K) →
    ∀ x : Fin n → Plane, IsCentralConfiguration m x →
      ∀ i j k l : Fin n, k ≠ l → IsAlgebraic K (‖x i - x j‖ / ‖x k - x l‖)

-- @@ Proof
/-- Evaluations `β s` deforming the evaluation `α` near `s = t`, preserving relations. -/
structure Good {A : Type} [CommRing A] (t : ℝ) (α : A →+* ℝ) (β : ℝ → A →+* ℝ) : Prop where
  tends : ∀ a, Filter.Tendsto (fun s => β s a) (nhds t) (nhds (α a))
  van : ∀ a, α a = 0 → ∀ᶠ s in nhds t, β s a = 0

/-- `f` is a relation for `y` whose degree after applying `α` is exactly `d`. -/
structure Rel {A : Type} [CommRing A] (α : A →+* ℝ) (y : ℝ) (d : ℕ)
    (f : Polynomial A) : Prop where
  high : ∀ m, d < m → α (f.coeff m) = 0
  root : f.eval₂ α y = 0
  lead : α (f.coeff d) ≠ 0

theorem tendsto_sum_aux {ι : Type} (F : Finset ι) (u : ι → ℝ → ℝ) (v : ι → ℝ)
    (l : Filter ℝ) (h : ∀ i, Filter.Tendsto (u i) l (nhds (v i))) :
    Filter.Tendsto (fun s => ∑ i ∈ F, u i s) l (nhds (∑ i ∈ F, v i)) := by
  classical
  refine Finset.induction_on F ?_ ?_
  · simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  · intro a F' ha ih
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

section Deform

variable {A : Type} [CommRing A] {t : ℝ} {α : A →+* ℝ} {β : ℝ → A →+* ℝ}

theorem Good.transfer (hG : Good t α β) {a b : A} (h : α a = α b) :
    ∀ᶠ s in nhds t, β s a = β s b := by
  have h0 : α (a - b) = 0 := by rw [map_sub, h, sub_self]
  filter_upwards [hG.van (a - b) h0] with s hs
  rw [map_sub] at hs
  exact sub_eq_zero.1 hs

theorem tendsto_evalTwo (hG : Good t α β) {y : ℝ} {g : ℝ → ℝ}
    (hg : Filter.Tendsto g (nhds t) (nhds y)) (p : Polynomial A) :
    Filter.Tendsto (fun s => p.eval₂ (β s) (g s)) (nhds t) (nhds (p.eval₂ α y)) := by
  simp only [Polynomial.eval₂_eq_sum_range]
  exact tendsto_sum_aux _ (fun i s => β s (p.coeff i) * g s ^ i)
    (fun i => α (p.coeff i) * y ^ i) _
    fun i => (hG.tends (p.coeff i)).mul (hg.pow i)

theorem vanish_identically (hG : Good t α β) (h : Polynomial A)
    (h0 : ∀ m, α (h.coeff m) = 0) (g : ℝ → ℝ) :
    ∀ᶠ s in nhds t, h.eval₂ (β s) (g s) = 0 := by
  have H : ∀ᶠ s in nhds t, ∀ i ∈ Finset.range (h.natDegree + 1), β s (h.coeff i) = 0 :=
    (Filter.eventually_all_finset _).2 fun i _ => hG.van _ (h0 i)
  filter_upwards [H] with s hs
  rw [Polynomial.eval₂_eq_sum_range]
  exact Finset.sum_eq_zero fun i hi => by rw [hs i hi, zero_mul]

theorem vanish_of_reduction (hG : Good t α β) (y : ℝ) (g : ℝ → ℝ)
    (hred : ∀ (N : ℕ) (h : Polynomial A), Rel α y N h →
      ∃ (d : ℕ) (f : Polynomial A), d ≤ N ∧ Rel α y d f ∧
        ∀ᶠ s in nhds t, f.eval₂ (β s) (g s) = 0) :
    ∀ (N : ℕ) (h : Polynomial A), (∀ m, N ≤ m → α (h.coeff m) = 0) →
      h.eval₂ α y = 0 → ∀ᶠ s in nhds t, h.eval₂ (β s) (g s) = 0 := by
  intro N
  induction N with
  | zero =>
    intro h h0 _
    exact vanish_identically hG h (fun m => h0 m (Nat.zero_le m)) g
  | succ N ih =>
    intro h h0 hy
    by_cases hN : α (h.coeff N) = 0
    · refine ih h (fun m hm => ?_) hy
      rcases Nat.eq_or_lt_of_le hm with e | e
      · rw [← e]
        exact hN
      · exact h0 m e
    · obtain ⟨d, f, hdN, hf, hfs⟩ := hred N h ⟨fun m hm => h0 m hm, hy, hN⟩
      have hdeg : ∀ m, N ≤ m → α ((Polynomial.C (f.coeff d) * h
          - Polynomial.C (h.coeff N) * (Polynomial.X ^ (N - d) * f)).coeff m) = 0 := by
        intro m hm
        have hle : N - d ≤ m := by omega
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow_mul', if_pos hle, map_sub, map_mul, map_mul]
        rcases Nat.eq_or_lt_of_le hm with e | e
        · have e2 : m - (N - d) = d := by omega
          rw [e2, ← e]
          ring
        · have e3 : d < m - (N - d) := by omega
          rw [h0 m e, hf.high _ e3]
          ring
      have hev : (Polynomial.C (f.coeff d) * h
          - Polynomial.C (h.coeff N) * (Polynomial.X ^ (N - d) * f)).eval₂ α y = 0 := by
        simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, hy, hf.root, mul_zero, sub_zero]
      have key := ih _ hdeg hev
      have hne : ∀ᶠ s in nhds t, β s (f.coeff d) ≠ 0 :=
        (hG.tends (f.coeff d)).eventually_ne hf.lead
      filter_upwards [key, hfs, hne] with s h1 h2 h3
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, h2,
        mul_zero, sub_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_left h3

theorem sign_change (P : Polynomial ℝ) (y : ℝ) (h0 : P.eval y = 0)
    (h1 : (Polynomial.derivative P).eval y ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ a ∈ Metric.ball y ε, ∃ b ∈ Metric.ball y ε, P.eval a < 0 ∧ 0 < P.eval b := by
  have hball : Metric.ball y ε ∈ nhds y := Metric.ball_mem_nhds y hε
  have ha : ∃ a ∈ Metric.ball y ε, P.eval a < 0 := by
    by_contra hcon
    have hmin : ∀ᶠ z in nhds y, P.eval y ≤ P.eval z := by
      filter_upwards [hball] with z hz
      rw [h0]
      exact not_lt.1 fun h => hcon ⟨z, hz, h⟩
    have hmin' : IsLocalMin (fun z => P.eval z) y := hmin
    exact h1 (hmin'.hasDerivAt_eq_zero (P.hasDerivAt y))
  have hb : ∃ b ∈ Metric.ball y ε, 0 < P.eval b := by
    by_contra hcon
    have hmax : ∀ᶠ z in nhds y, P.eval z ≤ P.eval y := by
      filter_upwards [hball] with z hz
      rw [h0]
      exact not_lt.1 fun h => hcon ⟨z, hz, h⟩
    have hmax' : IsLocalMax (fun z => P.eval z) y := hmax
    exact h1 (hmax'.hasDerivAt_eq_zero (P.hasDerivAt y))
  obtain ⟨a, ha1, ha2⟩ := ha
  obtain ⟨b, hb1, hb2⟩ := hb
  exact ⟨a, ha1, b, hb1, ha2, hb2⟩

theorem exists_root_function (hG : Good t α β) (y : ℝ) (f : Polynomial A)
    (hfy : f.eval₂ α y = 0) (hder : (Polynomial.derivative f).eval₂ α y ≠ 0) :
    ∃ g : ℝ → ℝ, Filter.Tendsto g (nhds t) (nhds y) ∧
      ∀ᶠ s in nhds t, f.eval₂ (β s) (g s) = 0 := by
  have hcont : ∀ s, Continuous fun z : ℝ => f.eval₂ (β s) z := by
    intro s
    have h := (f.map (β s)).continuous
    simpa only [Polynomial.eval_map] using h
  have hnear : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ s in nhds t, ∃ w ∈ Metric.ball y ε, f.eval₂ (β s) w = 0 := by
    intro ε hε
    have e0 : (f.map α).eval y = 0 := by
      rw [Polynomial.eval_map]
      exact hfy
    have e1 : (Polynomial.derivative (f.map α)).eval y ≠ 0 := by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      exact hder
    obtain ⟨a, ha, b, hb, hPa, hPb⟩ := sign_change (f.map α) y e0 e1 ε hε
    rw [Polynomial.eval_map] at hPa hPb
    have h1 : ∀ᶠ s in nhds t, f.eval₂ (β s) a < 0 :=
      (tendsto_evalTwo hG (y := a) (g := fun _ => a) tendsto_const_nhds f)
        (Iio_mem_nhds hPa)
    have h2 : ∀ᶠ s in nhds t, 0 < f.eval₂ (β s) b :=
      (tendsto_evalTwo hG (y := b) (g := fun _ => b) tendsto_const_nhds f)
        (Ioi_mem_nhds hPb)
    filter_upwards [h1, h2] with s hs1 hs2
    have hmem : (0 : ℝ) ∈ Set.Icc (f.eval₂ (β s) a) (f.eval₂ (β s) b) :=
      ⟨hs1.le, hs2.le⟩
    obtain ⟨w, hw, hw0⟩ := (convex_ball y ε).isPreconnected.intermediate_value ha hb
      (hcont s).continuousOn hmem
    exact ⟨w, hw, hw0⟩
  have hclose : ∀ s : ℝ, ∃ z : ℝ, (∃ w, f.eval₂ (β s) w = 0) →
      f.eval₂ (β s) z = 0 ∧ ∀ w, f.eval₂ (β s) w = 0 → dist y z ≤ dist y w := by
    intro s
    by_cases hw : ∃ w, f.eval₂ (β s) w = 0
    · have hcl : IsClosed {z : ℝ | f.eval₂ (β s) z = 0} :=
        isClosed_eq (hcont s) continuous_const
      obtain ⟨z, hz, hzd⟩ := hcl.exists_infDist_eq_dist hw y
      exact ⟨z, fun _ => ⟨hz, fun w hw' =>
        hzd.symm.le.trans (Metric.infDist_le_dist_of_mem hw')⟩⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose g hg using hclose
  refine ⟨g, Metric.tendsto_nhds.2 fun ε hε => ?_, ?_⟩
  · filter_upwards [hnear ε hε] with s hs
    obtain ⟨w, hw, hw0⟩ := hs
    have h2 := (hg s ⟨w, hw0⟩).2 w hw0
    have h3 : dist w y < ε := hw
    rw [dist_comm] at h3
    rw [dist_comm]
    exact lt_of_le_of_lt h2 h3
  · filter_upwards [hnear 1 one_pos] with s hs
    obtain ⟨w, hw, hw0⟩ := hs
    exact (hg s ⟨w, hw0⟩).1

theorem step (hG : Good t α β) (y : ℝ) :
    ∃ g : ℝ → ℝ, Good t (Polynomial.eval₂RingHom α y)
      (fun s => Polynomial.eval₂RingHom (β s) (g s)) := by
  classical
  suffices H : ∃ g : ℝ → ℝ, Filter.Tendsto g (nhds t) (nhds y) ∧
      ∀ (N : ℕ) (h : Polynomial A), (∀ m, N ≤ m → α (h.coeff m) = 0) →
        h.eval₂ α y = 0 → ∀ᶠ s in nhds t, h.eval₂ (β s) (g s) = 0 by
    obtain ⟨g, hg, hv⟩ := H
    refine ⟨g, ⟨fun p => ?_, fun p hp => ?_⟩⟩
    · exact tendsto_evalTwo hG hg p
    · have hp' : p.eval₂ α y = 0 := hp
      exact hv (p.natDegree + 1) p (fun m hm => by
        have hlt : p.natDegree < m := hm
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, map_zero]) hp'
  by_cases hS : ∃ d, ∃ f : Polynomial A, Rel α y d f
  · obtain ⟨d, ⟨f, hf⟩, hmin⟩ : ∃ d, (∃ f : Polynomial A, Rel α y d f) ∧
        ∀ N, (∃ f : Polynomial A, Rel α y N f) → d ≤ N :=
      ⟨Nat.find hS, Nat.find_spec hS, fun N hN => Nat.find_min' hS hN⟩
    have hd : d ≠ 0 := by
      intro hd0
      have h := hf.root
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ'] at h
      have h0 : ∑ i ∈ Finset.range f.natDegree, α (f.coeff (i + 1)) * y ^ (i + 1) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have hi : d < i + 1 := by omega
          rw [hf.high (i + 1) hi, zero_mul]
      rw [h0, zero_add, pow_zero, mul_one] at h
      have hl := hf.lead
      rw [hd0] at hl
      exact hl h
    have hder : (Polynomial.derivative f).eval₂ α y ≠ 0 := by
      intro h
      have hrel : Rel α y (d - 1) (Polynomial.derivative f) := by
        refine ⟨fun m hm => ?_, h, ?_⟩
        · have hm' : d < m + 1 := by omega
          rw [Polynomial.coeff_derivative, map_mul, hf.high (m + 1) hm', zero_mul]
        · have hd1 : d - 1 + 1 = d := by omega
          rw [Polynomial.coeff_derivative, hd1, map_mul, map_add, map_natCast, map_one]
          exact mul_ne_zero hf.lead (by positivity)
      have hle := hmin (d - 1) ⟨_, hrel⟩
      omega
    obtain ⟨g, hg, hgs⟩ := exists_root_function hG y f hf.root hder
    exact ⟨g, hg, vanish_of_reduction hG y g
      fun N h hN => ⟨d, f, hmin N ⟨h, hN⟩, hf, hgs⟩⟩
  · exact ⟨fun _ => y, tendsto_const_nhds, vanish_of_reduction hG y _
      fun N h hN => absurd ⟨N, h, hN⟩ hS⟩

theorem ev_C (γ : A →+* ℝ) (y : ℝ) (a : A) :
    Polynomial.eval₂RingHom γ y (Polynomial.C a) = γ a := by
  simp

theorem ev_X (γ : A →+* ℝ) (y : ℝ) :
    Polynomial.eval₂RingHom γ y Polynomial.X = y := by
  simp

end Deform

theorem tower_pack (K : Subfield ℝ) (t : ℝ) (L : List ℝ) (A : Type) [iA : CommRing A]
    (α : A →+* ℝ) (β : ℝ → A →+* ℝ) (hG : Good t α β)
    (hK : ∀ k ∈ K, ∃ a, α a = k ∧ ∀ s, β s a = k)
    (hT : ∃ a, α a = t ∧ ∀ s, β s a = s)
    (hL : ∀ y ∈ L, ∃ a, α a = y) :
    ∃ (A : Type) (_ : CommRing A) (α : A →+* ℝ) (β : ℝ → A →+* ℝ), Good t α β ∧
      (∀ k ∈ K, ∃ a, α a = k ∧ ∀ s, β s a = k) ∧
      (∃ a, α a = t ∧ ∀ s, β s a = s) ∧
      ∀ y ∈ L, ∃ a, α a = y :=
  ⟨A, iA, α, β, hG, hK, hT, hL⟩

theorem tower (K : Subfield ℝ) (t : ℝ) (ht : Transcendental K t) (L : List ℝ) :
    ∃ (A : Type) (_ : CommRing A) (α : A →+* ℝ) (β : ℝ → A →+* ℝ), Good t α β ∧
      (∀ k ∈ K, ∃ a, α a = k ∧ ∀ s, β s a = k) ∧
      (∃ a, α a = t ∧ ∀ s, β s a = s) ∧
      ∀ y ∈ L, ∃ a, α a = y := by
  induction L with
  | nil =>
    refine tower_pack K t [] (Polynomial K) (Polynomial.eval₂RingHom (algebraMap K ℝ) t)
      (fun s => Polynomial.eval₂RingHom (algebraMap K ℝ) s) ⟨?_, ?_⟩ ?_ ?_ ?_
    · intro p
      have h : Continuous fun z : ℝ => Polynomial.eval₂ (algebraMap K ℝ) z p := by
        have h := (p.map (algebraMap K ℝ)).continuous
        simpa only [Polynomial.eval_map] using h
      exact h.tendsto t
    · intro p hp
      have hp' : Polynomial.aeval t p = 0 := by
        rw [Polynomial.aeval_def]
        exact hp
      have h0 : p = 0 := (transcendental_iff.1 ht) p hp'
      exact Filter.Eventually.of_forall fun s => by rw [h0, map_zero]
    · intro k hk
      have hc : algebraMap K ℝ (⟨k, hk⟩ : K) = k := by
        first
          | rfl
          | simp
      exact ⟨Polynomial.C (⟨k, hk⟩ : K),
        (ev_C (algebraMap K ℝ) t (⟨k, hk⟩ : K)).trans hc,
        fun s => (ev_C (algebraMap K ℝ) s (⟨k, hk⟩ : K)).trans hc⟩
    · exact ⟨Polynomial.X, ev_X (algebraMap K ℝ) t, fun s => ev_X (algebraMap K ℝ) s⟩
    · intro y hy
      simp at hy
  | cons y L ih =>
    obtain ⟨A, iA, α, β, hG, hK, ⟨T, hT, hTs⟩, hL⟩ := ih
    obtain ⟨g, hg⟩ := step hG y
    refine tower_pack K t (y :: L) (Polynomial A) (Polynomial.eval₂RingHom α y)
      (fun s => Polynomial.eval₂RingHom (β s) (g s)) hg ?_ ?_ ?_
    · intro k hk
      obtain ⟨a, ha, has⟩ := hK k hk
      exact ⟨Polynomial.C a, (ev_C α y a).trans ha,
        fun s => (ev_C (β s) (g s) a).trans (has s)⟩
    · exact ⟨Polynomial.C T, (ev_C α y T).trans hT,
        fun s => (ev_C (β s) (g s) T).trans (hTs s)⟩
    · intro z hz
      rcases List.mem_cons.1 hz with e | hz'
      · exact ⟨Polynomial.X, (ev_X α y).trans e.symm⟩
      · obtain ⟨a, ha⟩ := hL z hz'
        exact ⟨Polynomial.C a, (ev_C α y a).trans ha⟩

theorem exists_list {ι : Type} [Finite ι] (f : ι → ℝ) : ∃ L : List ℝ, ∀ a, f a ∈ L :=
  ⟨(Set.finite_range f).toFinset.toList, fun a =>
    Finset.mem_toList.2 ((Set.finite_range f).mem_toFinset.2 ⟨a, rfl⟩)⟩

theorem ratio_similar {n : ℕ} {x y : Fin n → Plane} (h : SimilarConfig y x)
    (i j k l : Fin n) :
    ‖x i - x j‖ / ‖x k - x l‖ = ‖y i - y j‖ / ‖y k - y l‖ := by
  obtain ⟨a, R, b, ha, hx⟩ := h
  have hd : ∀ p q, ‖x p - x q‖ = |a| * ‖y p - y q‖ := by
    intro p q
    rw [hx p, hx q, add_sub_add_right_eq_sub, ← smul_sub, ← map_sub, norm_smul,
      Real.norm_eq_abs, LinearIsometryEquiv.norm_map]
  rw [hd i j, hd k l, mul_div_mul_left _ _ (abs_ne_zero.2 ha)]

theorem plane_norm_sq (u v : Plane) :
    ‖u - v‖ * ‖u - v‖ = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  have h := EuclideanSpace.norm_eq (u - v)
  have h2 : ‖u - v‖ ^ 2 = ∑ i, ‖(u - v) i‖ ^ 2 := by
    rw [h]
    exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  rw [← sq, h2, Fin.sum_univ_two]
  simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

theorem plane_ext {u v : Plane} (h : ∀ c, u c = v c) : u = v := by
  have h1 := plane_norm_sq u v
  have h2 : ‖u - v‖ * ‖u - v‖ = 0 := by
    rw [h1, h 0, h 1]
    ring
  exact sub_eq_zero.1 (norm_eq_zero.1 (mul_self_eq_zero.1 h2))

theorem exists_point (f : Fin 2 → ℝ) : ∃ u : Plane, ∀ c, u c = f c :=
  ⟨WithLp.toLp 2 f, fun _ => rfl⟩

theorem coord_smul (a : ℝ) (u : Plane) (c : Fin 2) : (a • u) c = a * u c := rfl

theorem coord_sub (u v : Plane) (c : Fin 2) : (u - v) c = u c - v c := rfl

theorem coord_sum {ι : Type} (s : Finset ι) (f : ι → Plane) (c : Fin 2) :
    (∑ j ∈ s, f j) c = ∑ j ∈ s, f j c := by
  let φ : Plane →+ ℝ :=
    { toFun := fun v => v c
      map_zero' := by rfl
      map_add' := by
        intro u v
        rfl }
  exact map_sum φ f s

theorem coord_com {n : ℕ} (m : Fin n → ℝ) (x : Fin n → Plane) (c : Fin 2) :
    (centerOfMass m x) c = (∑ r, m r)⁻¹ * ∑ q, m q * x q c := by
  unfold centerOfMass
  rw [coord_smul, coord_sum]
  exact congrArg (fun r : ℝ => (∑ r, m r)⁻¹ * r)
    (Finset.sum_congr rfl fun q _ => coord_smul (m q) (x q) c)

theorem left_coord {n : ℕ} (m : Fin n → ℝ) (x : Fin n → Plane) (p : Fin n) (c : Fin 2) :
    (∑ q ∈ Finset.univ.erase p, (m q / ‖x q - x p‖ ^ 3) • (x q - x p)) c
      = ∑ q ∈ Finset.univ.erase p, m q / ‖x q - x p‖ ^ 3 * (x q c - x p c) := by
  rw [coord_sum]
  exact Finset.sum_congr rfl fun q _ => by rw [coord_smul, coord_sub]

theorem right_coord {n : ℕ} (m : Fin n → ℝ) (x : Fin n → Plane) (lam : ℝ) (p : Fin n)
    (c : Fin 2) :
    (lam • (x p - centerOfMass m x)) c
      = lam * (x p c - (∑ r, m r)⁻¹ * ∑ q, m q * x q c) := by
  rw [coord_smul, coord_sub, coord_com]

theorem main : Hypothesis → Result := by
  intro hyp K n m hm hmK x hx i j k l hkl
  by_contra hr
  have ht : Transcendental K (‖x i - x j‖ / ‖x k - x l‖) := hr
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = ‖x i - x j‖ / ‖x k - x l‖ := ⟨_, rfl⟩
  rw [← htdef] at ht
  obtain ⟨hinj, lam, hlam⟩ := hx
  obtain ⟨L1, hL1⟩ := exists_list (fun q : Fin n × Fin 2 => x q.1 q.2)
  obtain ⟨L2, hL2⟩ := exists_list (fun q : Fin n × Fin n => ‖x q.1 - x q.2‖)
  obtain ⟨L3, hL3⟩ := exists_list (fun q : Fin n × Fin n => ‖x q.1 - x q.2‖⁻¹)
  obtain ⟨L4, hL4⟩ := exists_list (fun q : Fin n × Fin n => Real.sqrt ‖x q.1 - x q.2‖)
  obtain ⟨A, iA, α, β, hG, hK, ⟨T, hT, hTs⟩, hL⟩ :=
    tower K t ht (L1 ++ (L2 ++ (L3 ++ (L4 ++ [lam]))))
  have hX' : ∀ (p : Fin n) (c : Fin 2), ∃ a, α a = x p c := fun p c =>
    hL _ (List.mem_append.2 (Or.inl (hL1 (p, c))))
  have hD' : ∀ p q : Fin n, ∃ a, α a = ‖x p - x q‖ := fun p q =>
    hL _ (List.mem_append.2 (Or.inr (List.mem_append.2 (Or.inl (hL2 (p, q))))))
  have hE' : ∀ p q : Fin n, ∃ a, α a = ‖x p - x q‖⁻¹ := fun p q =>
    hL _ (List.mem_append.2 (Or.inr (List.mem_append.2 (Or.inr
      (List.mem_append.2 (Or.inl (hL3 (p, q))))))))
  have hQ' : ∀ p q : Fin n, ∃ a, α a = Real.sqrt ‖x p - x q‖ := fun p q =>
    hL _ (List.mem_append.2 (Or.inr (List.mem_append.2 (Or.inr
      (List.mem_append.2 (Or.inr (List.mem_append.2 (Or.inl (hL4 (p, q))))))))))
  have hl' : ∃ a, α a = lam := hL _ (by simp)
  have hM' : ∀ p : Fin n, ∃ a, α a = m p ∧ ∀ s, β s a = m p := fun p => hK (m p) (hmK p)
  choose X hX using hX'
  choose D hD using hD'
  choose E hE using hE'
  choose Q hQ using hQ'
  choose M hM hMs using hM'
  obtain ⟨Lm, hLm⟩ := hl'
  obtain ⟨W, hW, hWs⟩ := hK ((∑ p, m p)⁻¹) (inv_mem (sum_mem fun p _ => hmK p))
  have hne : ‖x k - x l‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hinj.ne hkl))
  have r1 : ∀ᶠ s in nhds t, ∀ p q : Fin n,
      β s (D p q * D p q) = β s ((X p 0 - X q 0) ^ 2 + (X p 1 - X q 1) ^ 2) := by
    refine Filter.eventually_all.2 fun p => Filter.eventually_all.2 fun q => hG.transfer ?_
    simp only [map_mul, map_add, map_pow, map_sub, hD, hX]
    exact plane_norm_sq (x p) (x q)
  have r2 : ∀ᶠ s in nhds t, ∀ p q : Fin n, β s (Q p q ^ 2) = β s (D p q) := by
    refine Filter.eventually_all.2 fun p => Filter.eventually_all.2 fun q => hG.transfer ?_
    simp only [map_pow, hQ, hD]
    exact Real.sq_sqrt (norm_nonneg _)
  have r3 : ∀ᶠ s in nhds t, ∀ p q : Fin n, p ≠ q → β s (D p q * E p q) = β s 1 := by
    refine Filter.eventually_all.2 fun p => Filter.eventually_all.2 fun q => ?_
    by_cases h : p = q
    · exact Filter.Eventually.of_forall fun s hn => absurd h hn
    · have h1 : α (D p q * E p q) = α 1 := by
        simp only [map_mul, map_one, hD, hE]
        exact mul_inv_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 (hinj.ne h)))
      filter_upwards [hG.transfer h1] with s hs
      intro _
      exact hs
  have r4 : ∀ᶠ s in nhds t, ∀ (p : Fin n) (c : Fin 2),
      β s (∑ q ∈ Finset.univ.erase p, M q * E q p ^ 3 * (X q c - X p c))
        = β s (Lm * (X p c - W * ∑ q, M q * X q c)) := by
    refine Filter.eventually_all.2 fun p => Filter.eventually_all.2 fun c => hG.transfer ?_
    have h : ∑ q ∈ Finset.univ.erase p, m q / ‖x q - x p‖ ^ 3 * (x q c - x p c)
        = lam * (x p c - (∑ r, m r)⁻¹ * ∑ q, m q * x q c) :=
      (left_coord m x p c).symm.trans
        ((congrArg (fun v : Plane => v c) (hlam p)).trans (right_coord m x lam p c))
    simp only [map_sum, map_mul, map_sub, map_pow, hM, hE, hX, hLm, hW]
    rw [← h]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [inv_pow, div_eq_mul_inv]
  have r5 : ∀ᶠ s in nhds t, β s (D i j) = β s (T * D k l) := by
    refine hG.transfer ?_
    simp only [map_mul, hD, hT]
    exact ((eq_div_iff hne).1 htdef).symm
  obtain ⟨S, hSf, hS⟩ := hyp n m hm
  have hmem : ((fun y : Fin n → Plane => ‖y i - y j‖ / ‖y k - y l‖) '' S) ∈ nhds t := by
    filter_upwards [r1, r2, r3, r4, r5] with s h1 h2 h3 h4 h5
    have hz' : ∀ p : Fin n, ∃ u : Plane, ∀ c, u c = β s (X p c) := fun p =>
      exists_point (fun c => β s (X p c))
    choose z hz using hz'
    have hzD : ∀ p q, ‖z p - z q‖ = β s (D p q) := by
      intro p q
      have hnn : 0 ≤ β s (D p q) := by
        rw [← h2 p q, map_pow]
        exact sq_nonneg _
      have h := h1 p q
      simp only [map_mul, map_add, map_pow, map_sub] at h
      have h' := plane_norm_sq (z p) (z q)
      simp only [hz] at h'
      have hN := norm_nonneg (z p - z q)
      rcases mul_self_eq_mul_self_iff.1 (h'.trans h.symm) with e | e
      · exact e
      · linarith
    have hcc : IsCentralConfiguration m z := by
      refine ⟨fun p q hpq => ?_, β s Lm, fun p => ?_⟩
      · by_contra hpq'
        have h := h3 p q hpq'
        rw [map_mul, map_one, ← hzD p q, hpq, sub_self, norm_zero, zero_mul] at h
        exact zero_ne_one h
      · refine plane_ext fun c => ?_
        rw [left_coord, right_coord]
        have h := h4 p c
        simp only [map_sum, map_mul, map_sub, map_pow, hMs, hWs] at h
        simp only [hz]
        rw [← h]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqp : q ≠ p := Finset.ne_of_mem_erase hq
        have h6 := h3 q p hqp
        rw [map_mul, map_one] at h6
        have h7 : β s (E q p) = (β s (D q p))⁻¹ := eq_inv_of_mul_eq_one_right h6
        rw [hzD q p, h7, inv_pow, div_eq_mul_inv]
    have hDne : β s (D k l) ≠ 0 := by
      intro h0
      have h := h3 k l hkl
      rw [map_mul, map_one, h0, zero_mul] at h
      exact zero_ne_one h
    obtain ⟨y, hyS, hy⟩ := hS z hcc
    refine ⟨y, hyS, ?_⟩
    show ‖y i - y j‖ / ‖y k - y l‖ = s
    rw [← ratio_similar hy i j k l, hzD i j, hzD k l, h5, map_mul, hTs]
    exact mul_div_cancel_right₀ _ hDne
  exact infinite_of_mem_nhds t hmem (hSf.image _)
