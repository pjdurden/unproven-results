-- @@ Hyp
/-- F4 is the last Fermat prime: `2^(2^n) + 1` is composite for every `n > 4`.
Since `2^(2^n) + 1 > 1`, being composite is the same as not being prime. -/
def Hypothesis : Prop :=
  ∀ n : ℕ, 4 < n → ¬ Nat.Prime (2 ^ (2 ^ n) + 1)

-- @@ Stmt
/-- In a finite ring where 2 is invertible and every unit has 2-power order,
every element satisfies `x ^ 65537 = x`. -/
def Result : Prop :=
  ∀ (R : Type) [Ring R] [Finite R], IsUnit (2 : R) →
    (∀ u : Rˣ, ∃ k : ℕ, u ^ (2 ^ k) = 1) → ∀ x : R, x ^ 65537 = x

-- @@ Proof
lemma pow_idem {A : Type} [Monoid A] [Finite A] (a : A) :
    ∃ t : ℕ, 0 < t ∧ a ^ t * a ^ t = a ^ t := by
  have key : ∀ i j : ℕ, i < j → a ^ i = a ^ j →
      ∃ t : ℕ, 0 < t ∧ a ^ t * a ^ t = a ^ t := by
    intro i j hij h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have hs : ∀ s : ℕ, a ^ (i + (d + 1) * s) = a ^ i := by
      intro s
      induction s with
      | zero => simp
      | succ s ih =>
        have e : i + (d + 1) * (s + 1) = (i + d + 1) + (d + 1) * s := by ring
        rw [e, pow_add a (i + d + 1) ((d + 1) * s), ← h, ← pow_add, ih]
    refine ⟨(d + 1) * (i + 1), by positivity, ?_⟩
    have e1 : (d + 1) * (i + 1) + (d + 1) * (i + 1)
        = (i + (d + 1) * (i + 1)) + (d * (i + 1) + 1) := by ring
    have e2 : (d + 1) * (i + 1) = i + (d * (i + 1) + 1) := by ring
    calc a ^ ((d + 1) * (i + 1)) * a ^ ((d + 1) * (i + 1))
        = a ^ ((i + (d + 1) * (i + 1)) + (d * (i + 1) + 1)) := by
          rw [← pow_add, e1]
      _ = a ^ i * a ^ (d * (i + 1) + 1) := by
          rw [pow_add a (i + (d + 1) * (i + 1)) (d * (i + 1) + 1), hs]
      _ = a ^ ((d + 1) * (i + 1)) := by rw [← pow_add, ← e2]
  obtain ⟨i, j, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => a ^ n)
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · exact key i j h1 h
  · exact key j i h1 h.symm

lemma p2 (a : ℕ) : 2 ^ a = 1 ∨ 2 ^ a = 2 ∨ ∃ c : ℕ, 2 ^ a = 4 * c ∧ 0 < c := by
  rcases a with _ | _ | a
  · left; norm_num
  · right; left; norm_num
  · right; right
    exact ⟨2 ^ a, by ring, Nat.two_pow_pos a⟩

lemma odd_factor (e r : ℕ) :
    ∃ S : ℕ, (2 * e + 1) ^ (2 * r + 1) = 2 * e * (2 * S + 1) + 1 ∧ (r = 0 ∨ 0 < S) := by
  induction r with
  | zero => exact ⟨0, by ring, Or.inl rfl⟩
  | succ r ih =>
    obtain ⟨S, hS, -⟩ := ih
    refine ⟨S * (4 * e ^ 2 + 4 * e + 1) + 2 * e ^ 2 + 2 * e + e + 1, ?_,
      Or.inr (Nat.succ_pos _)⟩
    have e1 : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by ring
    rw [e1, pow_add, hS]
    ring

lemma two_odd : ∀ n : ℕ, n ≠ 0 → ∃ j r : ℕ, n = 2 ^ j * (2 * r + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.even_or_odd' n with ⟨c, h | h⟩
    · obtain ⟨j, r, hc⟩ := ih c (by omega) (by omega)
      refine ⟨j + 1, r, ?_⟩
      calc n = 2 * c := h
        _ = 2 * (2 ^ j * (2 * r + 1)) := congrArg (fun z => 2 * z) hc
        _ = 2 ^ (j + 1) * (2 * r + 1) := by ring
    · refine ⟨0, c, ?_⟩
      rw [pow_zero, one_mul]
      exact h

lemma odd_dvd (y r : ℕ) : y + 2 ∣ (y + 1) ^ (2 * r + 1) + 1 := by
  induction r with
  | zero => exact ⟨1, by ring⟩
  | succ r ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + (y + 1) ^ (2 * r + 1) * y, ?_⟩
    have e : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by ring
    rw [e, pow_add (y + 1) (2 * r + 1) 2]
    generalize (y + 1) ^ (2 * r + 1) = A at hc ⊢
    calc A * (y + 1) ^ 2 + 1 = (A + 1) + A * (y * (y + 2)) := by ring
      _ = (y + 2) * c + A * (y * (y + 2)) := by rw [hc]
      _ = (y + 2) * (c + A * y) := by ring

lemma fermat_exp (m : ℕ) (hm : m ≠ 0) (hP : (2 ^ m + 1).Prime) : ∃ j : ℕ, m = 2 ^ j := by
  obtain ⟨j, r, hmj⟩ := two_odd m hm
  by_cases hr : r = 0
  · refine ⟨j, ?_⟩
    rw [hmj, hr]
    ring
  · exfalso
    rw [hmj] at hP
    obtain ⟨y, hy⟩ : ∃ y : ℕ, 2 ^ (2 ^ j) = y + 1 :=
      ⟨2 ^ (2 ^ j) - 1, (Nat.sub_add_cancel (Nat.two_pow_pos (2 ^ j))).symm⟩
    have d := odd_dvd y r
    rw [← hy, ← pow_mul] at d
    have h4 : 2 ^ j < 2 ^ j * (2 * r + 1) :=
      lt_mul_of_one_lt_right (Nat.two_pow_pos j) (by omega)
    have h3 : 2 ^ (2 ^ j) < 2 ^ (2 ^ j * (2 * r + 1)) :=
      Nat.pow_lt_pow_right (by norm_num) h4
    rw [hy] at h3
    rcases (Nat.dvd_prime hP).1 d with h | h
    · omega
    · have h5 : y + 1 = 2 ^ (2 ^ j * (2 * r + 1)) := Nat.succ.inj h
      exact absurd h5 (ne_of_lt h3)

lemma arith (H : Hypothesis) (p n m : ℕ) (hp : p.Prime) (hn : n ≠ 0) (hp2 : p ≠ 2)
    (h : p ^ n = 2 ^ m + 1) : 2 ^ m ∣ 65536 := by
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨r, rfl⟩ := he
    have hr : r ≠ 0 := by omega
    obtain ⟨s, hs⟩ : ∃ s, p ^ r = s + 2 :=
      ⟨p ^ r - 2, by have := Nat.one_lt_pow hr hp.one_lt; omega⟩
    rw [pow_add, hs] at h
    have hfac : (s + 1) * (s + 3) = 2 ^ m := by nlinarith [h]
    obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ hfac)
    obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ hfac)
    have hs1 : s = 1 := by
      rcases p2 a with h1 | h1 | ⟨c, h1, hc⟩ <;>
        rcases p2 b with h2 | h2 | ⟨d, h2, hd⟩ <;> omega
    subst hs1
    rw [← hfac]
    norm_num
  · obtain ⟨r, rfl⟩ := ho
    obtain ⟨e, rfl⟩ := hp.odd_of_ne_two hp2
    obtain ⟨S, hS, hr⟩ := odd_factor e r
    have hfac : 2 * e * (2 * S + 1) = 2 ^ m := by
      rw [hS] at h
      exact Nat.succ.inj h
    obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ hfac)
    have hS0 : S = 0 := by
      rcases p2 a with h1 | h1 | ⟨c, h1, hc⟩ <;> omega
    have hr0 : r = 0 := by
      rcases hr with h1 | h1
      · exact h1
      · omega
    subst hr0
    have h' : 2 * e + 1 = 2 ^ m + 1 := by
      rw [← h]; ring
    have hP : (2 ^ m + 1).Prime := by
      rw [← h']; exact hp
    have hm : m ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at h'
      omega
    obtain ⟨j, hj⟩ := fermat_exp m hm hP
    rw [hj] at hP ⊢
    have hj4 : j ≤ 4 := by
      by_contra hc
      exact H j (not_le.1 hc) hP
    clear hP hj
    interval_cases j <;> norm_num

lemma field_case (H : Hypothesis) {K : Type} [Field K] [Finite K] (h2 : (2 : K) ≠ 0)
    (hu : ∀ a : K, a ≠ 0 → ∃ k : ℕ, a ^ (2 ^ k) = 1) (N : ℕ) (hN : 65536 ∣ N)
    (a : K) (ha : a ≠ 0) : a ^ N = 1 := by
  haveI := Fintype.ofFinite K
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  obtain ⟨k, hk⟩ := hu (g : K) g.ne_zero
  have hgk : g ^ (2 ^ k) = 1 :=
    Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact hk)
  have ho : orderOf g ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one hgk
  have hoc : orderOf g = Nat.card Kˣ := orderOf_eq_card_of_forall_mem_zpowers hg
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 ho
  have hcu : Nat.card Kˣ = 2 ^ m := hoc.symm.trans hm
  have hcu' := hcu
  rw [Nat.card_units] at hcu'
  obtain ⟨p, hchar⟩ := CharP.exists K
  haveI := hchar
  obtain ⟨n, hp, hc⟩ := FiniteField.card K p
  have hp2 : p ≠ 2 := by
    intro h
    have h0 : ((p : ℕ) : K) = 0 := CharP.cast_eq_zero K p
    rw [h] at h0
    exact h2 (by exact_mod_cast h0)
  have hcard : Nat.card K = p ^ (n : ℕ) := by
    rw [Nat.card_eq_fintype_card, hc]
  have hpos : 0 < Nat.card K := Nat.card_pos
  have h1 : p ^ (n : ℕ) = 2 ^ m + 1 := by
    rw [← hcard]; omega
  have hd := arith H p n m hp n.ne_zero hp2 h1
  have hd2 : orderOf (Units.mk0 a ha) ∣ N := by
    have h3 : orderOf (Units.mk0 a ha) ∣ Nat.card Kˣ := orderOf_dvd_natCard _
    rw [hcu] at h3
    exact (h3.trans hd).trans hN
  have h3 : (Units.mk0 a ha) ^ N = 1 := orderOf_dvd_iff_pow_eq_one.1 hd2
  have h4 := congrArg Units.val h3
  rw [Units.val_pow_eq_pow_val, Units.val_one, Units.val_mk0] at h4
  exact h4

lemma local_case (H : Hypothesis) {A : Type} [CommRing A] [Finite A] {K : Type} [Field K]
    (f : A →+* K) (hf : Function.Surjective f)
    (h2 : ∃ k : ℕ, (2 : A) ^ (2 ^ k) = 1)
    (hu : ∀ a b : A, a * b = 1 → ∃ k : ℕ, a ^ (2 ^ k) = 1)
    (M N : ℕ) (hN : 65536 ∣ N) (hM : M = N + 1) (x : A) : (f x) ^ M = f x := by
  haveI : Finite K := Finite.of_surjective f hf
  have h2K : (2 : K) ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := h2
    have hz : (2 : ℕ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
    have e : f 2 = 2 := map_ofNat f 2
    have h := congrArg f hk
    rw [map_pow, e, h0, map_one, zero_pow hz] at h
    exact zero_ne_one h
  have aux : ∀ a b e : A, a * b = e → e * e = e →
      (a * e + (1 - e)) * (b * e + (1 - e)) = 1 := by
    intro a b e hs he
    linear_combination e ^ 2 * hs + (e + 2 - a - b) * he
  have huK : ∀ c : K, c ≠ 0 → ∃ k : ℕ, c ^ (2 ^ k) = 1 := by
    intro c hc
    obtain ⟨a, rfl⟩ := hf c
    obtain ⟨t, ht, he⟩ := pow_idem a
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    obtain ⟨k, hk⟩ := hu _ _ (aux a (a ^ s) (a ^ (s + 1)) (pow_succ' a s).symm he)
    have hne : f (a ^ (s + 1)) ≠ 0 := by
      rw [map_pow]; exact pow_ne_zero _ hc
    have he1 : f (a ^ (s + 1)) = 1 := by
      have h5 := congrArg f he
      rw [map_mul] at h5
      exact mul_right_cancel₀ hne (h5.trans (one_mul _).symm)
    refine ⟨k, ?_⟩
    have h6 := congrArg f hk
    rw [map_pow, map_add, map_mul, map_sub, map_one, he1, sub_self, add_zero,
      mul_one] at h6
    exact h6
  subst hM
  by_cases hx : f x = 0
  · rw [hx, zero_pow (Nat.succ_ne_zero N)]
  · rw [pow_succ, field_case H h2K huK N hN (f x) hx, one_mul]

lemma comm_case (H : Hypothesis) {A : Type} [CommRing A] [Finite A]
    (h2 : ∃ k : ℕ, (2 : A) ^ (2 ^ k) = 1)
    (hu : ∀ a b : A, a * b = 1 → ∃ k : ℕ, a ^ (2 ^ k) = 1)
    (M N : ℕ) (hN : 65536 ∣ N) (hM : M = N + 1) (x : A) : x ^ M = x := by
  have hsq : ∀ y : A, y ^ 2 = 0 → y = 0 := by
    intro y hy
    obtain ⟨k, hk⟩ := hu (1 + y) (1 - y) (by linear_combination -hy)
    have bin : ∀ n : ℕ, (1 + y) ^ n = 1 + (n : A) * y := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ih]
        push_cast
        linear_combination (n : A) * hy
    rw [bin] at hk
    push_cast at hk
    have h8 : (2 : A) ^ k * y = 0 := by linear_combination hk
    obtain ⟨l, hl⟩ := h2
    have h7 : ((2 : A) ^ k) ^ (2 ^ l) = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hl, one_pow]
    obtain ⟨s, hs⟩ : ∃ s : ℕ, (2 : ℕ) ^ l = s + 1 :=
      ⟨2 ^ l - 1, by have := Nat.two_pow_pos l; omega⟩
    rw [hs, pow_succ] at h7
    calc y = (((2 : A) ^ k) ^ s * (2 : A) ^ k) * y := by rw [h7, one_mul]
      _ = ((2 : A) ^ k) ^ s * ((2 : A) ^ k * y) := mul_assoc _ _ _
      _ = 0 := by rw [h8, mul_zero]
  haveI : IsReduced A := (isReduced_iff_pow_one_lt 2 (by norm_num)).2 hsq
  have hmax : ∀ I : Ideal A, I.IsMaximal → x ^ M - x ∈ I := by
    intro I hI
    haveI := hI
    have hq : (Ideal.Quotient.mk I x) ^ M = Ideal.Quotient.mk I x := by
      letI := Ideal.Quotient.field I
      exact local_case H (K := A ⧸ I) (Ideal.Quotient.mk I)
        Ideal.Quotient.mk_surjective h2 hu M N hN hM x
    have e : Ideal.Quotient.mk I (x ^ M - x) = 0 := by
      rw [map_sub, map_pow, sub_eq_zero]
      exact hq
    exact Ideal.Quotient.eq_zero_iff_mem.1 e
  obtain ⟨t, ht, he⟩ := pow_idem (x ^ M - x)
  have hun : IsUnit (1 - (x ^ M - x) ^ t) := by
    by_contra hn
    obtain ⟨I, hI, hmem⟩ := exists_max_ideal_of_mem_nonunits
      (show (1 - (x ^ M - x) ^ t) ∈ nonunits A from hn)
    apply hI.ne_top
    rw [Ideal.eq_top_iff_one]
    have h1 := I.add_mem hmem (I.pow_mem_of_mem (hmax I hI) t ht)
    rwa [sub_add_cancel] at h1
  have h0 : (x ^ M - x) ^ t = 0 := by
    have h9 : (1 - (x ^ M - x) ^ t) * (x ^ M - x) ^ t = 0 := by
      rw [sub_mul, one_mul, he, sub_self]
    exact hun.mul_right_eq_zero.1 h9
  have hnil : IsNilpotent (x ^ M - x) := ⟨t, h0⟩
  exact sub_eq_zero.1 hnil.eq_zero

lemma cover {R : Type} [Ring R] {P : Type} [CommRing P] (f : P →+* R) (p : P) :
    ∃ (A : Type) (_ : CommRing A) (g : A →+* R) (a : A),
      Function.Injective g ∧ g a = f p :=
  ⟨P ⧸ RingHom.ker f, inferInstance, RingHom.kerLift f,
    Ideal.Quotient.mk (RingHom.ker f) p, RingHom.kerLift_injective f, rfl⟩

lemma ring_case (H : Hypothesis) {R : Type} [Ring R] [Finite R] (h2 : IsUnit (2 : R))
    (hu : ∀ u : Rˣ, ∃ k : ℕ, u ^ (2 ^ k) = 1)
    (M N : ℕ) (hN : 65536 ∣ N) (hM : M = N + 1) (x : R) : x ^ M = x := by
  obtain ⟨A, instA, g, a, hg, ha⟩ :=
    cover ((Polynomial.aeval x : Polynomial ℤ →ₐ[ℤ] R).toRingHom) Polynomial.X
  have hx : g a = x := ha.trans (Polynomial.aeval_X x)
  haveI : Finite A := Finite.of_injective g hg
  have h2' : ∃ k : ℕ, (2 : A) ^ (2 ^ k) = 1 := by
    obtain ⟨u, hu2⟩ := h2
    obtain ⟨k, hk⟩ := hu u
    refine ⟨k, hg ?_⟩
    have e : g 2 = 2 := map_ofNat g 2
    have h := congrArg Units.val hk
    rw [Units.val_pow_eq_pow_val, Units.val_one, hu2] at h
    rw [map_pow, e, map_one]
    exact h
  have hu' : ∀ a b : A, a * b = 1 → ∃ k : ℕ, a ^ (2 ^ k) = 1 := by
    intro a b hab
    have h1 : g a * g b = 1 := by rw [← map_mul, hab, map_one]
    have h3 : g b * g a = 1 := by rw [← map_mul, mul_comm b a, hab, map_one]
    obtain ⟨k, hk⟩ := hu ⟨g a, g b, h1, h3⟩
    refine ⟨k, hg ?_⟩
    have h := congrArg Units.val hk
    rw [Units.val_pow_eq_pow_val, Units.val_one] at h
    rw [map_pow, map_one]
    exact h
  have h := congrArg g (comm_case H h2' hu' M N hN hM a)
  rw [map_pow, hx] at h
  exact h

theorem main : Hypothesis → Result := by
  intro H R _ _ h2 hu x
  exact ring_case H h2 hu 65537 65536 (dvd_refl _) (by norm_num) x

lemma rev (h : Result) (p m : ℕ) (hp : Fact p.Prime) (hpm : p = 2 ^ m + 1) (hm : m ≠ 0) :
    2 ^ m ∣ 65536 := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  have hcard : Nat.card (ZMod p)ˣ = 2 ^ m := by
    have e1 : Nat.card (ZMod p) = 2 ^ m + 1 := by
      rw [Nat.card_zmod]
      exact hpm
    have e2 : Nat.card (ZMod p)ˣ = Nat.card (ZMod p) - 1 := by
      first
        | exact Nat.card_units _
        | rw [Nat.card_units]
        | rw [Nat.card_zmod, Nat.card_eq_fintype_card, ZMod.card_units p]
    rw [e2, e1]
    first
      | omega
      | exact Nat.add_sub_cancel _ _
      | simp
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h1 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    have h3 : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).1 h1
    have h4 := Nat.le_of_dvd (by norm_num) h3
    obtain ⟨s, rfl⟩ : ∃ s, m = s + 1 := ⟨m - 1, by omega⟩
    have h5 := Nat.two_pow_pos s
    rw [pow_succ] at hpm
    omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have key : ∀ x : ZMod p, x ^ 65537 = x :=
    h (ZMod p) (isUnit_iff_ne_zero.2 h2) (fun u => ⟨m, by
      rw [← hcard]
      exact orderOf_dvd_iff_pow_eq_one.1 (orderOf_dvd_natCard u)⟩)
  have gen : ∀ N M : ℕ, M = N + 1 → g ^ M = g → g ^ N = 1 := by
    intro N M hMN hgM
    rw [hMN, pow_succ] at hgM
    exact mul_right_cancel (hgM.trans (one_mul g).symm)
  have h1 : g ^ 65537 = g :=
    Units.ext (by rw [Units.val_pow_eq_pow_val]; exact key (g : ZMod p))
  have h3 : g ^ 65536 = 1 := gen 65536 65537 (by norm_num) h1
  have hoc : orderOf g = 2 ^ m :=
    (orderOf_eq_card_of_forall_mem_zpowers hg).trans hcard
  rw [← hoc]
  exact orderOf_dvd_of_pow_eq_one h3

theorem reverse : Result → Hypothesis := by
  intro h n hn hp
  have d := rev h (2 ^ (2 ^ n) + 1) (2 ^ n) ⟨hp⟩ rfl (by positivity)
  have h1 : 2 ^ (2 ^ n) ≤ 65536 := Nat.le_of_dvd (by norm_num) d
  have h32 : 32 ≤ 2 ^ n :=
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h3 : (2 : ℕ) ^ 32 ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by norm_num) h32
  have h4 : (2 : ℕ) ^ 32 ≤ 65536 := le_trans h3 h1
  norm_num at h4
