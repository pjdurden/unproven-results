-- @@ Hyp
/-- F4 is the last Fermat prime: `2^(2^n) + 1` is composite for every `n > 4`.
Since `2^(2^n) + 1 > 1`, being composite is the same as not being prime. -/
def Hypothesis : Prop :=
  ∀ n : ℕ, 4 < n → ¬ Nat.Prime (2 ^ (2 ^ n) + 1)

-- @@ Stmt
/-- Positive integers whose totient is a power of two. For `n ≥ 3` these are, by Gauss and
Wantzel, the numbers of sides of the constructible regular polygons. -/
def PolygonSet : Set ℕ := {n | 0 < n ∧ ∃ k : ℕ, Nat.totient n = 2 ^ k}

/-- The reciprocals of all positive integers whose totient is a power of two
have the exact rational sum `4869735552 / 1431655765`. -/
def Result : Prop :=
  HasSum (fun n : PolygonSet => (1 : ℝ) / ((n : ℕ) : ℝ)) (4869735552 / 1431655765)

-- @@ Proof
def FS : Finset ℕ := {3, 5, 17, 257, 65537}

theorem FS_spec {p : ℕ} (hp : p ∈ FS) :
    Nat.Prime p ∧ p ≠ 2 ∧ ∃ i : ℕ, p - 1 = 2 ^ i := by
  simp only [FS, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by norm_num, 1, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, 2, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, 4, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, 8, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, 16, by norm_num⟩

theorem FS_small : ∀ N : ℕ, 4294967296 ≤ N → N + 1 ∉ FS := by
  intro N hN h
  simp only [FS, Finset.mem_insert, Finset.mem_singleton] at h
  omega

theorem two_split (n : ℕ) : 0 < n → ∃ a m : ℕ, m % 2 = 1 ∧ n = 2 ^ a * m := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · obtain ⟨a, m, hm, he⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨a + 1, m, hm, ?_⟩
      have h3 : n = 2 * (n / 2) := by omega
      calc n = 2 * (n / 2) := h3
        _ = 2 * (2 ^ a * m) := by rw [← he]
        _ = 2 ^ (a + 1) * m := by ring
    · exact ⟨0, n, h, by simp⟩

theorem two_unique : ∀ a b P Q : ℕ, P % 2 = 1 → Q % 2 = 1 →
    2 ^ a * P = 2 ^ b * Q → a = b ∧ P = Q := by
  intro a
  induction a with
  | zero =>
    intro b P Q hP hQ h
    cases b with
    | zero => exact ⟨rfl, by simpa using h⟩
    | succ b =>
      exfalso
      have hc : ∃ c : ℕ, P = 2 * c := by
        have h' := h
        rw [pow_zero, one_mul] at h'
        exact ⟨2 ^ b * Q, h'.trans (by ring)⟩
      clear h
      obtain ⟨c, hc⟩ := hc
      omega
  | succ a ih =>
    intro b P Q hP hQ h
    cases b with
    | zero =>
      exfalso
      have hc : ∃ c : ℕ, Q = 2 * c := by
        have h' := h.symm
        rw [pow_zero, one_mul] at h'
        exact ⟨2 ^ a * P, h'.trans (by ring)⟩
      clear h
      obtain ⟨c, hc⟩ := hc
      omega
    | succ b =>
      have e1 : 2 * (2 ^ a * P) = 2 * (2 ^ b * Q) := by
        calc 2 * (2 ^ a * P) = 2 ^ (a + 1) * P := by ring
          _ = 2 ^ (b + 1) * Q := h
          _ = 2 * (2 ^ b * Q) := by ring
      have h' : 2 ^ a * P = 2 ^ b * Q :=
        Nat.eq_of_mul_eq_mul_left (by norm_num) e1
      obtain ⟨h1, h2⟩ := ih b P Q hP hQ h'
      exact ⟨by rw [h1], h2⟩

/-- Step 1: the only place where the hypothesis is used. -/
theorem mem_FS (H : Hypothesis) {p i : ℕ} (hp : Nat.Prime p) (h2 : p ≠ 2)
    (hi : p - 1 = 2 ^ i) : p ∈ FS := by
  have h1 : p = 2 ^ i + 1 := by
    have h := hp.one_lt
    rw [← hi]
    omega
  have hi0 : 0 < i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · exfalso
      rw [h] at h1
      exact h2 (h1.trans (by norm_num))
    · exact h
  obtain ⟨m, t, ht, hmt⟩ := two_split i hi0
  have hdvd : 2 ^ (2 ^ m) + 1 ∣ p := by
    have h := Odd.nat_add_dvd_pow_add_pow (2 ^ (2 ^ m)) 1 (Nat.odd_iff.2 ht)
    rw [one_pow, ← pow_mul (2 : ℕ) (2 ^ m) t, ← hmt, ← h1] at h
    exact h
  have hpF : p = 2 ^ (2 ^ m) + 1 := by
    rcases (Nat.dvd_prime hp).1 hdvd with h | h
    · exfalso
      have h0 : 0 < 2 ^ (2 ^ m) := by positivity
      omega
    · exact h.symm
  have hm4 : m ≤ 4 := by
    by_contra hcon
    exact H m (by omega) (by rw [← hpF]; exact hp)
  have hcases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hcases with h | h | h | h | h <;> rw [hpF, h] <;> norm_num [FS]

/-- Step 2: structure of the integers whose totient is a power of two. -/
theorem structure_of_mem (H : Hypothesis) {n k : ℕ} (hn : 0 < n)
    (hk : Nat.totient n = 2 ^ k) :
    ∃ (a : ℕ) (s : Finset ℕ), s ⊆ FS ∧ n = 2 ^ a * ∏ p ∈ s, p := by
  obtain ⟨a, m, hm, hnm⟩ := two_split n hn
  have hdvd : m ∣ n := Dvd.intro_left (2 ^ a) hnm.symm
  have key : ∀ d : ℕ, d ∣ m → ∃ j : ℕ, Nat.totient d = 2 ^ j := by
    intro d hd
    have h := Nat.totient_dvd_of_dvd (hd.trans hdvd)
    rw [hk] at h
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h
    exact ⟨j, hj⟩
  have hodd : ∀ p : ℕ, p ∣ m → p ≠ 2 := by
    intro p hp h
    rw [h] at hp
    omega
  have hsq : Squarefree m := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    obtain ⟨j, hj⟩ := key _ hpp
    have h1 : p ∣ Nat.totient (p * p) := by
      have h0 : Nat.totient (p * p) = p * Nat.totient p :=
        Nat.totient_mul_of_dvd (dvd_refl p)
      exact Dvd.intro _ h0.symm
    rw [hj] at h1
    have h3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h1)
    exact hodd p ((dvd_mul_right p p).trans hpp) h3
  refine ⟨a, m.primeFactors, ?_, ?_⟩
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨j, hj⟩ := key p hpd
    rw [Nat.totient_prime hpp] at hj
    exact mem_FS H hpp (hodd p hpd) hj
  · rw [Nat.prod_primeFactors_of_squarefree hsq]
    exact hnm

theorem not_dvd_prod {s : Finset ℕ} (hs : s ⊆ FS) {q : ℕ} (hq : Nat.Prime q)
    (hqs : q ∉ s) : ¬ q ∣ ∏ p ∈ s, p := by
  intro h
  obtain ⟨p, hp, hd⟩ := hq.prime.exists_mem_finset_dvd h
  have he : q = p := (Nat.prime_dvd_prime_iff_eq hq (FS_spec (hs hp)).1).1 hd
  exact hqs (by rw [he]; exact hp)

theorem prod_odd {s : Finset ℕ} (hs : s ⊆ FS) : (∏ p ∈ s, p) % 2 = 1 := by
  by_contra h
  have h2 : 2 ∣ ∏ p ∈ s, p := Nat.dvd_of_mod_eq_zero (by omega)
  exact not_dvd_prod hs Nat.prime_two (fun h' => (FS_spec (hs h')).2.1 rfl) h2

theorem prod_sub {s t : Finset ℕ} (hs : s ⊆ FS) (ht : t ⊆ FS)
    (h : ∏ p ∈ s, p = ∏ p ∈ t, p) : s ⊆ t := by
  intro p hp
  by_contra hpt
  have hd : p ∣ ∏ q ∈ s, q := Finset.dvd_prod_of_mem (fun q : ℕ => q) hp
  rw [h] at hd
  exact not_dvd_prod ht (FS_spec (hs hp)).1 hpt hd

/-- Step 3: each parametrised number has totient a power of two. -/
theorem totient_param (a : ℕ) (s : Finset ℕ) (hs : s ⊆ FS) :
    ∃ k : ℕ, Nat.totient (2 ^ a * ∏ p ∈ s, p) = 2 ^ k := by
  revert hs
  refine Finset.induction_on s ?_ ?_
  · intro _
    cases a with
    | zero => exact ⟨0, by simp⟩
    | succ b =>
      have h := Nat.totient_prime_pow_succ Nat.prime_two b
      exact ⟨b, by simpa using h⟩
  · intro p t hpt ih hs
    have hts : t ⊆ FS := fun x hx => hs (Finset.mem_insert_of_mem hx)
    obtain ⟨k, hk⟩ := ih hts
    obtain ⟨hp, hp2, i, hi⟩ := FS_spec (hs (Finset.mem_insert_self p t))
    have hcop : Nat.Coprime p (2 ^ a * ∏ q ∈ t, q) := by
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro h
      rcases hp.dvd_mul.1 h with h | h
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h))
      · exact not_dvd_prod hts hp hpt h
    refine ⟨i + k, ?_⟩
    have e : 2 ^ a * ∏ q ∈ insert p t, q = p * (2 ^ a * ∏ q ∈ t, q) := by
      rw [Finset.prod_insert hpt]
      ring
    rw [e, Nat.totient_mul hcop, Nat.totient_prime hp, hi, hk, pow_add]

abbrev J : Type := ℕ × {s : Finset ℕ // s ∈ FS.powerset}

def val (x : J) : ℕ := 2 ^ x.1 * ∏ p ∈ x.2.1, p

theorem val_mem (x : J) : val x ∈ PolygonSet := by
  have hs : x.2.1 ⊆ FS := Finset.mem_powerset.1 x.2.2
  show 0 < 2 ^ x.1 * ∏ p ∈ x.2.1, p ∧
    ∃ k : ℕ, Nat.totient (2 ^ x.1 * ∏ p ∈ x.2.1, p) = 2 ^ k
  refine ⟨Nat.mul_pos (by positivity) ?_, totient_param x.1 x.2.1 hs⟩
  exact Finset.prod_pos (fun p hp => (FS_spec (hs hp)).1.pos)

def emb (x : J) : PolygonSet := ⟨val x, val_mem x⟩

/-- Step 4: the parametrisation is injective. -/
theorem emb_inj : Function.Injective emb := by
  rintro ⟨a, s, hs⟩ ⟨b, t, ht⟩ h
  have h' : 2 ^ a * ∏ p ∈ s, p = 2 ^ b * ∏ p ∈ t, p :=
    congrArg (fun z : PolygonSet => (z : ℕ)) h
  have hs' : s ⊆ FS := Finset.mem_powerset.1 hs
  have ht' : t ⊆ FS := Finset.mem_powerset.1 ht
  obtain ⟨hab, hP⟩ := two_unique a b _ _ (prod_odd hs') (prod_odd ht') h'
  have hst : s = t :=
    Finset.Subset.antisymm (prod_sub hs' ht' hP) (prod_sub ht' hs' hP.symm)
  subst hab
  subst hst
  rfl

def wt (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1 : ℝ) / (p : ℝ)

theorem wt_nonneg (s : Finset ℕ) : 0 ≤ wt s := by
  unfold wt
  exact Finset.prod_nonneg (fun p _ => by positivity)

theorem wt_sum : ∑ s ∈ FS.powerset, wt s = 7304603328 / 4294967295 := by
  have h := Finset.prod_add (fun p : ℕ => (1 : ℝ) / (p : ℝ)) (fun _ => (1 : ℝ)) FS
  simp only [Finset.prod_const_one, mul_one] at h
  calc ∑ s ∈ FS.powerset, wt s = ∏ p ∈ FS, ((1 : ℝ) / (p : ℝ) + 1) := h.symm
    _ = 7304603328 / 4294967295 := by norm_num [FS]

/-- Step 5: the unconditional sum over the parametrised numbers. -/
theorem hasSum_param :
    HasSum (fun x : J => (1 : ℝ) / ((emb x : ℕ) : ℝ)) (4869735552 / 1431655765) := by
  have hg : HasSum (fun n : ℕ => ((1 : ℝ) / 2) ^ n) 2 := hasSum_geometric_two
  have hf : HasSum (fun s : {s : Finset ℕ // s ∈ FS.powerset} => wt s.1)
      (∑ s ∈ FS.powerset, wt s) := by
    rw [← Finset.sum_coe_sort FS.powerset wt]
    exact hasSum_fintype _
  have h1 : ∀ n : ℕ, (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ n := fun n => by positivity
  have hs := hg.mul hf
    (Summable.mul_of_nonneg hg.summable hf.summable (fun n => h1 n)
      (fun s => wt_nonneg s.1))
  have e : (fun x : J => (1 : ℝ) / ((emb x : ℕ) : ℝ)) =
      fun x : J => ((1 : ℝ) / 2) ^ x.1 * wt x.2.1 := by
    funext x
    show (1 : ℝ) / ((2 ^ x.1 * ∏ p ∈ x.2.1, p : ℕ) : ℝ) =
      ((1 : ℝ) / 2) ^ x.1 * ∏ p ∈ x.2.1, (1 : ℝ) / (p : ℝ)
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
    push_cast
    rw [div_pow, one_pow, div_mul_div_comm, one_mul]
  have hc : (4869735552 / 1431655765 : ℝ) = 2 * (7304603328 / 4294967295) := by
    norm_num
  rw [e, hc, ← wt_sum]
  exact hs

theorem main : Hypothesis → Result := by
  intro H
  show HasSum (fun n : PolygonSet => (1 : ℝ) / ((n : ℕ) : ℝ)) (4869735552 / 1431655765)
  refine (emb_inj.hasSum_iff ?_).1 hasSum_param
  rintro ⟨n, hn⟩ hx
  exfalso
  apply hx
  have hn' : 0 < n ∧ ∃ k : ℕ, Nat.totient n = 2 ^ k := hn
  obtain ⟨hpos, k, hk⟩ := hn'
  obtain ⟨a, s, hs, h⟩ := structure_of_mem H hpos hk
  exact ⟨(a, ⟨s, Finset.mem_powerset.2 hs⟩), Subtype.ext h.symm⟩

/-- The exact value of the series forces the hypothesis. -/
theorem reverse : Result → Hypothesis := by
  intro R n hn hp
  have hR : HasSum (fun n : PolygonSet => (1 : ℝ) / ((n : ℕ) : ℝ))
      (4869735552 / 1431655765) := R
  have hbig : 4294967296 ≤ 2 ^ (2 ^ n) := by
    have h5 : 32 ≤ 2 ^ n := by
      calc 32 = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    calc 4294967296 = 2 ^ 32 := by norm_num
      _ ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by norm_num) h5
  have hnot : 2 ^ (2 ^ n) + 1 ∉ FS := FS_small _ hbig
  have hmem : 2 ^ (2 ^ n) + 1 ∈ PolygonSet := by
    show 0 < 2 ^ (2 ^ n) + 1 ∧ ∃ k : ℕ, Nat.totient (2 ^ (2 ^ n) + 1) = 2 ^ k
    exact ⟨hp.pos, 2 ^ n, by rw [Nat.totient_prime hp, Nat.add_sub_cancel]⟩
  obtain ⟨x0, hx0⟩ : ∃ x0 : PolygonSet, (x0 : ℕ) = 2 ^ (2 ^ n) + 1 :=
    ⟨⟨_, hmem⟩, rfl⟩
  have hnr : x0 ∉ Set.range emb := by
    rintro ⟨⟨a, s, hs⟩, h⟩
    have hs' : s ⊆ FS := Finset.mem_powerset.1 hs
    have h1 : 2 ^ a * ∏ p ∈ s, p = (x0 : ℕ) :=
      congrArg (fun z : PolygonSet => (z : ℕ)) h
    have h2 : 2 ^ (2 ^ n) + 1 ∣ 2 ^ a * ∏ p ∈ s, p := by
      rw [h1, hx0]
    rcases hp.dvd_mul.1 h2 with h3 | h3
    · have h4 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h3)
      omega
    · exact not_dvd_prod hs' hp (fun h4 => hnot (hs' h4)) h3
  obtain ⟨f, hin, hout⟩ : ∃ f : PolygonSet → ℝ,
      (∀ x, x ∈ Set.range emb → f x = (1 : ℝ) / ((x : ℕ) : ℝ)) ∧
      (∀ x, x ∉ Set.range emb → f x = 0) := by
    classical
    exact ⟨fun x => if x ∈ Set.range emb then (1 : ℝ) / ((x : ℕ) : ℝ) else 0,
      fun x hx => if_pos hx, fun x hx => if_neg hx⟩
  have h1 : HasSum f (4869735552 / 1431655765) := by
    refine (emb_inj.hasSum_iff (fun x hx => hout x hx)).1 ?_
    have e : f ∘ emb = fun x : J => (1 : ℝ) / ((emb x : ℕ) : ℝ) := by
      funext x
      exact hin (emb x) ⟨x, rfl⟩
    rw [e]
    exact hasSum_param
  have hle : f ≤ fun x : PolygonSet => (1 : ℝ) / ((x : ℕ) : ℝ) := by
    intro x
    show f x ≤ (1 : ℝ) / ((x : ℕ) : ℝ)
    by_cases hx : x ∈ Set.range emb
    · exact le_of_eq (hin x hx)
    · rw [hout x hx]
      positivity
  have hlt : f x0 < (fun x : PolygonSet => (1 : ℝ) / ((x : ℕ) : ℝ)) x0 := by
    show f x0 < (1 : ℝ) / ((x0 : ℕ) : ℝ)
    rw [hout x0 hnr, hx0]
    positivity
  exact lt_irrefl _ (hasSum_lt hle hlt h1 hR)
