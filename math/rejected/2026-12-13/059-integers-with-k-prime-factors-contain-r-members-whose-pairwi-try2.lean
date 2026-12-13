-- @@ Hyp
/-- A family `S` of finite sets is a sunflower if every two distinct members
have the same intersection (the kernel `Y`). -/
def IsSunflowerFamily (S : Finset (Finset ℕ)) : Prop :=
  ∃ Y : Finset ℕ, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = Y

/-- Erdős–Rado sunflower conjecture: for each `r` there is a constant `C`
such that every family of more than `C ^ k` distinct `k`-element sets
contains `r` distinct sets that form a sunflower. -/
def Hypothesis : Prop :=
  ∀ r : ℕ, ∃ C : ℕ, ∀ k : ℕ, ∀ F : Finset (Finset ℕ),
    (∀ A ∈ F, A.card = k) → C ^ k < F.card →
      ∃ S : Finset (Finset ℕ), S ⊆ F ∧ S.card = r ∧ IsSunflowerFamily S

-- @@ Stmt
/-- `Ω(n)`: the number of prime factors of `n` counted with multiplicity,
i.e. the sum of the exponents in the prime factorization of `n`. -/
def numPrimeFactors (n : ℕ) : ℕ := n.factorization.sum (fun _ e => e)

/-- Among more than `C ^ k` positive integers with exactly `k` prime factors
(with multiplicity) there are `r` distinct ones whose pairwise gcds coincide. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ C : ℕ, ∀ k : ℕ, ∀ F : Finset ℕ,
    (∀ n ∈ F, 0 < n ∧ numPrimeFactors n = k) → C ^ k < F.card →
      ∃ S : Finset ℕ, S ⊆ F ∧ S.card = r ∧
        ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b → c ≠ d →
          Nat.gcd a b = Nat.gcd c d

-- @@ Proof
/-- The multiset of prime factors of `n` as pairs `(p, i)` with `i < v_p(n)`. -/
def encSigma (n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  n.factorization.support.sigma (fun p => Finset.range (n.factorization p))

def pairEmb : (Σ _ : ℕ, ℕ) ↪ ℕ :=
  ⟨fun x => Nat.pair x.1 x.2, by
    rintro ⟨p, i⟩ ⟨q, j⟩ h
    have h' : Nat.unpair (Nat.pair p i) = Nat.unpair (Nat.pair q j) :=
      congrArg Nat.unpair h
    simp only [Nat.unpair_pair, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    rfl⟩

def enc (n : ℕ) : Finset ℕ := (encSigma n).map pairEmb

lemma mem_enc (n m : ℕ) : m ∈ enc n ↔ m.unpair.2 < n.factorization m.unpair.1 := by
  constructor
  · intro h
    rw [enc, Finset.mem_map] at h
    obtain ⟨⟨p, i⟩, hx, rfl⟩ := h
    rw [encSigma, Finset.mem_sigma, Finset.mem_range] at hx
    show (Nat.unpair (Nat.pair p i)).2 < n.factorization (Nat.unpair (Nat.pair p i)).1
    rw [Nat.unpair_pair]
    exact hx.2
  · intro h
    rw [enc, Finset.mem_map]
    refine ⟨⟨m.unpair.1, m.unpair.2⟩, ?_, ?_⟩
    · rw [encSigma, Finset.mem_sigma, Finset.mem_range, Finsupp.mem_support_iff]
      exact ⟨(lt_of_le_of_lt (Nat.zero_le _) h).ne', h⟩
    · show Nat.pair m.unpair.1 m.unpair.2 = m
      exact Nat.pair_unpair m

lemma card_enc (n : ℕ) : (enc n).card = numPrimeFactors n := by
  rw [enc, Finset.card_map, encSigma, Finset.card_sigma]
  simp only [Finset.card_range]
  unfold numPrimeFactors Finsupp.sum
  rfl

lemma enc_inter (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    enc a ∩ enc b = enc (Nat.gcd a b) := by
  ext m
  rw [Finset.mem_inter, mem_enc, mem_enc, mem_enc, Nat.factorization_gcd ha hb]
  first
  | (rw [Finsupp.inf_apply]; exact lt_inf_iff.symm)
  | exact lt_inf_iff.symm
  | simp

lemma enc_inj {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : enc a = enc b) : a = b := by
  apply Nat.eq_of_factorization_eq ha hb
  intro p
  have key : ∀ i, i < b.factorization p ↔ i < a.factorization p := by
    intro i
    have hi := mem_enc a (Nat.pair p i)
    rw [h, mem_enc, Nat.unpair_pair] at hi
    exact hi
  rcases lt_trichotomy (a.factorization p) (b.factorization p) with hlt | heq | hgt
  · exact absurd ((key _).mp hlt) (lt_irrefl _)
  · exact heq
  · exact absurd ((key _).mpr hgt) (lt_irrefl _)

theorem main : Hypothesis → Result := by
  intro hyp r
  obtain ⟨C, hC⟩ := hyp r
  refine ⟨C, fun k F hF hcard => ?_⟩
  have hne : ∀ n ∈ F, n ≠ 0 := fun n hn => (hF n hn).1.ne'
  have hinj : Set.InjOn enc (F : Set ℕ) := fun a ha b hb h =>
    enc_inj (hne a (Finset.mem_coe.mp ha)) (hne b (Finset.mem_coe.mp hb)) h
  have hcardF : (F.image enc).card = F.card := Finset.card_image_of_injOn hinj
  obtain ⟨T, hTsub, hTcard, hsun⟩ := hC k (F.image enc) (by
      intro A hA
      rw [Finset.mem_image] at hA
      obtain ⟨n, hn, rfl⟩ := hA
      rw [card_enc]
      exact (hF n hn).2) (by rw [hcardF]; exact hcard)
  unfold IsSunflowerFamily at hsun
  obtain ⟨Y, hY⟩ := hsun
  refine ⟨F.filter (fun n => enc n ∈ T), Finset.filter_subset _ _, ?_, ?_⟩
  · have himg : (F.filter (fun n => enc n ∈ T)).image enc = T := by
      ext A
      rw [Finset.mem_image]
      constructor
      · rintro ⟨n, hn, rfl⟩
        exact (Finset.mem_filter.mp hn).2
      · intro hA
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp (hTsub hA)
        exact ⟨n, Finset.mem_filter.mpr ⟨hn, hA⟩, rfl⟩
    have hinj2 : Set.InjOn enc ((F.filter (fun n => enc n ∈ T) : Finset ℕ) : Set ℕ) :=
      fun a ha b hb h =>
        enc_inj (hne a (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1)
          (hne b (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1) h
    have h2 := Finset.card_image_of_injOn hinj2
    rw [himg] at h2
    exact h2.symm.trans hTcard
  · intro a ha b hb c hc d hd hab hcd
    have hmem : ∀ n ∈ F.filter (fun n => enc n ∈ T), n ≠ 0 ∧ enc n ∈ T := fun n hn =>
      ⟨hne n (Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2⟩
    obtain ⟨ha0, haT⟩ := hmem a ha
    obtain ⟨hb0, hbT⟩ := hmem b hb
    obtain ⟨hc0, hcT⟩ := hmem c hc
    obtain ⟨hd0, hdT⟩ := hmem d hd
    have hencab : enc a ≠ enc b := fun h => hab (enc_inj ha0 hb0 h)
    have hencd : enc c ≠ enc d := fun h => hcd (enc_inj hc0 hd0 h)
    have e1 := hY _ haT _ hbT hencab
    have e2 := hY _ hcT _ hdT hencd
    rw [enc_inter a b ha0 hb0] at e1
    rw [enc_inter c d hc0 hd0] at e2
    have g1 : Nat.gcd a b ≠ 0 := fun h => ha0 (Nat.eq_zero_of_gcd_eq_zero_left h)
    have g2 : Nat.gcd c d ≠ 0 := fun h => hc0 (Nat.eq_zero_of_gcd_eq_zero_left h)
    exact enc_inj g1 g2 (e1.trans e2.symm)
