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
/-- Cards are functions `Fin k → ℕ` (k attributes, unboundedly many values).
A collection forms a generalized SET if in every attribute the cards are
either all equal or pairwise distinct. -/
def IsSetLine {k : ℕ} (S : Finset (Fin k → ℕ)) : Prop :=
  ∀ i : Fin k, (∀ f ∈ S, ∀ g ∈ S, f i = g i) ∨ (∀ f ∈ S, ∀ g ∈ S, f ≠ g → f i ≠ g i)

/-- Alphabet-free SET theorem: for each `r` there is `D` such that any collection
of more than `D ^ k` distinct cards with `k` attributes contains `r` cards
forming a generalized SET. -/
def Result : Prop :=
  ∀ r : ℕ, ∃ D : ℕ, ∀ k : ℕ, ∀ F : Finset (Fin k → ℕ), D ^ k < F.card →
    ∃ S : Finset (Fin k → ℕ), S ⊆ F ∧ S.card = r ∧ IsSetLine S

-- @@ Proof
def enc {k : ℕ} (f : Fin k → ℕ) : Finset ℕ :=
  Finset.univ.image (fun i : Fin k => Nat.pair i.val (f i))

theorem enc_fun_inj {k : ℕ} (f : Fin k → ℕ) :
    Function.Injective (fun i : Fin k => Nat.pair i.val (f i)) := by
  intro i j hij
  have h2 := congrArg Nat.unpair hij
  simp only [Nat.unpair_pair, Prod.mk.injEq] at h2
  exact Fin.ext h2.1

theorem pair_mem_enc {k : ℕ} (f : Fin k → ℕ) (i : Fin k) (v : ℕ) :
    Nat.pair i.val v ∈ enc f ↔ f i = v := by
  constructor
  · intro hm
    unfold enc at hm
    rw [Finset.mem_image] at hm
    obtain ⟨j, _, hj⟩ := hm
    have h2 := congrArg Nat.unpair hj
    simp only [Nat.unpair_pair, Prod.mk.injEq] at h2
    have hji : j = i := Fin.ext h2.1
    subst hji
    exact h2.2
  · intro hv
    unfold enc
    rw [Finset.mem_image]
    exact ⟨i, Finset.mem_univ _, by simp [hv]⟩

theorem card_enc {k : ℕ} (f : Fin k → ℕ) : (enc f).card = k := by
  unfold enc
  rw [Finset.card_image_of_injective _ (enc_fun_inj f), Finset.card_univ, Fintype.card_fin]

theorem enc_inj {k : ℕ} : Function.Injective (fun f : Fin k → ℕ => enc f) := by
  intro f g hfg
  have hfg' : enc f = enc g := hfg
  funext i
  have hm : Nat.pair i.val (f i) ∈ enc g := by
    rw [← hfg']
    exact (pair_mem_enc f i (f i)).2 rfl
  exact ((pair_mem_enc g i (f i)).1 hm).symm

theorem main : Hypothesis → Result := by
  intro hyp
  unfold Result
  intro r
  unfold Hypothesis at hyp
  obtain ⟨C, hC⟩ := hyp r
  refine ⟨C, fun k F hF => ?_⟩
  have hinj : Function.Injective (fun f : Fin k → ℕ => enc f) := enc_inj
  have hGcard : (F.image (fun f : Fin k → ℕ => enc f)).card = F.card :=
    Finset.card_image_of_injective F hinj
  have hGk : ∀ A ∈ F.image (fun f : Fin k → ℕ => enc f), A.card = k := by
    intro A hA
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hA
    exact card_enc f
  obtain ⟨S, hSG, hSr, hSun⟩ := hC k _ hGk (by rw [hGcard]; exact hF)
  unfold IsSunflowerFamily at hSun
  obtain ⟨Y, hY⟩ := hSun
  have hTS : (F.filter (fun f => enc f ∈ S)).image (fun f : Fin k → ℕ => enc f) = S := by
    ext A
    rw [Finset.mem_image]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact (Finset.mem_filter.mp hf).2
    · intro hA
      obtain ⟨f, hfF, rfl⟩ := Finset.mem_image.mp (hSG hA)
      exact ⟨f, Finset.mem_filter.mpr ⟨hfF, hA⟩, rfl⟩
  refine ⟨F.filter (fun f => enc f ∈ S), Finset.filter_subset _ _, ?_, ?_⟩
  · have hc := Finset.card_image_of_injective (F.filter (fun f => enc f ∈ S)) hinj
    rw [hTS] at hc
    rw [← hc]
    exact hSr
  · unfold IsSetLine
    intro i
    by_cases hex : ∃ f ∈ F.filter (fun f => enc f ∈ S),
        ∃ g ∈ F.filter (fun f => enc f ∈ S), f ≠ g ∧ f i = g i
    · left
      obtain ⟨f, hf, g, hg, hfg, hi⟩ := hex
      have hfS : enc f ∈ S := (Finset.mem_filter.mp hf).2
      have hgS : enc g ∈ S := (Finset.mem_filter.mp hg).2
      have hkey : Nat.pair i.val (f i) ∈ Y := by
        rw [← hY (enc f) hfS (enc g) hgS (fun e => hfg (hinj e))]
        exact Finset.mem_inter.mpr
          ⟨(pair_mem_enc f i (f i)).2 rfl, (pair_mem_enc g i (f i)).2 hi.symm⟩
      have hall : ∀ h ∈ F.filter (fun f => enc f ∈ S), h i = f i := by
        intro h hh
        by_cases hhf : h = f
        · rw [hhf]
        · have hhS : enc h ∈ S := (Finset.mem_filter.mp hh).2
          have hm := hkey
          rw [← hY (enc h) hhS (enc f) hfS (fun e => hhf (hinj e))] at hm
          exact (pair_mem_enc h i (f i)).1 (Finset.mem_inter.mp hm).1
      intro a ha b hb
      rw [hall a ha, hall b hb]
    · right
      intro a ha b hb hab hai
      exact hex ⟨a, ha, b, hb, hab, hai⟩
