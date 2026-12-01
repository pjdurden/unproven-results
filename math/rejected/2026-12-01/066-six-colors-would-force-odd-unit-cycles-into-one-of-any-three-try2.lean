-- @@ Hyp
/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Every coloring of the Euclidean plane with six colors has two points at
distance exactly 1 with the same color. Equivalently, the chromatic number of the
plane (Hadwiger–Nelson problem) is at least 7. -/
def Hypothesis : Prop :=
  ∀ c : Plane → Fin 6, ∃ x y : Plane, dist x y = 1 ∧ c x = c y

-- @@ Stmt
/-- In every partition of the plane into three classes, some class contains a closed
walk of odd length whose steps all have length exactly 1. -/
def Result : Prop :=
  ∀ c : Plane → Fin 3, ∃ k : Fin 3, ∃ n : ℕ, Odd n ∧ ∃ p : ℕ → Plane,
    p n = p 0 ∧ ∀ i < n, c (p i) = k ∧ dist (p i) (p (i + 1)) = 1

-- @@ Proof
/-- A unit path of length `n` from `x` to `y` inside color class `k`. -/
def UPath (c : Plane → Fin 3) (k : Fin 3) (x y : Plane) (n : ℕ) : Prop :=
  ∃ p : ℕ → Plane, p 0 = x ∧ p n = y ∧
    ∀ i < n, c (p i) = k ∧ c (p (i + 1)) = k ∧ dist (p i) (p (i + 1)) = 1

theorem upath_refl (c : Plane → Fin 3) (k : Fin 3) (x : Plane) : UPath c k x x 0 :=
  ⟨fun _ => x, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩

theorem upath_step {c : Plane → Fin 3} {k : Fin 3} {x y : Plane}
    (hx : c x = k) (hy : c y = k) (h : dist x y = 1) : UPath c k x y 1 := by
  refine ⟨fun i => if i = 0 then x else y, by simp, by simp, ?_⟩
  intro i hi
  have : i = 0 := by omega
  subst this
  simp [hx, hy, h]

theorem upath_append {c : Plane → Fin 3} {k : Fin 3} {x y z : Plane} {n m : ℕ}
    (h1 : UPath c k x y n) (h2 : UPath c k y z m) : UPath c k x z (n + m) := by
  obtain ⟨p, hp0, hpn, hp⟩ := h1
  obtain ⟨q, hq0, hqm, hq⟩ := h2
  refine ⟨fun i => if i ≤ n then p i else q (i - n), ?_, ?_, ?_⟩
  · dsimp only
    rw [if_pos (Nat.zero_le n), hp0]
  · dsimp only
    by_cases hm : m = 0
    · subst hm
      rw [Nat.add_zero, if_pos (le_refl n), hpn, ← hq0, hqm]
    · rw [if_neg (by omega : ¬ (n + m ≤ n)), Nat.add_sub_cancel_left, hqm]
  · intro i hi
    dsimp only
    rcases Nat.lt_or_ge i n with h | h
    · have h' : i + 1 ≤ n := h
      rw [if_pos h.le, if_pos h']
      exact hp i h
    · by_cases he : i = n
      · rw [if_pos (le_of_eq he), if_neg (by omega : ¬ (i + 1 ≤ n)), he, hpn, ← hq0,
          show n + 1 - n = 0 + 1 by omega]
        exact hq 0 (by omega)
      · have h1 : ¬ i ≤ n := by omega
        have h2 : ¬ i + 1 ≤ n := by omega
        rw [if_neg h1, if_neg h2, show i + 1 - n = (i - n) + 1 by omega]
        exact hq (i - n) (by omega)

theorem upath_reverse {c : Plane → Fin 3} {k : Fin 3} {x y : Plane} {n : ℕ}
    (h : UPath c k x y n) : UPath c k y x n := by
  obtain ⟨p, hp0, hpn, hp⟩ := h
  refine ⟨fun i => p (n - i), ?_, ?_, ?_⟩
  · dsimp only
    rw [Nat.sub_zero, hpn]
  · dsimp only
    rw [Nat.sub_self, hp0]
  · intro i hi
    dsimp only
    obtain ⟨h1, h2, h3⟩ := hp (n - (i + 1)) (by omega)
    have e : n - (i + 1) + 1 = n - i := by omega
    rw [e] at h2 h3
    exact ⟨h2, h1, by rw [dist_comm]; exact h3⟩

theorem no_odd_closed {c : Plane → Fin 3} {k : Fin 3}
    (hno : ∀ n, Odd n → ∀ p : ℕ → Plane, p n = p 0 →
      ¬ ∀ i < n, c (p i) = k ∧ dist (p i) (p (i + 1)) = 1)
    {r : Plane} {n : ℕ} (h : UPath c k r r n) : Even n := by
  by_contra he
  rw [Nat.not_even_iff_odd] at he
  obtain ⟨p, hp0, hpn, hp⟩ := h
  exact hno n he p (hpn.trans hp0.symm) (fun i hi => ⟨(hp i hi).1, (hp i hi).2.2⟩)

theorem parity {c : Plane → Fin 3} {k : Fin 3}
    (hno : ∀ n, Odd n → ∀ p : ℕ → Plane, p n = p 0 →
      ¬ ∀ i < n, c (p i) = k ∧ dist (p i) (p (i + 1)) = 1)
    {r x y : Plane} {n m : ℕ} (hn : UPath c k r x n) (hm : UPath c k r y m)
    (hx : c x = k) (hy : c y = k) (h : dist x y = 1) : Even n ↔ ¬ Even m := by
  have hc : UPath c k r r (n + 1 + m) :=
    upath_append (upath_append hn (upath_step hx hy h)) (upath_reverse hm)
  have he := no_odd_closed hno hc
  rw [Nat.even_add, Nat.even_add_one] at he
  tauto

/-- A chosen base point of the unit-path component of `x` in class `k`. -/
def upRep (c : Plane → Fin 3) (k : Fin 3) (x : Plane) : Plane :=
  Classical.epsilon (fun z => ∃ n, UPath c k z x n)

theorem upRep_spec (c : Plane → Fin 3) (k : Fin 3) (x : Plane) :
    ∃ n, UPath c k (upRep c k x) x n :=
  Classical.epsilon_spec (p := fun z => ∃ n, UPath c k z x n) ⟨x, 0, upath_refl c k x⟩

theorem upRep_eq {c : Plane → Fin 3} {k : Fin 3} {x y : Plane}
    (hx : c x = k) (hy : c y = k) (h : dist x y = 1) : upRep c k x = upRep c k y := by
  have hfun : (fun z => ∃ n, UPath c k z x n) = (fun z => ∃ n, UPath c k z y n) := by
    funext z
    apply propext
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n + 1, upath_append hn (upath_step hx hy h)⟩
    · rintro ⟨n, hn⟩
      exact ⟨n + 1, upath_append hn (upath_step hy hx (by rw [dist_comm]; exact h))⟩
  unfold upRep
  rw [hfun]

open Classical in
/-- Parity bit of a point relative to its base point. -/
def upCol (c : Plane → Fin 3) (k : Fin 3) (x : Plane) : Fin 2 :=
  if ∃ n, Even n ∧ UPath c k (upRep c k x) x n then 0 else 1

theorem upCol_adj {c : Plane → Fin 3} {k : Fin 3}
    (hno : ∀ n, Odd n → ∀ p : ℕ → Plane, p n = p 0 →
      ¬ ∀ i < n, c (p i) = k ∧ dist (p i) (p (i + 1)) = 1)
    {x y : Plane} (hx : c x = k) (hy : c y = k) (h : dist x y = 1) :
    upCol c k x ≠ upCol c k y := by
  have hr := upRep_eq hx hy h
  obtain ⟨n0, hn0⟩ := upRep_spec c k x
  obtain ⟨m0, hm0⟩ := upRep_spec c k y
  rw [← hr] at hm0
  unfold upCol
  rw [← hr]
  by_cases h1 : ∃ n, Even n ∧ UPath c k (upRep c k x) x n <;>
    by_cases h2 : ∃ n, Even n ∧ UPath c k (upRep c k x) y n
  · obtain ⟨n, hn, hpn⟩ := h1
    obtain ⟨m, hm, hpm⟩ := h2
    exact absurd hm ((parity hno hpn hpm hx hy h).1 hn)
  · rw [if_pos h1, if_neg h2]
    decide
  · rw [if_neg h1, if_pos h2]
    decide
  · exfalso
    exact h1 ⟨n0, (parity hno hn0 hm0 hx hy h).2 (fun hm => h2 ⟨m0, hm, hm0⟩), hn0⟩

theorem main : Hypothesis → Result := by
  intro H c
  by_contra hne
  have hno : ∀ k : Fin 3, ∀ n, Odd n → ∀ p : ℕ → Plane, p n = p 0 →
      ¬ ∀ i < n, c (p i) = k ∧ dist (p i) (p (i + 1)) = 1 :=
    fun k n hn p hp hs => hne ⟨k, n, hn, p, hp, hs⟩
  obtain ⟨x, y, hxy, hc⟩ := H (fun z => finProdFinEquiv (c z, upCol c (c z) z))
  have hpair := finProdFinEquiv.injective hc
  obtain ⟨h1, h2⟩ := Prod.mk.inj hpair
  have h3 : upCol c (c x) y = upCol c (c y) y := by rw [h1]
  exact upCol_adj (hno (c x)) rfl h1.symm hxy (h2.trans h3.symm)
