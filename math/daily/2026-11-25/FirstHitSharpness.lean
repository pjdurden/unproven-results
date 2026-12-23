/-
MIT License

Copyright (c) 2026 Rebracketing Intelligence contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Range

/-!
# Sharpness of the first-hit bound for issue 58

For the seven nonempty subsets of three points an ordering costs 7 + 3 + 1 = 11.
A list of length one costs just 7 but misses three sets, which explains the
coverage condition in the lower bound.

This formalizes the sharpness example in Prajjwal Chittori’s November 25 write-up.
`FirstHit.optimum` proves the total minimum 2 * (2^r - 1) - r on all nonempty
subsets of r points, allowing repeated and outside queries. `FirstHit.obstruction`
rules out every proposed constant 2 - 1/k for positive integers k. Neither
theorem assumes Frankl's conjecture. The conditional result is in the companion file.

Oli Project (AI-assisted) · Lean and Mathlib 4.36.0
Source, replay instructions and comparison with the companion's `questions`:
https://github.com/skishore23/Oli-Research/tree/aebc2877fe9a3c7cf2e36a066ada8e87f1991ed5/contributions/first-hit
-/

namespace FirstHit

variable {α : Type} [DecidableEq α]

/-- Count through the first yes, or charge the entire list if every answer is no. -/
def queries : List α → Finset α → ℕ
  | [], _ => 0
  | x :: xs, s => if x ∈ s then 1 else 1 + queries xs s

def family (A : Finset α) := A.powerset.erase ∅

def covers (A : Finset α) (l : List α) : Prop :=
  ∀ s ∈ family A, ∃ a ∈ l, a ∈ s

def total (A : Finset α) (l : List α) := ∑ s ∈ family A, queries l s

def exactCost : Prop :=
  ∀ (β : Type) [DecidableEq β] (A : Finset β),
    (family A).card + 1 = 2 ^ A.card ∧
    (∀ l : List β, covers A l → 2 * (family A).card ≤ total A l + A.card) ∧
    (∀ l : List β, l.Nodup → l.toFinset = A →
      covers A l ∧ total A l + A.card = 2 * (family A).card) ∧
    (∃ l : List β, covers A l ∧ total A l + A.card = 2 * (family A).card)

/-- For every positive k some admissible family forces mean cost above 2 - 1/k. -/
def sharp : Prop :=
  ∀ k : ℕ, 0 < k → ∃ A : Finset ℕ,
    (family A).Nonempty ∧ ∅ ∉ family A ∧
    (∀ s ∈ family A, ∀ t ∈ family A, s ∪ t ∈ family A) ∧
    ∀ l : List ℕ, covers A l →
      2 * k * (family A).card < k * total A l + (family A).card

def statement : Prop := exactCost ∧ sharp

end FirstHit

namespace FirstHit
open Finset
variable {α : Type} [DecidableEq α]

theorem size (A : Finset α) : (family A).card + 1 = 2 ^ A.card :=
  (card_erase_add_one (empty_mem_powerset A)).trans (card_powerset A)

theorem hits {A : Finset α} {l : List α} : covers A l ↔ A ⊆ l.toFinset := by
  constructor
  · intro h a ha
    obtain ⟨x, hx, hxa⟩ := h {a} (by simp [family, ha])
    obtain rfl := mem_singleton.mp hxa
    exact List.mem_toFinset.mpr hx
  · intro h s hs
    obtain ⟨hne, hsub⟩ := mem_erase.mp hs
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hne
    exact ⟨x, List.mem_toFinset.mp (h (mem_powerset.mp hsub hx)), hx⟩

theorem step (A : Finset α) (x : α) (xs : List α) :
    total A (x :: xs) = (family A).card + total (A.erase x) xs := by
  have residual : family (A.erase x) = (family A).filter (fun s => x ∉ s) := by
    ext s
    simp only [family, mem_filter, mem_erase, mem_powerset, subset_erase, and_assoc]
  unfold total
  rw [residual, sum_filter, card_eq_sum_ones, ← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  by_cases h : x ∈ s <;> simp [queries, h]

theorem lower (A : Finset α) (l : List α) (h : covers A l) :
    2 * (family A).card ≤ total A l + A.card := by
  rw [hits] at h
  induction l generalizing A with
  | nil =>
    have he : A = ∅ := subset_empty.mp h
    simp [he, family]
  | cons x xs ih =>
    rw [step]
    have htail : A.erase x ⊆ xs.toFinset := by
      intro y hy
      have hm := h (mem_of_mem_erase hy)
      rw [List.toFinset_cons, mem_insert] at hm
      exact hm.resolve_left (ne_of_mem_erase hy)
    have bound := ih (A.erase x) htail
    by_cases hx : x ∈ A
    · have eq := size A
      rw [← card_erase_add_one hx, pow_succ] at eq
      have := size (A.erase x)
      have := card_erase_add_one hx
      omega
    · rw [erase_eq_of_notMem hx] at bound ⊢
      omega

theorem attained (l : List α) (h : l.Nodup) :
    total l.toFinset l + l.toFinset.card = 2 * (family l.toFinset).card := by
  induction l with
  | nil => simp [total, family]
  | cons x xs ih =>
    obtain ⟨hx, hd⟩ := List.nodup_cons.mp h
    have ho : x ∉ xs.toFinset := by simpa using hx
    rw [List.toFinset_cons, step, erase_insert ho, card_insert_of_notMem ho]
    have eq := size (insert x xs.toFinset)
    rw [card_insert_of_notMem ho, pow_succ] at eq
    have := size xs.toFinset
    specialize ih hd
    omega

theorem optimum : exactCost := by
  intro β _ A
  refine ⟨size A, lower A, ?_, A.toList, hits.mpr (by simp), ?_⟩
  · rintro l hl rfl
    exact ⟨hits.mpr (by simp), attained l hl⟩
  · simpa using attained A.toList A.nodup_toList

theorem obstruction : sharp := by
  intro k _
  let A := range ((k + 2) + (k + 2))
  have gap : k * A.card < (family A).card := by
    have e := size A
    unfold A at *
    rw [card_range, pow_add, pow_succ, pow_succ] at e
    rw [card_range]
    have h := Nat.lt_two_pow_self (n := k)
    nlinarith
  refine ⟨A, card_pos.mp (by omega), notMem_erase _ _, ?_, ?_⟩
  · intro s hs t ht
    obtain ⟨hne, hsub⟩ := mem_erase.mp hs
    refine mem_erase.mpr ⟨?_, mem_powerset.mpr (union_subset (mem_powerset.mp hsub)
      (mem_powerset.mp (mem_erase.mp ht).2))⟩
    obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hne
    exact (show (s ∪ t).Nonempty from ⟨a, mem_union_left _ ha⟩).ne_empty
  · intro l hl
    nlinarith [Nat.mul_le_mul_left k (lower A l hl)]

theorem result : statement := ⟨optimum, obstruction⟩

end FirstHit

namespace FirstHit

theorem meetsTarget : statement := result

theorem emptyGround : covers (∅ : Finset ℕ) [] ∧ total (∅ : Finset ℕ) [] = 0 := by
  unfold covers
  decide +kernel

theorem orderThree :
    covers {0, 1, 2} [0, 1, 2] ∧ total {0, 1, 2} [0, 1, 2] = 11 := by
  unfold covers
  decide +kernel

theorem duplicate :
    covers {0, 1, 2} [0, 0, 1, 2] ∧ total {0, 1, 2} [0, 0, 1, 2] = 14 := by
  unfold covers
  decide +kernel

theorem irrelevant :
    covers {0, 1, 2} [3, 0, 1, 2] ∧ total {0, 1, 2} [3, 0, 1, 2] = 18 := by
  unfold covers
  decide +kernel

theorem missing :
    ¬ covers {0, 1, 2} [0] ∧ total {0, 1, 2} [0] + 3 < 2 * (family {0, 1, 2}).card := by
  unfold covers
  decide +kernel

end FirstHit
