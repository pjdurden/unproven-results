-- @@ Hyp
/-- Encode a tuple of bit strings over the alphabet `Option Bool`, where `none`
terminates each component. -/
def encodeTuple (l : List (List Bool)) : List (Option Bool) :=
  l.flatMap (fun w => w.map some ++ [none])

/-- A function from tuples of bit strings to bit strings is computable by a
(multi-stack) Turing machine in time polynomial in the total input length. -/
def PolyTime (f : List (List Bool) → List Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime encodeTuple (id : List Bool → List Bool) f)

/-- The string `1^n`. -/
def unary (n : ℕ) : List Bool := List.replicate n true

/-- Probability that a uniformly random bit string of length `m` satisfies `P`. -/
def prob (m : ℕ) (P : List Bool → Prop) : ℝ :=
  (Nat.card {r : Fin m → Bool // P (List.ofFn r)} : ℝ) / 2 ^ m

/-- The class NP, through polynomial-time verifiers. -/
def InNP (L : Set (List Bool)) : Prop :=
  ∃ (V : List (List Bool) → List Bool) (p : Polynomial ℕ), PolyTime V ∧
    ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V [x, w] = [true]

/-- The correct one-bit answer to the question `x ∈ L`. -/
def answer (L : Set (List Bool)) (x : List Bool) : List Bool :=
  [@decide (x ∈ L) (Classical.propDecidable _)]

/-- The distributional problem `(L, D)`, where `D n` is the distribution of
`S (1^n; s)` for uniform `s` of length `m n`, is in AvgBPP: it has a randomized errorless
heuristic scheme. On `x`, `1^n`, `1^k` (failure parameter `1/k`) and random coins, the
algorithm outputs an answer bit, or the empty string meaning "don't know".
On every `x` in the support it gives a wrong output with probability at most `1/4`, and
the fraction of `x` where it says "don't know" with probability at least `1/4`
is at most `1/k`. -/
def InAvgBPP (L : Set (List Bool)) (S : List (List Bool) → List Bool)
    (m : Polynomial ℕ) : Prop :=
  ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ), PolyTime A ∧
    ∀ n k : ℕ, 1 ≤ k →
      (∀ s : List Bool, s.length = m.eval n →
        prob (q.eval (n + k)) (fun r =>
          A [S [unary n, s], unary n, unary k, r] ≠ answer L (S [unary n, s]) ∧
          A [S [unary n, s], unary n, unary k, r] ≠ []) ≤ 1 / 4) ∧
      prob (m.eval n) (fun s =>
        (1 / 4 : ℝ) ≤ prob (q.eval (n + k)) (fun r =>
          A [S [unary n, s], unary n, unary k, r] = [])) ≤ 1 / (k : ℝ)

/-- Some NP problem with some polynomial-time samplable input distribution is hard on
average for randomized polynomial-time algorithms. -/
def NPHardOnAverage : Prop :=
  ∃ (L : Set (List Bool)) (S : List (List Bool) → List Bool) (m : Polynomial ℕ),
    InNP L ∧ PolyTime S ∧ ¬ InAvgBPP L S m

/-- `f` is a (strong) one-way function: it is polynomial-time computable, and every
probabilistic polynomial-time inverter, given `1^n` and `f x` for uniform `x` of length `n`,
finds a preimage with probability smaller than every inverse polynomial,
for all large `n`. The random string `z` consists of `x` followed by the inverter's coins. -/
def IsOneWay (f : List Bool → List Bool) : Prop :=
  (∃ F : List (List Bool) → List Bool, PolyTime F ∧ ∀ x, F [x] = f x) ∧
  ∀ (A : List (List Bool) → List Bool) (q : Polynomial ℕ), PolyTime A →
    ∀ c : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 ≤ n →
      prob (n + q.eval n) (fun z =>
        f (A [unary n, f (z.take n), z.drop n]) = f (z.take n)) < 1 / (n : ℝ) ^ c

/-- Pessiland: NP is hard on average, yet one-way functions do not exist. -/
def Hypothesis : Prop :=
  NPHardOnAverage ∧ ¬ ∃ f : List Bool → List Bool, IsOneWay f

-- @@ Stmt
/-- `f` is a polynomial-time map from proofs to theorems, and `L` is exactly the set of
statements having a proof shorter than a polynomial in the length of the statement. -/
def IsProofSystem (L : Set (List Bool)) (f : List Bool → List Bool) : Prop :=
  (∃ F : List (List Bool) → List Bool, PolyTime F ∧ ∀ x, F [x] = f x) ∧
  ∃ P : Polynomial ℕ, ∀ y, y ∈ L ↔ ∃ z : List Bool, z.length < P.eval y.length ∧ f z = y

/-- Given only the theorem proved by a random proof, some probabilistic polynomial-time
algorithm finds a proof of it with inverse polynomial probability, infinitely often. -/
def Reversible (f : List Bool → List Bool) : Prop :=
  ∃ (A : List (List Bool) → List Bool) (q : Polynomial ℕ) (c : ℕ), PolyTime A ∧
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
      1 / (n : ℝ) ^ c ≤ prob (n + q.eval n) (fun z =>
        f (A [unary n, f (z.take n), z.drop n]) = f (z.take n))

def Result : Prop :=
  ∃ (L : Set (List Bool)) (S : List (List Bool) → List Bool) (m : Polynomial ℕ),
    PolyTime S ∧ ¬ InAvgBPP L S m ∧
    (∃ f, IsProofSystem L f) ∧
    ∀ f, IsProofSystem L f → Reversible f

-- @@ Proof
/-! Counting steps -/

def Go {C : Type} (f : C → Option C) : ℕ → C → C → Prop
  | 0, a, b => a = b
  | n + 1, a, b => ∃ e, f a = some e ∧ Go f n e b

theorem go_cons {C : Type} {f : C → Option C} {n : ℕ} {a e b : C}
    (h : f a = some e) (g : Go f n e b) : Go f (n + 1) a b := by
  show ∃ e, f a = some e ∧ Go f n e b
  exact ⟨e, h, g⟩

theorem go_one {C : Type} {f : C → Option C} {a b : C}
    (h : f a = some b) : Go f 1 a b := by
  show ∃ e, f a = some e ∧ e = b
  exact ⟨b, h, rfl⟩

theorem go_trans {C : Type} {f : C → Option C} {n k : ℕ} {a b c : C}
    (h : Go f n a b) (g : Go f k b c) : Go f (n + k) a c := by
  induction n generalizing a with
  | zero =>
    have h' : a = b := h
    subst h'
    rwa [Nat.zero_add]
  | succ n ih =>
    obtain ⟨e, he, hg⟩ := h
    rw [Nat.add_right_comm]
    exact go_cons he (ih hg)

theorem iter_none {C : Type} (f : C → Option C) (n : ℕ) :
    (flip bind f : Option C → Option C)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih

theorem go_of_iter {C : Type} (f : C → Option C) (n : ℕ) (a b : C)
    (h : (flip bind f : Option C → Option C)^[n] (some a) = some b) : Go f n a b := by
  induction n generalizing a with
  | zero => exact Option.some.inj h
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    change (flip bind f : Option C → Option C)^[n] (f a) = some b at h
    rcases hf : f a with _ | e
    · rw [hf, iter_none] at h
      cases h
    · rw [hf] at h
      exact go_cons hf (ih e h)

theorem iter_of_go {C : Type} (f : C → Option C) (n : ℕ) (a b : C)
    (h : Go f n a b) : (flip bind f : Option C → Option C)^[n] (some a) = some b := by
  induction n generalizing a with
  | zero =>
    have h' : a = b := h
    subst h'
    rfl
  | succ n ih =>
    obtain ⟨e, he, hg⟩ := h
    rw [Function.iterate_succ_apply]
    change (flip bind f : Option C → Option C)^[n] (f a) = some b
    rw [he]
    exact ih e hg

/-! Decoding proof strings -/

def sc : Option Bool → List (Option Bool) → List Bool → List (Option Bool) →
    List (Option Bool) × List Bool
  | none, T, s, [] => (T, s)
  | some _, T, s, [] => (none :: T, s)
  | none, T, s, none :: u => sc none T s u
  | some true, T, s, none :: u => sc (some true) T s u
  | some false, T, s, none :: u => sc (some false) T s u
  | none, T, s, some b :: u => sc none (some b :: T) (b :: s) u
  | some true, T, s, some b :: u => sc (some false) (some b :: T) s u
  | some false, T, s, some true :: u => sc (some true) T s u
  | some false, T, s, some false :: u => sc none (none :: T) s u

theorem sc_len : ∀ (u : List (Option Bool)) (M : Option Bool) (T : List (Option Bool))
    (s : List Bool), (sc M T s u).1.length ≤ T.length + u.length + 1 ∧
      (sc M T s u).2.length ≤ s.length + u.length := by
  intro u
  induction u with
  | nil => intro M T s; cases M <;> simp [sc]
  | cons a u ih =>
    intro M T s
    rcases a with _ | b
    · have h := ih M T s
      have e : sc M T s (none :: u) = sc M T s u := by
        rcases M with _ | (_ | _) <;> rfl
      rw [e]
      simp only [List.length_cons]
      constructor <;> omega
    · rcases M with _ | (_ | _)
      · have h := ih none (some b :: T) (b :: s)
        have e : sc none T s (some b :: u) = sc none (some b :: T) (b :: s) u := rfl
        rw [e]
        simp only [List.length_cons] at h ⊢
        constructor <;> omega
      · rcases b with _ | _
        · have h := ih none (none :: T) s
          have e : sc (some false) T s (some false :: u) = sc none (none :: T) s u := rfl
          rw [e]
          simp only [List.length_cons] at h ⊢
          constructor <;> omega
        · have h := ih (some true) T s
          have e : sc (some false) T s (some true :: u) = sc (some true) T s u := rfl
          rw [e]
          simp only [List.length_cons] at h ⊢
          constructor <;> omega
      · have h := ih (some false) (some b :: T) s
        have e : sc (some true) T s (some b :: u) = sc (some false) (some b :: T) s u := rfl
        rw [e]
        simp only [List.length_cons] at h ⊢
        constructor <;> omega

def nb : List (Option Bool) → ℕ
  | [] => 0
  | none :: u => nb u
  | some _ :: u => nb u + 1

theorem nb_enc (z : List Bool) : nb (encodeTuple [z]) = z.length := by
  have e : encodeTuple [z] = z.map some ++ [none] := by simp [encodeTuple]
  rw [e]
  induction z with
  | nil => rfl
  | cons b z ih =>
    have h := ih (by simp [encodeTuple])
    show nb (z.map some ++ [none]) + 1 = z.length + 1
    rw [h]

theorem enc2 (x w : List Bool) :
    encodeTuple [x, w] = x.map some ++ (none :: (w.map some ++ [none])) := by
  simp [encodeTuple]

theorem enc0 (w : List Bool) :
    encodeTuple [[], w] = none :: (w.map some ++ [none]) := by
  simp [encodeTuple]

theorem encC (b : Bool) (s w : List Bool) :
    encodeTuple [b :: s, w] = some b :: encodeTuple [s, w] := by
  simp [encodeTuple]

theorem encInj (x w w' : List Bool) (h : encodeTuple [x, w] = encodeTuple [x, w']) :
    w = w' := by
  rw [enc2, enc2] at h
  have h1 := List.append_cancel_left h
  have h3 := List.append_cancel_right (List.cons.inj h1).2
  exact List.map_injective_iff.mpr (Option.some_injective Bool) h3

theorem scN (w : List Bool) : ∀ (u : List (Option Bool)) (s : List Bool),
    ∃ s', sc none (encodeTuple [s, w]) s u = (encodeTuple [s', w], s') ∧
      s'.length ≤ s.length + nb u := by
  intro u
  induction u with
  | nil => intro s; exact ⟨s, rfl, Nat.le_add_right _ _⟩
  | cons a u ih =>
    intro s
    rcases a with _ | b
    · exact ih s
    · obtain ⟨s', h, hl⟩ := ih (b :: s)
      rw [encC b s w] at h
      refine ⟨s', h, ?_⟩
      have e : nb (some b :: u) = nb u + 1 := rfl
      rw [e]
      simp only [List.length_cons] at hl
      omega

theorem scS : ∀ (u : List (Option Bool)) (b : Bool) (w : List Bool),
    ∃ s' w', sc (some b) (w.map some ++ [none]) [] u = (encodeTuple [s', w'], s') ∧
      2 * w'.length + s'.length ≤ 2 * w.length + nb u + b.toNat := by
  intro u
  induction u with
  | nil =>
    intro b w
    refine ⟨[], w, ?_, ?_⟩
    · rw [enc0]
      rfl
    · simp only [List.length_nil]
      omega
  | cons a u ih =>
    intro b w
    rcases a with _ | c
    · cases b
      · exact ih false w
      · exact ih true w
    · have e : nb (some c :: u) = nb u + 1 := rfl
      cases b
      · cases c
        · obtain ⟨s', h, hl⟩ := scN w u []
          rw [enc0 w] at h
          refine ⟨s', w, h, ?_⟩
          rw [e]
          simp only [List.length_nil] at hl
          omega
        · obtain ⟨s', w', h, hl⟩ := ih true w
          refine ⟨s', w', h, ?_⟩
          rw [e]
          simp only [Bool.toNat_true, Bool.toNat_false] at hl ⊢
          omega
      · obtain ⟨s', w', h, hl⟩ := ih false (c :: w)
        refine ⟨s', w', h, ?_⟩
        rw [e]
        simp only [Bool.toNat_true, Bool.toNat_false, List.length_cons] at hl ⊢
        omega

def dec (u : List (Option Bool)) : List (Option Bool) × List Bool :=
  sc (some false) [none] [] u

theorem dec_spec (u : List (Option Bool)) :
    ∃ w, (dec u).1 = encodeTuple [(dec u).2, w] ∧
      2 * w.length + (dec u).2.length ≤ nb u := by
  obtain ⟨s', w', h, hl⟩ := scS u false []
  have h' : dec u = (encodeTuple [s', w'], s') := h
  refine ⟨w', ?_, ?_⟩
  · rw [h']
  · rw [h']
    simp only [List.length_nil, Bool.toNat_false] at hl
    show 2 * w'.length + s'.length ≤ nb u
    omega

def wOf (u : List (Option Bool)) : List Bool := Classical.choose (dec_spec u)

theorem wOf_eq (u : List (Option Bool)) :
    (dec u).1 = encodeTuple [(dec u).2, wOf u] := (Classical.choose_spec (dec_spec u)).1

theorem wOf_len (u : List (Option Bool)) :
    2 * (wOf u).length + (dec u).2.length ≤ nb u := (Classical.choose_spec (dec_spec u)).2

def dbl : List Bool → List Bool
  | [] => []
  | b :: v => true :: b :: dbl v

theorem dbl_len (v : List Bool) : (dbl v).length = 2 * v.length := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    show (dbl v).length + 1 + 1 = 2 * (v.length + 1)
    omega

theorem comp1 (R : List (Option Bool)) : ∀ (v w : List Bool),
    sc (some false) (w.map some ++ [none]) [] ((dbl v).map some ++ R) =
      sc (some false) ((v.reverse ++ w).map some ++ [none]) [] R := by
  intro v
  induction v with
  | nil => intro w; rfl
  | cons b v ih =>
    intro w
    have h := ih (b :: w)
    have e : (b :: v).reverse ++ w = v.reverse ++ (b :: w) := by simp
    rw [e]
    exact h

theorem comp2 (w : List Bool) : ∀ (v s : List Bool),
    sc none (encodeTuple [s, w]) s (v.map some ++ [none]) =
      (encodeTuple [v.reverse ++ s, w], v.reverse ++ s) := by
  intro v
  induction v with
  | nil => intro s; rfl
  | cons b v ih =>
    intro s
    have h := ih (b :: s)
    rw [encC b s w] at h
    have e : (b :: v).reverse ++ s = v.reverse ++ (b :: s) := by simp
    rw [e]
    exact h

theorem dec_full (x w : List Bool) :
    dec (encodeTuple [dbl w.reverse ++ false :: x.reverse]) = (encodeTuple [x, w], x) := by
  have e : encodeTuple [dbl w.reverse ++ false :: x.reverse] =
      (dbl w.reverse).map some ++ (some false :: (x.reverse.map some ++ [none])) := by
    simp [encodeTuple]
  rw [e]
  have h1 := comp1 (some false :: (x.reverse.map some ++ [none])) w.reverse []
  simp only [List.reverse_reverse, List.append_nil] at h1
  have h2 := comp2 w x.reverse []
  simp only [List.reverse_reverse, List.append_nil] at h2
  rw [enc0 w] at h2
  exact Eq.trans h1 h2

def hfun (V : List (List Bool) → List Bool) (x0 : List Bool) (l : List (List Bool)) :
    List Bool :=
  if V [(dec (encodeTuple l)).2, wOf (encodeTuple l)] = [true]
  then (dec (encodeTuple l)).2 else x0

theorem hfun_full (V : List (List Bool) → List Bool) (x0 x w : List Bool)
    (h : V [x, w] = [true]) :
    hfun V x0 [dbl w.reverse ++ false :: x.reverse] = x := by
  have hd := dec_full x w
  have h1 := wOf_eq (encodeTuple [dbl w.reverse ++ false :: x.reverse])
  rw [hd] at h1
  have h2 : w = wOf (encodeTuple [dbl w.reverse ++ false :: x.reverse]) := encInj x _ _ h1
  unfold hfun
  rw [hd, ← h2]
  exact if_pos h

/-! The machine -/

inductive Lab
  | start
  | read
  | check
  | clear
  deriving DecidableEq

instance instFintypeLab : Fintype Lab where
  elems := {Lab.start, Lab.read, Lab.check, Lab.clear}
  complete := by
    intro x
    cases x <;> decide

abbrev Reg : Type := Option Bool × Option (Option Bool)

def R0 : Reg := (some false, none)

def bitOf : Option (Option Bool) → Bool
  | none => false
  | some none => false
  | some (some b) => b

def isSep : Option (Option Bool) → Bool
  | none => false
  | some none => true
  | some (some _) => false

def isB : Option Bool → Bool
  | none => false
  | some true => true
  | some false => false

section Machine

variable {K Λ σ Λ' σ' : Type} [DecidableEq K] {Γ : K → Type}

abbrev Gam (Γ : K → Type) : K ⊕ Bool → Type
  | Sum.inl k => Γ k
  | Sum.inr false => Option Bool
  | Sum.inr true => Bool

def tr : Turing.TM2.Stmt Γ Λ σ → Turing.TM2.Stmt (Gam Γ) (Λ ⊕ Lab) (σ × Reg)
  | Turing.TM2.Stmt.push k f q =>
      Turing.TM2.Stmt.push (Sum.inl k) (fun s => f s.1) (tr q)
  | Turing.TM2.Stmt.peek k f q =>
      Turing.TM2.Stmt.peek (Sum.inl k) (fun s o => (f s.1 o, s.2)) (tr q)
  | Turing.TM2.Stmt.pop k f q =>
      Turing.TM2.Stmt.pop (Sum.inl k) (fun s o => (f s.1 o, s.2)) (tr q)
  | Turing.TM2.Stmt.load a q => Turing.TM2.Stmt.load (fun s => (a s.1, s.2)) (tr q)
  | Turing.TM2.Stmt.branch p q1 q2 =>
      Turing.TM2.Stmt.branch (fun s => p s.1) (tr q1) (tr q2)
  | Turing.TM2.Stmt.goto l => Turing.TM2.Stmt.goto (fun s => Sum.inl (l s.1))
  | Turing.TM2.Stmt.halt => Turing.TM2.Stmt.goto (fun _ => Sum.inr Lab.check)

def joinS (S : ∀ k, List (Γ k)) (i : List (Option Bool)) (s : List Bool) :
    ∀ k, List (Gam Γ k)
  | Sum.inl k => S k
  | Sum.inr false => i
  | Sum.inr true => s

theorem upd_inl (S : ∀ k, List (Γ k)) (i : List (Option Bool)) (s : List Bool) (k : K)
    (l : List (Γ k)) :
    Function.update (joinS S i s) (Sum.inl k) l = joinS (Function.update S k l) i s := by
  funext j
  rcases j with j | (_ | _)
  · by_cases h : j = k
    · subst h
      simp [joinS]
    · have h' : (Sum.inl j : K ⊕ Bool) ≠ Sum.inl k := fun e => h (Sum.inl.inj e)
      rw [Function.update_of_ne h']
      show S j = Function.update S k l j
      rw [Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]
    rfl
  · rw [Function.update_of_ne (by simp)]
    rfl

theorem upd_in (S : ∀ k, List (Γ k)) (i : List (Option Bool)) (s : List Bool)
    (l : List (Option Bool)) :
    Function.update (joinS S i s) (Sum.inr false) l = joinS S l s := by
  funext j
  rcases j with j | (_ | _)
  · rw [Function.update_of_ne (by simp)]
    rfl
  · rfl
  · rw [Function.update_of_ne (by simp)]
    rfl

theorem upd_sv (S : ∀ k, List (Γ k)) (i : List (Option Bool)) (s : List Bool)
    (l : List Bool) :
    Function.update (joinS S i s) (Sum.inr true) l = joinS S i l := by
  funext j
  rcases j with j | (_ | _)
  · rw [Function.update_of_ne (by simp)]
    rfl
  · rw [Function.update_of_ne (by simp)]
    rfl
  · rfl

def toL : Option Λ → Λ ⊕ Lab
  | some l => Sum.inl l
  | none => Sum.inr Lab.check

def conv (i : List (Option Bool)) (s : List Bool) (r : Reg) (c : Turing.TM2.Cfg Γ Λ σ) :
    Turing.TM2.Cfg (Gam Γ) (Λ ⊕ Lab) (σ × Reg) :=
  ⟨some (toL c.l), (c.var, r), joinS c.stk i s⟩

theorem tr_aux (i : List (Option Bool)) (s : List Bool) (r : Reg)
    (q : Turing.TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    Turing.TM2.stepAux (tr q) (v, r) (joinS S i s) =
      conv i s r (Turing.TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    exact (congrArg (Turing.TM2.stepAux (tr q) (v, r))
      (upd_inl S i s k (f v :: S k))).trans (ih v (Function.update S k (f v :: S k)))
  | peek k f q ih => exact ih (f v (S k).head?) S
  | pop k f q ih =>
    exact (congrArg (Turing.TM2.stepAux (tr q) (f v (S k).head?, r))
      (upd_inl S i s k (S k).tail)).trans
      (ih (f v (S k).head?) (Function.update S k (S k).tail))
  | load a q ih => exact ih (a v) S
  | branch p q1 q2 ih1 ih2 =>
    change cond (p v) (Turing.TM2.stepAux (tr q1) (v, r) (joinS S i s))
        (Turing.TM2.stepAux (tr q2) (v, r) (joinS S i s)) =
      conv i s r (cond (p v) (Turing.TM2.stepAux q1 v S) (Turing.TM2.stepAux q2 v S))
    cases p v with
    | false => exact ih2 v S
    | true => exact ih1 v S
  | goto l => rfl
  | halt => rfl

def st (k : K) (l : List (Γ k)) : ∀ j, List (Γ j) :=
  Function.update (fun _ => []) k l

theorem st_upd (k : K) (l l' : List (Γ k)) :
    Function.update (st k l) k l' = st k l' := by
  simp [st]

theorem st_at (k : K) (l : List (Γ k)) : st k l k = l := by
  simp [st]

theorem st_nil (k : K) : (st k [] : ∀ j, List (Γ j)) = fun _ => [] :=
  Function.update_eq_self k (fun j => ([] : List (Γ j)))

theorem st_len (k j : K) (l : List (Γ k)) : (st k l j).length ≤ l.length := by
  by_cases h : j = k
  · subst h
    rw [st_at]
  · unfold st
    rw [Function.update_of_ne h]
    exact Nat.zero_le _

theorem nil_join (k : K) :
    (fun _ => [] : ∀ j, List (Gam Γ j)) = joinS (st k []) [] [] := by
  funext j
  rcases j with j | (_ | _)
  · show [] = (st k [] : ∀ j, List (Γ j)) j
    rw [st_nil]
  · rfl
  · rfl

theorem st_in (k : K) (u : List (Option Bool)) :
    (st (Sum.inr false) u : ∀ j, List (Gam Γ j)) = joinS (st k []) u [] :=
  (congrArg (fun T : ∀ j, List (Gam Γ j) => Function.update T (Sum.inr false) u)
    (nil_join k)).trans (upd_in _ _ _ _)

theorem st_sv (k : K) (u : List Bool) :
    (st (Sum.inr true) u : ∀ j, List (Gam Γ j)) = joinS (st k []) [] u :=
  (congrArg (fun T : ∀ j, List (Gam Γ j) => Function.update T (Sum.inr true) u)
    (nil_join k)).trans (upd_sv _ _ _ _)

theorem aux_pop_in (g : σ' → Option (Gam Γ (Sum.inr false)) → σ')
    (q : Turing.TM2.Stmt (Gam Γ) Λ' σ') (v : σ') (S : ∀ k, List (Γ k))
    (i : List (Option Bool)) (s : List Bool) :
    Turing.TM2.stepAux (Turing.TM2.Stmt.pop (Sum.inr false) g q) v (joinS S i s) =
      Turing.TM2.stepAux q (g v i.head?) (joinS S i.tail s) :=
  congrArg (Turing.TM2.stepAux q (g v i.head?)) (upd_in S i s i.tail)

theorem aux_pop_sv (g : σ' → Option (Gam Γ (Sum.inr true)) → σ')
    (q : Turing.TM2.Stmt (Gam Γ) Λ' σ') (v : σ') (S : ∀ k, List (Γ k))
    (i : List (Option Bool)) (s : List Bool) :
    Turing.TM2.stepAux (Turing.TM2.Stmt.pop (Sum.inr true) g q) v (joinS S i s) =
      Turing.TM2.stepAux q (g v s.head?) (joinS S i s.tail) :=
  congrArg (Turing.TM2.stepAux q (g v s.head?)) (upd_sv S i s s.tail)

theorem aux_push_sv (g : σ' → Gam Γ (Sum.inr true))
    (q : Turing.TM2.Stmt (Gam Γ) Λ' σ') (v : σ') (S : ∀ k, List (Γ k))
    (i : List (Option Bool)) (s : List Bool) :
    Turing.TM2.stepAux (Turing.TM2.Stmt.push (Sum.inr true) g q) v (joinS S i s) =
      Turing.TM2.stepAux q v (joinS S i (g v :: s)) :=
  congrArg (Turing.TM2.stepAux q v) (upd_sv S i s (g v :: s))

theorem aux_push_st (k : K) (g : σ' → Gam Γ (Sum.inl k))
    (q : Turing.TM2.Stmt (Gam Γ) Λ' σ') (v : σ') (l : List (Γ k))
    (i : List (Option Bool)) (s : List Bool) :
    Turing.TM2.stepAux (Turing.TM2.Stmt.push (Sum.inl k) g q) v (joinS (st k l) i s) =
      Turing.TM2.stepAux q v (joinS (st k (g v :: l)) i s) := by
  refine (congrArg (Turing.TM2.stepAux q v)
    (upd_inl (st k l) i s k (g v :: st k l k))).trans ?_
  rw [st_upd, st_at]

theorem aux_pop_st (k : K) (g : σ' → Option (Gam Γ (Sum.inl k)) → σ')
    (q : Turing.TM2.Stmt (Gam Γ) Λ' σ') (v : σ') (l : List (Γ k))
    (i : List (Option Bool)) (s : List Bool) :
    Turing.TM2.stepAux (Turing.TM2.Stmt.pop (Sum.inl k) g q) v (joinS (st k l) i s) =
      Turing.TM2.stepAux q (g v l.head?) (joinS (st k l.tail) i s) := by
  refine (congrArg (Turing.TM2.stepAux q (g v (st k l k).head?))
    (upd_inl (st k l) i s k (st k l k).tail)).trans ?_
  rw [st_upd, st_at]

theorem aux_branch (p : σ' → Bool) (q1 q2 : Turing.TM2.Stmt (Gam Γ) Λ' σ') (v : σ')
    (S : ∀ k, List (Gam Γ k)) :
    Turing.TM2.stepAux (Turing.TM2.Stmt.branch p q1 q2) v S =
      cond (p v) (Turing.TM2.stepAux q1 v S) (Turing.TM2.stepAux q2 v S) := rfl

theorem aux_load (a : σ' → σ') (q : Turing.TM2.Stmt (Gam Γ) Λ' σ') (v : σ')
    (S : ∀ k, List (Gam Γ k)) :
    Turing.TM2.stepAux (Turing.TM2.Stmt.load a q) v S =
      Turing.TM2.stepAux q (a v) S := rfl

theorem aux_goto (a : σ' → Λ') (v : σ') (S : ∀ k, List (Gam Γ k)) :
    Turing.TM2.stepAux (Turing.TM2.Stmt.goto a) v S = ⟨some (a v), v, S⟩ := rfl

theorem aux_halt (v : σ') (S : ∀ k, List (Gam Γ k)) :
    Turing.TM2.stepAux (Turing.TM2.Stmt.halt : Turing.TM2.Stmt (Gam Γ) Λ' σ') v S =
      ⟨none, v, S⟩ := rfl

def pushAll (q : Turing.TM2.Stmt (Gam Γ) Λ' σ') :
    List Bool → Turing.TM2.Stmt (Gam Γ) Λ' σ'
  | [] => q
  | b :: t => pushAll (Turing.TM2.Stmt.push (Sum.inr true) (fun _ => b) q) t

theorem aux_pushAll (l : List Bool) (q : Turing.TM2.Stmt (Gam Γ) Λ' σ') (v : σ')
    (S : ∀ k, List (Γ k)) (i : List (Option Bool)) (s : List Bool) :
    Turing.TM2.stepAux (pushAll q l) v (joinS S i s) =
      Turing.TM2.stepAux q v (joinS S i (l ++ s)) := by
  induction l generalizing q with
  | nil => rfl
  | cons b t ih =>
    exact (ih (Turing.TM2.Stmt.push (Sum.inr true) (fun _ => b) q)).trans
      (aux_push_sv (fun _ => b) q v S i (t ++ s))

def readS (main : Λ) (v0 : σ) (k0 : K) (ein : Option Bool → Γ k0) :
    Turing.TM2.Stmt (Gam Γ) (Λ ⊕ Lab) (σ × Reg) :=
  Turing.TM2.Stmt.pop (Sum.inr false) (fun s o => (s.1, (s.2.1, o)))
    (Turing.TM2.Stmt.branch (fun s => s.2.2.isNone)
      (Turing.TM2.Stmt.branch (fun s => s.2.1.isNone)
        (Turing.TM2.Stmt.load (fun _ => (v0, R0))
          (Turing.TM2.Stmt.goto (fun _ => Sum.inl main)))
        (Turing.TM2.Stmt.push (Sum.inl k0) (fun _ => ein none)
          (Turing.TM2.Stmt.load (fun _ => (v0, R0))
            (Turing.TM2.Stmt.goto (fun _ => Sum.inl main)))))
      (Turing.TM2.Stmt.branch (fun s => isSep s.2.2)
        (Turing.TM2.Stmt.goto (fun _ => Sum.inr Lab.read))
        (Turing.TM2.Stmt.branch (fun s => s.2.1.isNone)
          (Turing.TM2.Stmt.push (Sum.inl k0) (fun s => ein (some (bitOf s.2.2)))
            (Turing.TM2.Stmt.push (Sum.inr true) (fun s => bitOf s.2.2)
              (Turing.TM2.Stmt.goto (fun _ => Sum.inr Lab.read))))
          (Turing.TM2.Stmt.branch (fun s => isB s.2.1)
            (Turing.TM2.Stmt.push (Sum.inl k0) (fun s => ein (some (bitOf s.2.2)))
              (Turing.TM2.Stmt.load (fun s => (s.1, (some false, s.2.2)))
                (Turing.TM2.Stmt.goto (fun _ => Sum.inr Lab.read))))
            (Turing.TM2.Stmt.branch (fun s => bitOf s.2.2)
              (Turing.TM2.Stmt.load (fun s => (s.1, (some true, s.2.2)))
                (Turing.TM2.Stmt.goto (fun _ => Sum.inr Lab.read)))
              (Turing.TM2.Stmt.push (Sum.inl k0) (fun _ => ein none)
                (Turing.TM2.Stmt.load (fun s => (s.1, (none, s.2.2)))
                  (Turing.TM2.Stmt.goto (fun _ => Sum.inr Lab.read)))))))))

def checkS (v0 : σ) (k1 : K) (eout : Γ k1 → Bool) :
    Turing.TM2.Stmt (Gam Γ) (Λ ⊕ Lab) (σ × Reg) :=
  Turing.TM2.Stmt.pop (Sum.inl k1) (fun s o => (s.1, (Option.map eout o, s.2.2)))
    (Turing.TM2.Stmt.pop (Sum.inl k1)
      (fun s o => (s.1, (s.2.1, Option.map (fun _ => (none : Option Bool)) o)))
      (Turing.TM2.Stmt.branch (fun s => isB s.2.1 && s.2.2.isNone)
        (Turing.TM2.Stmt.load (fun _ => (v0, R0)) Turing.TM2.Stmt.halt)
        (Turing.TM2.Stmt.goto (fun _ => Sum.inr Lab.clear))))

def clearS (v0 : σ) (k1 : K) (eout : Γ k1 → Bool) (x0 : List Bool) :
    Turing.TM2.Stmt (Gam Γ) (Λ ⊕ Lab) (σ × Reg) :=
  Turing.TM2.Stmt.pop (Sum.inl k1) (fun s o => (s.1, (Option.map eout o, s.2.2)))
    (Turing.TM2.Stmt.pop (Sum.inr true)
      (fun s o => (s.1, (s.2.1, Option.map (some : Bool → Option Bool) o)))
      (Turing.TM2.Stmt.branch (fun s => s.2.1.isNone && s.2.2.isNone)
        (pushAll (Turing.TM2.Stmt.load (fun _ => (v0, R0)) Turing.TM2.Stmt.halt) x0)
        (Turing.TM2.Stmt.goto (fun _ => Sum.inr Lab.clear))))

def MM (m : Λ → Turing.TM2.Stmt Γ Λ σ) (main : Λ) (v0 : σ) (k0 k1 : K)
    (ein : Option Bool → Γ k0) (eout : Γ k1 → Bool) (x0 : List Bool) :
    Λ ⊕ Lab → Turing.TM2.Stmt (Gam Γ) (Λ ⊕ Lab) (σ × Reg)
  | Sum.inl l => tr (m l)
  | Sum.inr Lab.start => Turing.TM2.Stmt.push (Sum.inl k0) (fun _ => ein none)
      (Turing.TM2.Stmt.goto (fun _ => Sum.inr Lab.read))
  | Sum.inr Lab.read => readS main v0 k0 ein
  | Sum.inr Lab.check => checkS v0 k1 eout
  | Sum.inr Lab.clear => clearS v0 k1 eout x0

variable (m : Λ → Turing.TM2.Stmt Γ Λ σ) (main : Λ) (v0 : σ) (k0 k1 : K)
    (ein : Option Bool → Γ k0) (eout : Γ k1 → Bool) (x0 : List Bool)

theorem start_step (u : List (Option Bool)) :
    Turing.TM2.step (MM m main v0 k0 k1 ein eout x0)
      ⟨some (Sum.inr Lab.start), (v0, R0), joinS (st k0 []) u []⟩ =
    some ⟨some (Sum.inr Lab.read), (v0, (some false, none)),
      joinS (st k0 (List.map ein [none])) u []⟩ :=
  congrArg some (aux_push_st k0 (fun _ => ein none)
    (Turing.TM2.Stmt.goto (fun _ => Sum.inr Lab.read)) (v0, R0) [] u [])

theorem rd_nil_c (o : Option (Option Bool)) (T : List (Option Bool)) (s : List Bool) :
    Turing.TM2.step (MM m main v0 k0 k1 ein eout x0)
      ⟨some (Sum.inr Lab.read), (v0, (none, o)), joinS (st k0 (T.map ein)) [] s⟩ =
    some ⟨some (Sum.inl main), (v0, R0), joinS (st k0 (T.map ein)) [] s⟩ := by
  show some (Turing.TM2.stepAux (readS main v0 k0 ein) _ _) = some _
  simp only [readS, aux_pop_in, aux_branch, aux_load, aux_goto, List.head?_nil,
    List.tail_nil, Option.isNone_none, cond_true]

theorem rd_nil_s (b : Bool) (o : Option (Option Bool)) (T : List (Option Bool))
    (s : List Bool) :
    Turing.TM2.step (MM m main v0 k0 k1 ein eout x0)
      ⟨some (Sum.inr Lab.read), (v0, (some b, o)), joinS (st k0 (T.map ein)) [] s⟩ =
    some ⟨some (Sum.inl main), (v0, R0),
      joinS (st k0 (List.map ein (none :: T))) [] s⟩ := by
  show some (Turing.TM2.stepAux (readS main v0 k0 ein) _ _) = some _
  simp only [readS, aux_pop_in, aux_branch, aux_load, aux_goto, aux_push_st, List.head?_nil,
    List.tail_nil, Option.isNone_none, Option.isNone_some, cond_true, cond_false,
    List.map_cons]

theorem rd_sep (M : Option Bool) (o : Option (Option Bool)) (T u : List (Option Bool))
    (s : List Bool) :
    Turing.TM2.step (MM m main v0 k0 k1 ein eout x0)
      ⟨some (Sum.inr Lab.read), (v0, (M, o)), joinS (st k0 (T.map ein)) (none :: u) s⟩ =
    some ⟨some (Sum.inr Lab.read), (v0, (M, some none)),
      joinS (st k0 (T.map ein)) u s⟩ := by
  show some (Turing.TM2.stepAux (readS main v0 k0 ein) _ _) = some _
  simp only [readS, aux_pop_in, aux_branch, aux_goto, List.head?_cons,
    List.tail_cons, Option.isNone_some, isSep, cond_true, cond_false]

theorem rd_c (b : Bool) (o : Option (Option Bool)) (T u : List (Option Bool))
    (s : List Bool) :
    Turing.TM2.step (MM m main v0 k0 k1 ein eout x0)
      ⟨some (Sum.inr Lab.read), (v0, (none, o)),
        joinS (st k0 (T.map ein)) (some b :: u) s⟩ =
    some ⟨some (Sum.inr Lab.read), (v0, (none, some (some b))),
      joinS (st k0 (List.map ein (some b :: T))) u (b :: s)⟩ := by
  show some (Turing.TM2.stepAux (readS main v0 k0 ein) _ _) = some _
  simp only [readS, aux_pop_in, aux_branch, aux_goto, aux_push_st, aux_push_sv,
    List.head?_cons, List.tail_cons, Option.isNone_some, Option.isNone_none, isSep, bitOf,
    cond_true, cond_false, List.map_cons]

theorem rd_b (b : Bool) (o : Option (Option Bool)) (T u : List (Option Bool))
    (s : List Bool) :
    Turing.TM2.step (MM m main v0 k0 k1 ein eout x0)
      ⟨some (Sum.inr Lab.read), (v0, (some true, o)),
        joinS (st k0 (T.map ein)) (some b :: u) s⟩ =
    some ⟨some (Sum.inr Lab.read), (v0, (some false, some (some b))),
      joinS (st k0 (List.map ein (some b :: T))) u s⟩ := by
  show some (Turing.TM2.stepAux (readS main v0 k0 ein) _ _) = some _
  simp only [readS, aux_pop_in, aux_branch, aux_goto, aux_load, aux_push_st,
    List.head?_cons, List.tail_cons, Option.isNone_some, isSep, isB, bitOf,
    cond_true, cond_false, List.map_cons]

theorem rd_at (o : Option (Option Bool)) (T u : List (Option Bool)) (s : List Bool) :
    Turing.TM2.step (MM m main v0 k0 k1 ein eout x0)
      ⟨some (Sum.inr Lab.read), (v0, (some false, o)),
        joinS (st k0 (T.map ein)) (some true :: u) s⟩ =
    some ⟨some (Sum.inr Lab.read), (v0, (some true, some (some true))),
      joinS (st k0 (T.map ein)) u s⟩ := by
  show some (Turing.TM2.stepAux (readS main v0 k0 ein) _ _) = some _
  simp only [readS, aux_pop_in, aux_branch, aux_goto, aux_load,
    List.head?_cons, List.tail_cons, Option.isNone_some, isSep, isB, bitOf,
    cond_true, cond_false]

theorem rd_af (o : Option (Option Bool)) (T u : List (Option Bool)) (s : List Bool) :
    Turing.TM2.step (MM m main v0 k0 k1 ein eout x0)
      ⟨some (Sum.inr Lab.read), (v0, (some false, o)),
        joinS (st k0 (T.map ein)) (some false :: u) s⟩ =
    some ⟨some (Sum.inr Lab.read), (v0, (none, some (some false))),
      joinS (st k0 (List.map ein (none :: T))) u s⟩ := by
  show some (Turing.TM2.stepAux (readS main v0 k0 ein) _ _) = some _
  simp only [readS, aux_pop_in, aux_branch, aux_goto, aux_load, aux_push_st,
    List.head?_cons, List.tail_cons, Option.isNone_some, isSep, isB, bitOf,
    cond_false, List.map_cons]

theorem read_go (u : List (Option Bool)) : ∀ (M : Option Bool) (o : Option (Option Bool))
    (T : List (Option Bool)) (s : List Bool),
    Go (Turing.TM2.step (MM m main v0 k0 k1 ein eout x0)) (u.length + 1)
      ⟨some (Sum.inr Lab.read), (v0, (M, o)), joinS (st k0 (T.map ein)) u s⟩
      ⟨some (Sum.inl main), (v0, R0),
        joinS (st k0 ((sc M T s u).1.map ein)) [] (sc M T s u).2⟩ := by
  induction u with
  | nil =>
    intro M o T s
    rcases M with _ | b
    · exact go_one (rd_nil_c m main v0 k0 k1 ein eout x0 o T s)
    · exact go_one (rd_nil_s m main v0 k0 k1 ein eout x0 b o T s)
  | cons a u ih =>
    intro M o T s
    rcases a with _ | b
    · rcases M with _ | (_ | _)
      · exact go_cons (rd_sep m main v0 k0 k1 ein eout x0 none o T u s)
          (ih none _ T s)
      · exact go_cons (rd_sep m main v0 k0 k1 ein eout x0 (some false) o T u s)
          (ih (some false) _ T s)
      · exact go_cons (rd_sep m main v0 k0 k1 ein eout x0 (some true) o T u s)
          (ih (some true) _ T s)
    · rcases M with _ | (_ | _)
      · exact go_cons (rd_c m main v0 k0 k1 ein eout x0 b o T u s)
          (ih none _ (some b :: T) (b :: s))
      · rcases b with _ | _
        · exact go_cons (rd_af m main v0 k0 k1 ein eout x0 o T u s)
            (ih none _ (none :: T) s)
        · exact go_cons (rd_at m main v0 k0 k1 ein eout x0 o T u s)
            (ih (some true) _ T s)
      · exact go_cons (rd_b m main v0 k0 k1 ein eout x0 b o T u s)
          (ih (some false) _ (some b :: T) s)

theorem sim (i : List (Option Bool)) (s : List Bool) (r : Reg) (n : ℕ)
    (c d : Turing.TM2.Cfg Γ Λ σ) (h : Go (Turing.TM2.step m) n c d) :
    Go (Turing.TM2.step (MM m main v0 k0 k1 ein eout x0)) n
      (conv i s r c) (conv i s r d) := by
  induction n generalizing c with
  | zero =>
    have h' : c = d := h
    subst h'
    show conv i s r c = conv i s r c
    rfl
  | succ n ih =>
    obtain ⟨e, he, hg⟩ := h
    rcases c with ⟨_ | l, v, S⟩
    · have h0 : (none : Option (Turing.TM2.Cfg Γ Λ σ)) = some e := he
      cases h0
    · have he' : Turing.TM2.stepAux (m l) v S = e := Option.some.inj he
      subst he'
      refine go_cons ?_ (ih _ hg)
      exact congrArg some (tr_aux i s r (m l) v S)

theorem ck_nil (r : Reg) (x : List Bool) :
    Turing.TM2.step (MM m main v0 k0 k1 ein eout x0)
      ⟨some (Sum.inr Lab.check), (v0, r), joinS (st k1 []) [] x⟩ =
    some ⟨some (Sum.inr Lab.clear), (v0, (none, none)), joinS (st k1 []) [] x⟩ := by
  show some (Turing.TM2.stepAux (checkS v0 k1 eout) _ _) = some _
  simp only [checkS, aux_pop_st, aux_branch, aux_goto, List.head?_nil, List.tail_nil,
    Option.map_none, isB, Bool.false_and, cond_false]

theorem ck_true (r : Reg) (x : List Bool) (g : Γ k1) (hg : eout g = true) :
    Turing.TM2.step (MM m main v0 k0 k1 ein eout x0)
      ⟨some (Sum.inr Lab.check), (v0, r), joinS (st k1 [g]) [] x⟩ =
    some ⟨none, (v0, R0), joinS (st k1 []) [] x⟩ := by
  show some (Turing.TM2.stepAux (checkS v0 k1 eout) _ _) = some _
  simp only [checkS, aux_pop_st, aux_branch, aux_load, aux_halt, List.head?_cons,
    List.head?_nil, List.tail_cons, List.tail_nil, Option.map_some, Option.map_none, hg, isB,
    Option.isNone_none, Bool.and_true, cond_true]

theorem ck_false (r : Reg) (x : List Bool) (g : Γ k1) (hg : eout g = false) :
    Turing.TM2.step (MM m main v0 k0 k1 ein eout x0)
      ⟨some (Sum.inr Lab.check), (v0, r), joinS (st k1 [g]) [] x⟩ =
    some ⟨some (Sum.inr Lab.clear), (v0, (some false, none)),
      joinS (st k1 []) [] x⟩ := by
  show some (Turing.TM2.stepAux (checkS v0 k1 eout) _ _) = some _
  simp only [checkS, aux_pop_st, aux_branch, aux_goto, List.head?_cons,
    List.head?_nil, List.tail_cons, List.tail_nil, Option.map_some, Option.map_none, hg, isB,
    Bool.false_and, cond_false]

theorem ck_two (r : Reg) (x : List Bool) (g g' : Γ k1) (t : List (Γ k1)) :
    Turing.TM2.step (MM m main v0 k0 k1 ein eout x0)
      ⟨some (Sum.inr Lab.check), (v0, r), joinS (st k1 (g :: g' :: t)) [] x⟩ =
    some ⟨some (Sum.inr Lab.clear), (v0, (some (eout g), some none)),
      joinS (st k1 t) [] x⟩ := by
  show some (Turing.TM2.stepAux (checkS v0 k1 eout) _ _) = some _
  simp only [checkS, aux_pop_st, aux_branch, aux_goto, List.head?_cons,
    List.tail_cons, Option.map_some, Option.isNone_some,
    Bool.and_false, cond_false]

theorem cl_halt (r : Reg) :
    Turing.TM2.step (MM m main v0 k0 k1 ein eout x0)
      ⟨some (Sum.inr Lab.clear), (v0, r), joinS (st k1 []) [] []⟩ =
    some ⟨none, (v0, R0), joinS (st k1 []) [] x0⟩ := by
  show some (Turing.TM2.stepAux (clearS v0 k1 eout x0) _ _) = some _
  simp only [clearS, aux_pop_st, aux_pop_sv, aux_branch, aux_load, aux_halt, aux_pushAll,
    List.head?_nil, List.tail_nil, Option.map_none, Option.isNone_none, Bool.and_true,
    cond_true, List.append_nil]

theorem cl_l (r : Reg) (g : Γ k1) (t : List (Γ k1)) :
    Turing.TM2.step (MM m main v0 k0 k1 ein eout x0)
      ⟨some (Sum.inr Lab.clear), (v0, r), joinS (st k1 (g :: t)) [] []⟩ =
    some ⟨some (Sum.inr Lab.clear), (v0, (some (eout g), none)),
      joinS (st k1 t) [] []⟩ := by
  show some (Turing.TM2.stepAux (clearS v0 k1 eout x0) _ _) = some _
  simp only [clearS, aux_pop_st, aux_pop_sv, aux_branch, aux_goto,
    List.head?_nil, List.tail_nil, List.head?_cons, List.tail_cons, Option.map_some,
    Option.map_none, Option.isNone_some, Bool.false_and, cond_false]

theorem cl_r (r : Reg) (b : Bool) (s : List Bool) :
    Turing.TM2.step (MM m main v0 k0 k1 ein eout x0)
      ⟨some (Sum.inr Lab.clear), (v0, r), joinS (st k1 []) [] (b :: s)⟩ =
    some ⟨some (Sum.inr Lab.clear), (v0, (none, some (some b))),
      joinS (st k1 []) [] s⟩ := by
  show some (Turing.TM2.stepAux (clearS v0 k1 eout x0) _ _) = some _
  simp only [clearS, aux_pop_st, aux_pop_sv, aux_branch, aux_goto,
    List.head?_nil, List.tail_nil, List.head?_cons, List.tail_cons, Option.map_some,
    Option.map_none, Option.isNone_some, Bool.and_false, cond_false]

theorem cl_lr (r : Reg) (g : Γ k1) (t : List (Γ k1)) (b : Bool) (s : List Bool) :
    Turing.TM2.step (MM m main v0 k0 k1 ein eout x0)
      ⟨some (Sum.inr Lab.clear), (v0, r), joinS (st k1 (g :: t)) [] (b :: s)⟩ =
    some ⟨some (Sum.inr Lab.clear), (v0, (some (eout g), some (some b))),
      joinS (st k1 t) [] s⟩ := by
  show some (Turing.TM2.stepAux (clearS v0 k1 eout x0) _ _) = some _
  simp only [clearS, aux_pop_st, aux_pop_sv, aux_branch, aux_goto,
    List.head?_cons, List.tail_cons, Option.map_some,
    Option.isNone_some, Bool.and_false, cond_false]

theorem clear_go (n : ℕ) : ∀ (out : List (Γ k1)) (s : List Bool) (r : Reg),
    out.length ≤ n → s.length ≤ n →
    ∃ t, t ≤ n + 1 ∧ Go (Turing.TM2.step (MM m main v0 k0 k1 ein eout x0)) t
      ⟨some (Sum.inr Lab.clear), (v0, r), joinS (st k1 out) [] s⟩
      ⟨none, (v0, R0), joinS (st k1 []) [] x0⟩ := by
  induction n with
  | zero =>
    intro out s r h1 h2
    have e1 : out = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp h1)
    have e2 : s = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp h2)
    subst e1
    subst e2
    exact ⟨1, le_refl _, go_one (cl_halt m main v0 k0 k1 ein eout x0 r)⟩
  | succ n ih =>
    intro out s r h1 h2
    rcases out with _ | ⟨g, t⟩
    · rcases s with _ | ⟨b, s⟩
      · exact ⟨1, by omega, go_one (cl_halt m main v0 k0 k1 ein eout x0 r)⟩
      · obtain ⟨k, hk, hg⟩ := ih [] s (none, some (some b)) (Nat.zero_le _)
          (Nat.le_of_succ_le_succ h2)
        exact ⟨k + 1, by omega, go_cons (cl_r m main v0 k0 k1 ein eout x0 r b s) hg⟩
    · rcases s with _ | ⟨b, s⟩
      · obtain ⟨k, hk, hg⟩ := ih t [] (some (eout g), none)
          (Nat.le_of_succ_le_succ h1) (Nat.zero_le _)
        exact ⟨k + 1, by omega, go_cons (cl_l m main v0 k0 k1 ein eout x0 r g t) hg⟩
      · obtain ⟨k, hk, hg⟩ := ih t s (some (eout g), some (some b))
          (Nat.le_of_succ_le_succ h1) (Nat.le_of_succ_le_succ h2)
        exact ⟨k + 1, by omega, go_cons (cl_lr m main v0 k0 k1 ein eout x0 r g t b s) hg⟩

theorem check_go (d : Bool → Γ k1) (hd : ∀ b, eout (d b) = b) (y x : List Bool) (r : Reg) :
    ∃ t, t ≤ y.length + x.length + 2 ∧
      Go (Turing.TM2.step (MM m main v0 k0 k1 ein eout x0)) t
      ⟨some (Sum.inr Lab.check), (v0, r), joinS (st k1 (y.map d)) [] x⟩
      ⟨none, (v0, R0), joinS (st k1 []) [] (if y = [true] then x else x0)⟩ := by
  rcases y with _ | ⟨b, _ | ⟨c, y⟩⟩
  · rw [if_neg (by simp)]
    obtain ⟨t, ht, hg⟩ := clear_go m main v0 k0 k1 ein eout x0 x.length [] x (none, none)
      (Nat.zero_le _) (le_refl _)
    refine ⟨t + 1, ?_, go_cons (ck_nil m main v0 k0 k1 ein eout x0 r x) hg⟩
    simp only [List.length_nil]
    omega
  · rcases b with _ | _
    · rw [if_neg (by simp)]
      obtain ⟨t, ht, hg⟩ := clear_go m main v0 k0 k1 ein eout x0 x.length [] x
        (some false, none) (Nat.zero_le _) (le_refl _)
      refine ⟨t + 1, ?_,
        go_cons (ck_false m main v0 k0 k1 ein eout x0 r x (d false) (hd false)) hg⟩
      simp only [List.length_cons, List.length_nil]
      omega
    · rw [if_pos rfl]
      refine ⟨1, ?_, go_one (ck_true m main v0 k0 k1 ein eout x0 r x (d true) (hd true))⟩
      omega
  · rw [if_neg (by simp)]
    obtain ⟨t, ht, hg⟩ := clear_go m main v0 k0 k1 ein eout x0 (y.length + x.length)
      (y.map d) x (some (eout (d b)), some none)
      (by rw [List.length_map]; omega) (by omega)
    refine ⟨t + 1, ?_,
      go_cons (ck_two m main v0 k0 k1 ein eout x0 r x (d b) (d c) (y.map d)) hg⟩
    simp only [List.length_cons]
    omega

theorem whole (d : Bool → Γ k1) (hd : ∀ b, eout (d b) = b) (u : List (Option Bool))
    (y : List Bool) (n : ℕ)
    (hV : Go (Turing.TM2.step m) n ⟨some main, v0, st k0 ((dec u).1.map ein)⟩
      ⟨none, v0, st k1 (y.map d)⟩) :
    ∃ t, t ≤ u.length + n + y.length + (dec u).2.length + 4 ∧
      Go (Turing.TM2.step (MM m main v0 k0 k1 ein eout x0)) t
      ⟨some (Sum.inr Lab.start), (v0, R0), joinS (st k0 []) u []⟩
      ⟨none, (v0, R0), joinS (st k1 []) [] (if y = [true] then (dec u).2 else x0)⟩ := by
  have h1 := go_one (start_step m main v0 k0 k1 ein eout x0 u)
  have h2 := read_go m main v0 k0 k1 ein eout x0 u (some false) none [none] []
  have h3 := sim m main v0 k0 k1 ein eout x0 [] (dec u).2 R0 n _ _ hV
  obtain ⟨t, ht, h4⟩ := check_go m main v0 k0 k1 ein eout x0 d hd y (dec u).2 R0
  have h12 := go_trans h1 h2
  have h123 := go_trans h12 h3
  have h := go_trans h123 h4
  exact ⟨_, by omega, h⟩

/-! Output length -/

def sz : Turing.TM2.Stmt Γ Λ σ → ℕ
  | Turing.TM2.Stmt.push _ _ q => sz q + 1
  | Turing.TM2.Stmt.peek _ _ q => sz q
  | Turing.TM2.Stmt.pop _ _ q => sz q
  | Turing.TM2.Stmt.load _ q => sz q
  | Turing.TM2.Stmt.branch _ q1 q2 => sz q1 + sz q2
  | Turing.TM2.Stmt.goto _ => 0
  | Turing.TM2.Stmt.halt => 0

theorem len_aux (k : K) (q : Turing.TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    ((Turing.TM2.stepAux q v S).stk k).length ≤ (S k).length + sz q := by
  induction q generalizing v S with
  | push k' f q ih =>
    have h1 := ih v (Function.update S k' (f v :: S k'))
    have h2 : (Function.update S k' (f v :: S k') k).length ≤ (S k).length + 1 := by
      by_cases h : k = k'
      · subst h
        simp
      · rw [Function.update_of_ne h]
        omega
    change ((Turing.TM2.stepAux q v (Function.update S k' (f v :: S k'))).stk k).length ≤
      (S k).length + (sz q + 1)
    omega
  | peek k' f q ih => exact ih (f v (S k').head?) S
  | pop k' f q ih =>
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    have h2 : (Function.update S k' (S k').tail k).length ≤ (S k).length := by
      by_cases h : k = k'
      · subst h
        simp
      · rw [Function.update_of_ne h]
    change ((Turing.TM2.stepAux q (f v (S k').head?)
      (Function.update S k' (S k').tail)).stk k).length ≤ (S k).length + sz q
    omega
  | load a q ih => exact ih (a v) S
  | branch p q1 q2 ih1 ih2 =>
    change ((cond (p v) (Turing.TM2.stepAux q1 v S)
      (Turing.TM2.stepAux q2 v S)).stk k).length ≤ (S k).length + (sz q1 + sz q2)
    have h1 := ih1 v S
    have h2 := ih2 v S
    cases p v with
    | false =>
      change ((Turing.TM2.stepAux q2 v S).stk k).length ≤ _
      omega
    | true =>
      change ((Turing.TM2.stepAux q1 v S).stk k).length ≤ _
      omega
  | goto l => exact Nat.le_add_right _ _
  | halt => exact Nat.le_add_right _ _

theorem go_len [Fintype Λ] (k : K) (n : ℕ) (c d : Turing.TM2.Cfg Γ Λ σ)
    (h : Go (Turing.TM2.step m) n c d) :
    (d.stk k).length ≤ (c.stk k).length + n * Finset.univ.sum (fun l => sz (m l)) := by
  induction n generalizing c with
  | zero =>
    have h' : c = d := h
    subst h'
    exact Nat.le_add_right _ _
  | succ n ih =>
    obtain ⟨e, he, hg⟩ := h
    rcases c with ⟨_ | l, v, S⟩
    · have h0 : (none : Option (Turing.TM2.Cfg Γ Λ σ)) = some e := he
      cases h0
    · have he' : Turing.TM2.stepAux (m l) v S = e := Option.some.inj he
      subst he'
      have h1 := ih _ hg
      have h2 := len_aux k (m l) v S
      have h3 : sz (m l) ≤ Finset.univ.sum (fun l => sz (m l)) :=
        Finset.single_le_sum (f := fun l => sz (m l)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ l)
      have h4 : (n + 1) * Finset.univ.sum (fun l => sz (m l)) =
          n * Finset.univ.sum (fun l => sz (m l)) +
            Finset.univ.sum (fun l => sz (m l)) := by ring
      change (d.stk k).length ≤ (S k).length + _
      linarith

end Machine

/-! Packaging -/

theorem init_eq (tm : Turing.FinTM2) (l : List (tm.Γ tm.k₀)) :
    Turing.initList tm l = (⟨some tm.main, tm.initialState,
      @st tm.K tm.kDecidableEq tm.Γ tm.k₀ l⟩ : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ) := by
  have h : (Turing.initList tm l).stk = @st tm.K tm.kDecidableEq tm.Γ tm.k₀ l := by
    funext k
    by_cases h : k = tm.k₀
    · subst h
      simp [Turing.initList, st]
    · simp [Turing.initList, st, h]
  exact congrArg (Turing.TM2.Cfg.mk (some tm.main) tm.initialState) h

theorem halt_eq (tm : Turing.FinTM2) (l : List (tm.Γ tm.k₁)) :
    Turing.haltList tm l = (⟨none, tm.initialState,
      @st tm.K tm.kDecidableEq tm.Γ tm.k₁ l⟩ : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ) := by
  have h : (Turing.haltList tm l).stk = @st tm.K tm.kDecidableEq tm.Γ tm.k₁ l := by
    funext k
    by_cases h : k = tm.k₁
    · subst h
      simp [Turing.haltList, st]
    · simp [Turing.haltList, st, h]
  exact congrArg (Turing.TM2.Cfg.mk none tm.initialState) h

def szT (tm : Turing.FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sum (fun l => sz (tm.m l))

theorem tm_len (tm : Turing.FinTM2) (n : ℕ) (l : List (tm.Γ tm.k₀))
    (l' : List (tm.Γ tm.k₁))
    (h : Go tm.step n (Turing.initList tm l) (Turing.haltList tm l')) :
    l'.length ≤ l.length + n * szT tm := by
  rw [init_eq, halt_eq] at h
  have h1 := @go_len tm.K tm.Λ tm.σ tm.kDecidableEq tm.Γ tm.m tm.ΛFin tm.k₁ n _ _ h
  have h2 : (@st tm.K tm.kDecidableEq tm.Γ tm.k₁ l' tm.k₁).length ≤
      (@st tm.K tm.kDecidableEq tm.Γ tm.k₀ l tm.k₁).length + n * szT tm := h1
  have h3 := @st_len tm.K tm.kDecidableEq tm.Γ tm.k₀ tm.k₁ l
  have h4 := @st_at tm.K tm.kDecidableEq tm.Γ tm.k₁ l'
  rw [h4] at h2
  exact le_trans h2 (Nat.add_le_add_right h3 _)

theorem go_congr (tm : Turing.FinTM2) (t : ℕ) (u u' : List (tm.Γ tm.k₀))
    (o o' : List (tm.Γ tm.k₁)) (hu : u = u') (ho : o = o')
    (h : Go tm.step t (Turing.initList tm u') (Turing.haltList tm o')) :
    Go tm.step t (Turing.initList tm u) (Turing.haltList tm o) := by
  subst hu
  subst ho
  exact h

def HM (tm : Turing.FinTM2) (ein : Option Bool → tm.Γ tm.k₀) (eout : tm.Γ tm.k₁ → Bool)
    (x0 : List Bool) : Turing.FinTM2 :=
  letI := tm.kDecidableEq
  letI := tm.kFin
  letI := tm.ΛFin
  letI := tm.σFin
  { K := tm.K ⊕ Bool
    k₀ := Sum.inr false
    k₁ := Sum.inr true
    Γ := Gam tm.Γ
    Λ := tm.Λ ⊕ Lab
    main := Sum.inr Lab.start
    σ := tm.σ × Reg
    initialState := (tm.initialState, R0)
    Γk₀Fin := (inferInstance : Fintype (Option Bool))
    m := MM tm.m tm.main tm.initialState tm.k₀ tm.k₁ ein eout x0 }

theorem run_tm (tm : Turing.FinTM2) (ein : Option Bool → tm.Γ tm.k₀)
    (eout : tm.Γ tm.k₁ → Bool) (d : Bool → tm.Γ tm.k₁) (hd : ∀ b, eout (d b) = b)
    (x0 : List Bool) (u : List (Option Bool)) (y : List Bool) (n : ℕ)
    (hV : Go tm.step n (Turing.initList tm ((dec u).1.map ein))
      (Turing.haltList tm (y.map d))) :
    ∃ t, t ≤ u.length + n + y.length + (dec u).2.length + 4 ∧
      Go (HM tm ein eout x0).step t (Turing.initList (HM tm ein eout x0) u)
        (Turing.haltList (HM tm ein eout x0) (if y = [true] then (dec u).2 else x0)) := by
  rw [init_eq, halt_eq] at hV
  obtain ⟨t, ht, hg⟩ := @whole tm.K tm.Λ tm.σ tm.kDecidableEq tm.Γ tm.m tm.main
    tm.initialState tm.k₀ tm.k₁ ein eout x0 d hd u y n hV
  refine ⟨t, ht, ?_⟩
  have hi := (init_eq (HM tm ein eout x0) u).trans
    (congrArg (Turing.TM2.Cfg.mk (some (HM tm ein eout x0).main)
      (HM tm ein eout x0).initialState)
      (@st_in tm.K tm.kDecidableEq tm.Γ tm.k₀ u))
  have hh := (halt_eq (HM tm ein eout x0) (if y = [true] then (dec u).2 else x0)).trans
    (congrArg (Turing.TM2.Cfg.mk none (HM tm ein eout x0).initialState)
      (@st_sv tm.K tm.kDecidableEq tm.Γ tm.k₁ (if y = [true] then (dec u).2 else x0)))
  rw [hi, hh]
  exact hg

theorem poly_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add, Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial n c =>
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h n)

theorem poly_h {V : List (List Bool) → List Bool} (hV0 : PolyTime V) (x0 : List Bool) :
    PolyTime (hfun V x0) := by
  obtain ⟨hV⟩ := hV0
  have hd : ∀ b, hV.outputAlphabet (hV.outputAlphabet.invFun b) = b :=
    fun b => hV.outputAlphabet.apply_symm_apply b
  have key : ∀ l : List (List Bool), ∃ t,
      t ≤ (Polynomial.C 3 * Polynomial.X + Polynomial.C 6 +
        Polynomial.C (1 + szT hV.tm) *
          (hV.time.comp (Polynomial.X + Polynomial.C 2))).eval (encodeTuple l).length ∧
      Go (HM hV.tm hV.inputAlphabet.invFun hV.outputAlphabet x0).step t
        (Turing.initList (HM hV.tm hV.inputAlphabet.invFun hV.outputAlphabet x0)
          (List.map (Equiv.refl (Option Bool)).invFun (encodeTuple l)))
        (Turing.haltList (HM hV.tm hV.inputAlphabet.invFun hV.outputAlphabet x0)
          (List.map (Equiv.refl Bool).invFun (hfun V x0 l))) := by
    intro l
    have hw := wOf_eq (encodeTuple l)
    have hs := sc_len (encodeTuple l) (some false) [none] []
    have hs1 : (dec (encodeTuple l)).1.length ≤ (encodeTuple l).length + 2 := by
      have h := hs.1
      simp only [List.length_cons, List.length_nil] at h
      unfold dec
      omega
    have hs2 : (dec (encodeTuple l)).2.length ≤ (encodeTuple l).length := by
      have h := hs.2
      simp only [List.length_nil] at h
      unfold dec
      omega
    have hgo : ∃ n, n ≤ hV.time.eval
          (encodeTuple [(dec (encodeTuple l)).2, wOf (encodeTuple l)]).length ∧
        Go hV.tm.step n (Turing.initList hV.tm (List.map hV.inputAlphabet.invFun
          (encodeTuple [(dec (encodeTuple l)).2, wOf (encodeTuple l)])))
        (Turing.haltList hV.tm (List.map hV.outputAlphabet.invFun
          (V [(dec (encodeTuple l)).2, wOf (encodeTuple l)]))) := by
      have e := hV.outputsFun [(dec (encodeTuple l)).2, wOf (encodeTuple l)]
      exact ⟨e.steps, e.steps_le_m, go_of_iter _ _ _ _ e.evals_in_steps⟩
    rw [← hw] at hgo
    obtain ⟨n, hn, hg⟩ := hgo
    have hlen := tm_len hV.tm n _ _ hg
    rw [List.length_map, List.length_map] at hlen
    obtain ⟨t, ht, hrun⟩ := run_tm hV.tm hV.inputAlphabet.invFun hV.outputAlphabet
      hV.outputAlphabet.invFun hd x0 (encodeTuple l) _ n hg
    refine ⟨t, ?_, ?_⟩
    · have hn2 : n ≤ hV.time.eval ((encodeTuple l).length + 2) :=
        le_trans hn (poly_mono hV.time hs1)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_comp]
      have h5 : (1 + szT hV.tm) * n ≤
          (1 + szT hV.tm) * hV.time.eval ((encodeTuple l).length + 2) :=
        Nat.mul_le_mul_left _ hn2
      have h6 : (1 + szT hV.tm) * n = n + n * szT hV.tm := by ring
      linarith
    · have hm : List.map (Equiv.refl (Option Bool)).invFun (encodeTuple l) =
          encodeTuple l := List.map_id _
      have hm' : List.map (Equiv.refl Bool).invFun (hfun V x0 l) = hfun V x0 l :=
        List.map_id _
      exact go_congr (HM hV.tm hV.inputAlphabet.invFun hV.outputAlphabet x0) t
        _ _ _ _ hm hm' hrun
  exact ⟨{ tm := HM hV.tm hV.inputAlphabet.invFun hV.outputAlphabet x0
           inputAlphabet := Equiv.refl (Option Bool)
           outputAlphabet := Equiv.refl Bool
           time := Polynomial.C 3 * Polynomial.X + Polynomial.C 6 +
             Polynomial.C (1 + szT hV.tm) *
               (hV.time.comp (Polynomial.X + Polynomial.C 2))
           outputsFun := fun l =>
             ⟨⟨(key l).choose, iter_of_go _ _ _ _ (key l).choose_spec.2⟩,
               (key l).choose_spec.1⟩ }⟩

theorem exists_ps (L : Set (List Bool)) (h : InNP L) : ∃ f, IsProofSystem L f := by
  obtain ⟨V, p, hV, hL⟩ := h
  by_cases hne : L.Nonempty
  · obtain ⟨x0, hx0⟩ := hne
    refine ⟨fun z => hfun V x0 [z], ⟨hfun V x0, poly_h hV x0, fun _ => rfl⟩,
      Polynomial.C 2 * p + Polynomial.C 2 + Polynomial.X, ?_⟩
    intro y
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    constructor
    · intro hy
      obtain ⟨w, hw, hacc⟩ := (hL y).1 hy
      refine ⟨dbl w.reverse ++ false :: y.reverse, ?_, hfun_full V x0 y w hacc⟩
      rw [List.length_append, List.length_cons, dbl_len, List.length_reverse,
        List.length_reverse]
      omega
    · rintro ⟨z, hz, hf⟩
      have hb := wOf_len (encodeTuple [z])
      rw [nb_enc] at hb
      unfold hfun at hf
      by_cases hacc : V [(dec (encodeTuple [z])).2, wOf (encodeTuple [z])] = [true]
      · rw [if_pos hacc] at hf
        rw [hf] at hacc hb
        exact (hL y).2 ⟨wOf (encodeTuple [z]), by omega, hacc⟩
      · rw [if_neg hacc] at hf
        rw [← hf]
        exact hx0
  · refine ⟨fun z => hfun V [] [z], ⟨hfun V [], poly_h hV [], fun _ => rfl⟩, 0, ?_⟩
    intro y
    constructor
    · intro hy
      exact absurd ⟨y, hy⟩ hne
    · rintro ⟨z, hz, _⟩
      rw [Polynomial.eval_zero] at hz
      exact absurd hz (Nat.not_lt_zero _)

theorem main : Hypothesis → Result := by
  rintro ⟨⟨L, S, m, hNP, hS, hard⟩, hno⟩
  refine ⟨L, S, m, hS, hard, exists_ps L hNP, ?_⟩
  intro f hf
  by_contra hcon
  apply hno
  refine ⟨f, hf.1, ?_⟩
  intro A q hA c
  by_contra hN
  apply hcon
  refine ⟨A, q, c, hA, ?_⟩
  intro N
  by_contra hnone
  apply hN
  refine ⟨N, ?_⟩
  intro n hn h1
  exact not_le.mp (fun hge => hnone ⟨n, hn, h1, hge⟩)
