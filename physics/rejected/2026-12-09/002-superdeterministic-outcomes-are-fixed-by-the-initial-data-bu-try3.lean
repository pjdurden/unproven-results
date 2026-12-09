-- @@ Hyp
open MeasureTheory

/-- `(sgn x)` is the numerical value `±1` of an outcome. -/
def sgn : Bool → ℝ
  | true => 1
  | false => -1

/-- Spectral projection `(1 + x O)/2` of a `±1`-valued observable `O`. -/
def proj {d : ℕ} (O : Matrix (Fin d) (Fin d) ℂ) (x : Bool) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun k l => ((if k = l then 1 else 0) + (sgn x : ℂ) * O k l) / 2

/-- `⟨ψ, (P ⊗ Q) ψ⟩`. -/
def bornNum {m n : ℕ} (ψ : Fin m → Fin n → ℂ) (P : Matrix (Fin m) (Fin m) ℂ)
    (Q : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ k, ∑ l, ∑ k', ∑ l', star (ψ k l) * P k k' * Q l l' * ψ k' l'

/-- Born probability `⟨ψ, (P ⊗ Q) ψ⟩ / ⟨ψ, ψ⟩`. -/
def born {m n : ℕ} (ψ : Fin m → Fin n → ℂ) (P : Matrix (Fin m) (Fin m) ℂ)
    (Q : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (bornNum ψ P Q).re / ∑ k, ∑ l, Complex.normSq (ψ k l)

/-- A bipartite Bell test taking place in an ensemble `(Ω, μ)` of histories: its quantum
description, the hidden variable of the measured system, the settings, and the outcomes.
The hidden variable is coded by a real number; every standard Borel space admits such a
code, so this is no restriction on its complexity. -/
structure BellTest (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) : Type where
  /-- numbers of available settings; each side has a genuine choice -/
  mA : ℕ
  mB : ℕ
  two_le_mA : 2 ≤ mA
  two_le_mB : 2 ≤ mB
  /-- quantum description: state vector (up to scale) and `±1`-valued observables -/
  dA : ℕ
  dB : ℕ
  ψ : Fin dA → Fin dB → ℂ
  ψ_ne : ψ ≠ 0
  OA : Fin mA → Matrix (Fin dA) (Fin dA) ℂ
  OB : Fin mB → Matrix (Fin dB) (Fin dB) ℂ
  OA_herm : ∀ i, (OA i).IsHermitian
  OB_herm : ∀ j, (OB j).IsHermitian
  OA_sq : ∀ i, OA i * OA i = 1
  OB_sq : ∀ j, OB j * OB j = 1
  /-- hidden variable of the measured system -/
  lam : Ω → ℝ
  lam_meas : Measurable lam
  /-- settings actually chosen -/
  a : Ω → Fin mA
  b : Ω → Fin mB
  a_meas : Measurable a
  b_meas : Measurable b
  /-- outcomes actually obtained -/
  A : Ω → Bool
  B : Ω → Bool
  A_meas : Measurable A
  B_meas : Measurable B
  /-- every pair of settings does occur -/
  settings_pos : ∀ i j, μ {ω | a ω = i ∧ b ω = j} ≠ 0

/-- An ensemble of histories with initial data, and the Bell tests taking place in it.
Histories and initial data are coded by real numbers (as any standard Borel space can be),
and the tests are indexed by a set of natural numbers.
Nothing about determinism, locality, quantum statistics or setting dependence is assumed. -/
structure World : Type where
  /-- the ensemble of histories -/
  μ : Measure ℝ
  prob : IsProbabilityMeasure μ
  /-- initial data of the universe, in the past of all the tests -/
  init : ℝ → ℝ
  init_meas : Measurable init
  /-- the Bell tests that take place -/
  Exp : Set ℕ
  test : Exp → BellTest ℝ μ

section Defs
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Actual statistics `P(x, y | i, j)`. -/
def obs (T : BellTest Ω μ) (i : Fin T.mA) (j : Fin T.mB) (x y : Bool) : ℝ :=
  μ.real {ω | T.A ω = x ∧ T.B ω = y ∧ T.a ω = i ∧ T.b ω = j} /
    μ.real {ω | T.a ω = i ∧ T.b ω = j}

/-- Actual correlation `E(i, j)`. -/
def corr (T : BellTest Ω μ) (i : Fin T.mA) (j : Fin T.mB) : ℝ :=
  ∑ x : Bool, ∑ y : Bool, sgn x * sgn y * obs T i j x y

/-- Each outcome is a function of the local setting and the hidden variable only. -/
def LocalDeterministic (T : BellTest Ω μ) : Prop :=
  (∃ F : Fin T.mA × ℝ → Bool, Measurable F ∧ ∀ᵐ ω ∂μ, T.A ω = F (T.a ω, T.lam ω)) ∧
  (∃ G : Fin T.mB × ℝ → Bool, Measurable G ∧ ∀ᵐ ω ∂μ, T.B ω = G (T.b ω, T.lam ω))

/-- The settings and the hidden variable are fixed by given initial data. -/
def FixedByInitialData {I : Type} [MeasurableSpace I] (init : Ω → I)
    (T : BellTest Ω μ) : Prop :=
  (∃ s : I → Fin T.mA × Fin T.mB, Measurable s ∧ ∀ᵐ ω ∂μ, (T.a ω, T.b ω) = s (init ω)) ∧
  (∃ h : I → ℝ, Measurable h ∧ ∀ᵐ ω ∂μ, T.lam ω = h (init ω))

/-- The actual statistics are those of quantum mechanics. -/
def QuantumStatistics (T : BellTest Ω μ) : Prop :=
  ∀ i j x y, obs T i j x y = born T.ψ (proj (T.OA i) x) (proj (T.OB j) y)

/-- Statistical (measurement) independence of the hidden variable and the settings. -/
def SettingIndependent (T : BellTest Ω μ) : Prop :=
  ∀ s : Set ℝ, MeasurableSet s → ∀ (i : Fin T.mA) (j : Fin T.mB),
    μ.real {ω | T.lam ω ∈ s ∧ T.a ω = i ∧ T.b ω = j} =
      μ.real {ω | T.lam ω ∈ s} * μ.real {ω | T.a ω = i ∧ T.b ω = j}

/-- Violation of the CHSH inequality by the actual statistics. -/
def BellViolation (T : BellTest Ω μ) : Prop :=
  ∃ (i i' : Fin T.mA) (j j' : Fin T.mB),
    2 < |corr T i j + corr T i j' + corr T i' j - corr T i' j'|

end Defs

/-- Superdeterminism: in every Bell test the outcomes come from local deterministic hidden
variables, initial data fix settings and hidden variables, quantum statistics are reproduced,
and the settings are never independent of the hidden variables; and Bell violations occur. -/
def Hypothesis (w : World) : Prop :=
  (∀ e : w.Exp, LocalDeterministic (w.test e) ∧ FixedByInitialData w.init (w.test e) ∧
    QuantumStatistics (w.test e) ∧ ¬ SettingIndependent (w.test e)) ∧
  ∃ e : w.Exp, BellViolation (w.test e)

/-! ### Models -/

abbrev Om : Type := Fin 2 × Fin 2 × Bool × Bool

def wtN : Om → ℕ
  | (i, j, x, y) =>
    if i = 0 then (if x = y then 8 else 2)
    else if j = 0 then (if x = y then 9 else 1)
    else (if x = y then 1 else 9)

def N (p : Om → Prop) [DecidablePred p] : ℕ := ∑ ω : Om, if p ω then wtN ω else 0

def mu : Measure Om := (80 : ENNReal)⁻¹ • ∑ ω : Om, (wtN ω : ENNReal) • Measure.dirac ω

theorem mu_apply (p : Om → Prop) [DecidablePred p] :
    mu {ω | p ω} = (80 : ENNReal)⁻¹ * ((N p : ℕ) : ENNReal) := by
  unfold mu N
  rw [Measure.smul_apply, smul_eq_mul, Nat.cast_sum]
  congr 1
  first
    | rw [Measure.finset_sum_apply]
    | rw [Measure.finsetSum_apply]
    | simp only [Measure.coe_finset_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Measure.smul_apply,
    Measure.dirac_apply' _ (MeasurableSet.of_discrete : MeasurableSet {ω : Om | p ω})]
  by_cases h : p ω <;> simp [h, Set.indicator]

theorem muR (p : Om → Prop) [DecidablePred p] :
    mu.real {ω | p ω} = ((N p : ℕ) : ℝ) / 80 := by
  show (mu {ω | p ω}).toReal = ((N p : ℕ) : ℝ) / 80
  have h80 : (80 : ENNReal).toReal = 80 := by simp
  rw [mu_apply, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, h80,
    div_eq_inv_mul]

theorem countU : N (fun _ => True) = 80 := by decide +kernel

theorem countJ : ∀ (i j : Fin 2) (x y : Bool),
    N (fun ω => ω.2.2.1 = x ∧ ω.2.2.2 = y ∧ ω.1 = i ∧ ω.2.1 = j) = wtN (i, j, x, y) := by
  decide +kernel

theorem countM : ∀ (i j : Fin 2), N (fun ω => ω.1 = i ∧ ω.2.1 = j) = 20 := by
  decide +kernel

theorem countT : N (fun ω => ω.2.2.1 = true ∧ ω.2.2.2 = true) = 26 := by
  decide +kernel

theorem mu_prob : IsProbabilityMeasure mu := by
  constructor
  show mu {ω : Om | True} = 1
  refine (mu_apply (fun _ => True)).trans ?_
  rw [countU, Nat.cast_ofNat]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

theorem mu_univ_real : mu.real (Set.univ : Set Om) = 1 := by
  show (mu (Set.univ : Set Om)).toReal = 1
  rw [mu_prob.measure_univ]
  simp

theorem joint (i j : Fin 2) (x y : Bool) :
    mu.real {ω : Om | ω.2.2.1 = x ∧ ω.2.2.2 = y ∧ ω.1 = i ∧ ω.2.1 = j} =
      (wtN (i, j, x, y) : ℝ) / 80 := by
  refine (muR (fun ω => ω.2.2.1 = x ∧ ω.2.2.2 = y ∧ ω.1 = i ∧ ω.2.1 = j)).trans ?_
  rw [countJ]

theorem marg (i j : Fin 2) :
    mu.real {ω : Om | ω.1 = i ∧ ω.2.1 = j} = 20 / 80 := by
  refine (muR (fun ω => ω.1 = i ∧ ω.2.1 = j)).trans ?_
  rw [countM]
  norm_num

theorem margT :
    mu.real {ω : Om | ω.2.2.1 = true ∧ ω.2.2.2 = true} = 26 / 80 := by
  refine (muR (fun ω => ω.2.2.1 = true ∧ ω.2.2.2 = true)).trans ?_
  rw [countT]
  norm_num

theorem marg_ne (i j : Fin 2) : mu {ω : Om | ω.1 = i ∧ ω.2.1 = j} ≠ 0 := by
  intro h
  have h1 : (mu {ω : Om | ω.1 = i ∧ ω.2.1 = j}).toReal = 20 / 80 := marg i j
  rw [h] at h1
  norm_num at h1

/-! Transfer of the finite model to `ℝ`. -/

def encR (ω : Om) : ℝ := ((Encodable.encode ω : ℕ) : ℝ)

def decN (n : ℕ) : Om := (Encodable.decode (α := Om) n).getD (0, 0, true, true)

def decR (r : ℝ) : Om := decN ⌊r⌋₊

theorem dec_enc (ω : Om) : decR (encR ω) = ω := by
  unfold decR encR decN
  rw [Nat.floor_natCast, Encodable.encodek]
  rfl

theorem enc_meas : Measurable encR := Measurable.of_discrete

theorem dec_meas : Measurable decR :=
  (Measurable.of_discrete : Measurable decN).comp Nat.measurable_floor

def nu : Measure ℝ := mu.map encR

theorem nu_set (p : Om → Prop) : nu {r : ℝ | p (decR r)} = mu {ω | p ω} := by
  have hm : MeasurableSet {r : ℝ | p (decR r)} :=
    dec_meas (MeasurableSet.of_discrete : MeasurableSet {ω : Om | p ω})
  have h : encR ⁻¹' {r : ℝ | p (decR r)} = {ω | p ω} := by
    ext ω
    show p (decR (encR ω)) ↔ p ω
    rw [dec_enc]
  unfold nu
  rw [Measure.map_apply enc_meas hm, h]

theorem nuR (p : Om → Prop) : nu.real {r : ℝ | p (decR r)} = mu.real {ω | p ω} := by
  show (nu {r : ℝ | p (decR r)}).toReal = (mu {ω | p ω}).toReal
  rw [nu_set]

theorem nu_prob : IsProbabilityMeasure nu := by
  constructor
  show nu {r : ℝ | True} = 1
  exact (nu_set (fun _ => True)).trans mu_prob.measure_univ

theorem nu_univ_real : nu.real (Set.univ : Set ℝ) = 1 := by
  show (nu (Set.univ : Set ℝ)).toReal = 1
  rw [nu_prob.measure_univ]
  simp

theorem nuJoint (i j : Fin 2) (x y : Bool) :
    nu.real {r : ℝ | (decR r).2.2.1 = x ∧ (decR r).2.2.2 = y ∧ (decR r).1 = i ∧
      (decR r).2.1 = j} = (wtN (i, j, x, y) : ℝ) / 80 :=
  (nuR (fun ω => ω.2.2.1 = x ∧ ω.2.2.2 = y ∧ ω.1 = i ∧ ω.2.1 = j)).trans (joint i j x y)

theorem nuMarg (i j : Fin 2) :
    nu.real {r : ℝ | (decR r).1 = i ∧ (decR r).2.1 = j} = 20 / 80 :=
  (nuR (fun ω => ω.1 = i ∧ ω.2.1 = j)).trans (marg i j)

theorem nuT :
    nu.real {r : ℝ | (decR r).2.2.1 = true ∧ (decR r).2.2.2 = true} = 26 / 80 :=
  (nuR (fun ω => ω.2.2.1 = true ∧ ω.2.2.2 = true)).trans margT

theorem nu_ne (i j : Fin 2) : nu {r : ℝ | (decR r).1 = i ∧ (decR r).2.1 = j} ≠ 0 := by
  intro h
  exact marg_ne i j ((nu_set (fun ω => ω.1 = i ∧ ω.2.1 = j)).symm.trans h)

def tag (ω : Om) : ℝ := encR (0, 0, ω.2.2)

theorem tag_x (ω : Om) : (decR (tag ω)).2.2 = ω.2.2 := by
  unfold tag
  rw [dec_enc]

theorem tag_fst (r : ℝ) : (decR (tag (decR r))).2.2.1 = (decR r).2.2.1 := by
  rw [tag_x]

theorem tag_snd (r : ℝ) : (decR (tag (decR r))).2.2.2 = (decR r).2.2.2 := by
  rw [tag_x]

def psi : Fin 2 → Fin 2 → ℂ := fun k l => if k = l then 1 else 0

def oA (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if i = 0 then !![1, 0; 0, -1] else !![0, 1; 1, 0]

def oB (j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if j = 0 then !![3/5, 4/5; 4/5, -(3/5)] else !![3/5, -(4/5); -(4/5), -(3/5)]

theorem two_cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

theorem psi_ne : psi ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun h 0) 0
  simp [psi] at h1

theorem oA_herm (i : Fin 2) : (oA i).IsHermitian := by
  refine Matrix.IsHermitian.ext fun k l => ?_
  rcases two_cases i with rfl | rfl <;> rcases two_cases k with rfl | rfl <;>
    rcases two_cases l with rfl | rfl <;> norm_num [oA]

theorem oB_herm (i : Fin 2) : (oB i).IsHermitian := by
  refine Matrix.IsHermitian.ext fun k l => ?_
  rcases two_cases i with rfl | rfl <;> rcases two_cases k with rfl | rfl <;>
    rcases two_cases l with rfl | rfl <;> norm_num [oB]

theorem oA_sq (i : Fin 2) : oA i * oA i = 1 := by
  ext k l
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  rcases two_cases i with rfl | rfl <;> rcases two_cases k with rfl | rfl <;>
    rcases two_cases l with rfl | rfl <;> norm_num [oA]

theorem oB_sq (i : Fin 2) : oB i * oB i = 1 := by
  ext k l
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  rcases two_cases i with rfl | rfl <;> rcases two_cases k with rfl | rfl <;>
    rcases two_cases l with rfl | rfl <;> norm_num [oB]

set_option maxHeartbeats 2000000 in
theorem bornNum_eq (i j : Fin 2) (x y : Bool) :
    bornNum psi (proj (oA i) x) (proj (oB j) y) =
      (((wtN (i, j, x, y) : ℝ) / 10 : ℝ) : ℂ) := by
  rcases two_cases i with rfl | rfl <;> rcases two_cases j with rfl | rfl <;>
    cases x <;> cases y <;>
    norm_num [bornNum, proj, psi, oA, oB, sgn, wtN, Fin.sum_univ_two]

theorem born_eq (i j : Fin 2) (x y : Bool) :
    born psi (proj (oA i) x) (proj (oB j) y) = (wtN (i, j, x, y) : ℝ) / 20 := by
  have h2 : (∑ k, ∑ l, Complex.normSq (psi k l)) = 2 := by
    norm_num [psi, Fin.sum_univ_two]
  unfold born
  rw [bornNum_eq, Complex.ofReal_re, h2]
  ring

def mkTest (t : Om → ℝ) : BellTest ℝ nu where
  mA := 2
  mB := 2
  two_le_mA := le_refl 2
  two_le_mB := le_refl 2
  dA := 2
  dB := 2
  ψ := psi
  ψ_ne := psi_ne
  OA := oA
  OB := oB
  OA_herm := oA_herm
  OB_herm := oB_herm
  OA_sq := oA_sq
  OB_sq := oB_sq
  lam := fun r => t (decR r)
  lam_meas := (Measurable.of_discrete : Measurable t).comp dec_meas
  a := fun r => (decR r).1
  b := fun r => (decR r).2.1
  a_meas := (Measurable.of_discrete : Measurable (fun ω : Om => ω.1)).comp dec_meas
  b_meas := (Measurable.of_discrete : Measurable (fun ω : Om => ω.2.1)).comp dec_meas
  A := fun r => (decR r).2.2.1
  B := fun r => (decR r).2.2.2
  A_meas := (Measurable.of_discrete : Measurable (fun ω : Om => ω.2.2.1)).comp dec_meas
  B_meas := (Measurable.of_discrete : Measurable (fun ω : Om => ω.2.2.2)).comp dec_meas
  settings_pos := nu_ne

def mkWorld (t : Om → ℝ) : World where
  μ := nu
  prob := nu_prob
  init := fun r => r
  init_meas := measurable_id
  Exp := Set.univ
  test := fun _ => mkTest t

def e0 : (Set.univ : Set ℕ) := ⟨0, Set.mem_univ 0⟩

abbrev test1 : BellTest ℝ nu := mkTest tag

theorem obs_eq (i j : Fin 2) (x y : Bool) :
    obs test1 i j x y = (wtN (i, j, x, y) : ℝ) / 20 := by
  show nu.real {r : ℝ | (decR r).2.2.1 = x ∧ (decR r).2.2.2 = y ∧ (decR r).1 = i ∧
      (decR r).2.1 = j} /
    nu.real {r : ℝ | (decR r).1 = i ∧ (decR r).2.1 = j} = _
  rw [nuJoint, nuMarg]
  ring

theorem corr_eq (i j : Fin 2) :
    corr test1 i j = ∑ x : Bool, ∑ y : Bool, sgn x * sgn y * ((wtN (i, j, x, y) : ℝ) / 20) := by
  unfold corr
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    congrArg (fun t => sgn x * sgn y * t) (obs_eq i j x y)

theorem measF : Measurable (fun p : Fin 2 × ℝ => (decR p.2).2.2.1) :=
  (Measurable.of_discrete : Measurable (fun ω : Om => ω.2.2.1)).comp
    (dec_meas.comp measurable_snd)

theorem measG : Measurable (fun p : Fin 2 × ℝ => (decR p.2).2.2.2) :=
  (Measurable.of_discrete : Measurable (fun ω : Om => ω.2.2.2)).comp
    (dec_meas.comp measurable_snd)

theorem measS : Measurable (fun r : ℝ => ((decR r).1, (decR r).2.1)) :=
  (Measurable.of_discrete : Measurable (fun ω : Om => (ω.1, ω.2.1))).comp dec_meas

theorem measL : Measurable (fun r : ℝ => tag (decR r)) :=
  (Measurable.of_discrete : Measurable tag).comp dec_meas

theorem test1_local : LocalDeterministic test1 :=
  ⟨⟨fun p => (decR p.2).2.2.1, measF,
      Filter.Eventually.of_forall fun r => (tag_fst r).symm⟩,
   ⟨fun p => (decR p.2).2.2.2, measG,
      Filter.Eventually.of_forall fun r => (tag_snd r).symm⟩⟩

theorem test1_init : FixedByInitialData (fun r : ℝ => r) test1 :=
  ⟨⟨fun r => ((decR r).1, (decR r).2.1), measS,
      Filter.Eventually.of_forall fun _ => rfl⟩,
   ⟨fun r => tag (decR r), measL,
      Filter.Eventually.of_forall fun _ => rfl⟩⟩

theorem test1_quantum : QuantumStatistics test1 := fun i j x y =>
  (obs_eq i j x y).trans (born_eq i j x y).symm

theorem test1_dep : ¬ SettingIndependent test1 := by
  intro h
  have ms : MeasurableSet {v : ℝ | (decR v).2.2.1 = true ∧ (decR v).2.2.2 = true} :=
    dec_meas (MeasurableSet.of_discrete :
      MeasurableSet {ω : Om | ω.2.2.1 = true ∧ ω.2.2.2 = true})
  have h1 : nu.real {r : ℝ | ((decR (tag (decR r))).2.2.1 = true ∧
        (decR (tag (decR r))).2.2.2 = true) ∧ (decR r).1 = 0 ∧ (decR r).2.1 = 0} =
      nu.real {r : ℝ | (decR (tag (decR r))).2.2.1 = true ∧
        (decR (tag (decR r))).2.2.2 = true} *
        nu.real {r : ℝ | (decR r).1 = 0 ∧ (decR r).2.1 = 0} :=
    h {v : ℝ | (decR v).2.2.1 = true ∧ (decR v).2.2.2 = true} ms (0 : Fin 2) (0 : Fin 2)
  simp only [tag_fst, tag_snd, and_assoc] at h1
  rw [nuJoint, nuT, nuMarg] at h1
  norm_num [wtN] at h1

theorem test1_bell : BellViolation test1 := by
  refine ⟨(0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), ?_⟩
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  have h00 := corr_eq 0 0
  have h01 := corr_eq 0 1
  have h10 := corr_eq 1 0
  have h11 := corr_eq 1 1
  have k : (2 : ℝ) < corr test1 (0 : Fin 2) (0 : Fin 2) + corr test1 (0 : Fin 2) (1 : Fin 2) +
      corr test1 (1 : Fin 2) (0 : Fin 2) - corr test1 (1 : Fin 2) (1 : Fin 2) := by
    rw [h00, h01, h10, h11]
    norm_num [Fintype.sum_bool, sgn, wtN]
  exact k

theorem sat : ∃ w, Hypothesis w :=
  ⟨mkWorld tag,
    fun _ => ⟨test1_local, test1_init, test1_quantum, test1_dep⟩, ⟨e0, test1_bell⟩⟩

theorem const_indep (s : Set ℝ) (i j : Fin 2) :
    nu.real {r : ℝ | (0 : ℝ) ∈ s ∧ (decR r).1 = i ∧ (decR r).2.1 = j} =
      nu.real {r : ℝ | (0 : ℝ) ∈ s} *
        nu.real {r : ℝ | (decR r).1 = i ∧ (decR r).2.1 = j} := by
  by_cases hs : (0 : ℝ) ∈ s
  · have e1 : {r : ℝ | (0 : ℝ) ∈ s ∧ (decR r).1 = i ∧ (decR r).2.1 = j} =
        {r : ℝ | (decR r).1 = i ∧ (decR r).2.1 = j} :=
      Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩
    have e2 : {r : ℝ | (0 : ℝ) ∈ s} = Set.univ :=
      Set.ext fun _ => ⟨fun _ => trivial, fun _ => hs⟩
    rw [e1, e2, nu_univ_real, one_mul]
  · have e1 : {r : ℝ | (0 : ℝ) ∈ s ∧ (decR r).1 = i ∧ (decR r).2.1 = j} = ∅ :=
      Set.ext fun _ => ⟨fun h => (hs h.1).elim, fun h => h.elim⟩
    have e2 : {r : ℝ | (0 : ℝ) ∈ s} = ∅ :=
      Set.ext fun _ => ⟨fun h => (hs h).elim, fun h => h.elim⟩
    rw [e1, e2]
    simp

theorem notAlways : ∃ w, ¬ Hypothesis w :=
  ⟨mkWorld (fun _ => 0),
    fun h => (h.1 e0).2.2.2 (fun s _ i j => const_indep s i j)⟩

-- @@ Stmt
open MeasureTheory

/-- The outcome pair of test `e` is almost surely a measurable function of the initial data. -/
def OutcomesFromInit (w : World) (e : w.Exp) : Prop :=
  ∃ Φ : ℝ → Bool × Bool, Measurable Φ ∧
    ∀ᵐ r ∂w.μ, ((w.test e).A r, (w.test e).B r) = Φ (w.init r)

/-- The outcome pair is almost surely a function of the setting pair alone. -/
def OutcomesFromSettings {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (T : BellTest Ω μ) : Prop :=
  ∃ f : Fin T.mA × Fin T.mB → Bool × Bool, ∀ᵐ ω ∂μ, (T.A ω, T.B ω) = f (T.a ω, T.b ω)

/-- The hidden variable is almost surely a function of the setting pair alone. -/
def LamFromSettings {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (T : BellTest Ω μ) : Prop :=
  ∃ g : Fin T.mA × Fin T.mB → ℝ, ∀ᵐ ω ∂μ, T.lam ω = g (T.a ω, T.b ω)

/-- Every test's outcomes are predictable from the initial data, while in some test neither the
outcomes nor the hidden variable are determined by the settings. -/
def Result (w : World) : Prop :=
  (∀ e : w.Exp, OutcomesFromInit w e) ∧
    ∃ e : w.Exp, ¬ OutcomesFromSettings (w.test e) ∧ ¬ LamFromSettings (w.test e)

-- @@ Proof
open MeasureTheory

theorem proj_add {d : ℕ} (O : Matrix (Fin d) (Fin d) ℂ) :
    proj O true + proj O false = 1 := by
  ext k l
  simp only [Matrix.add_apply, proj, Matrix.of_apply, Matrix.one_apply, sgn,
    Complex.ofReal_one, Complex.ofReal_neg]
  split_ifs <;> ring

theorem bornNum_add {m n : ℕ} (ψ : Fin m → Fin n → ℂ) (P : Matrix (Fin m) (Fin m) ℂ)
    (Q1 Q2 : Matrix (Fin n) (Fin n) ℂ) :
    bornNum ψ P Q1 + bornNum ψ P Q2 = bornNum ψ P (Q1 + Q2) := by
  unfold bornNum
  simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem bornNum_add_left {m n : ℕ} (ψ : Fin m → Fin n → ℂ) (P1 P2 : Matrix (Fin m) (Fin m) ℂ)
    (Q : Matrix (Fin n) (Fin n) ℂ) :
    bornNum ψ P1 Q + bornNum ψ P2 Q = bornNum ψ (P1 + P2) Q := by
  unfold bornNum
  simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem born_add {m n : ℕ} (ψ : Fin m → Fin n → ℂ) (P : Matrix (Fin m) (Fin m) ℂ)
    (Q1 Q2 : Matrix (Fin n) (Fin n) ℂ) :
    born ψ P Q1 + born ψ P Q2 = born ψ P (Q1 + Q2) := by
  unfold born
  rw [← bornNum_add, Complex.add_re, add_div]

theorem born_add_left {m n : ℕ} (ψ : Fin m → Fin n → ℂ) (P1 P2 : Matrix (Fin m) (Fin m) ℂ)
    (Q : Matrix (Fin n) (Fin n) ℂ) :
    born ψ P1 Q + born ψ P2 Q = born ψ (P1 + P2) Q := by
  unfold born
  rw [← bornNum_add_left, Complex.add_re, add_div]

section General
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem margA (T : BellTest Ω μ) (hq : QuantumStatistics T) (i : Fin T.mA) (j : Fin T.mB)
    (x : Bool) :
    obs T i j x true + obs T i j x false = born T.ψ (proj (T.OA i) x) 1 := by
  rw [hq i j x true, hq i j x false, born_add, proj_add]

theorem margB (T : BellTest Ω μ) (hq : QuantumStatistics T) (i : Fin T.mA) (j : Fin T.mB)
    (y : Bool) :
    obs T i j true y + obs T i j false y = born T.ψ 1 (proj (T.OB j) y) := by
  rw [hq i j true y, hq i j false y, born_add_left, proj_add]

theorem obs_det [IsFiniteMeasure μ] (T : BellTest Ω μ) (f : Fin T.mA × Fin T.mB → Bool × Bool)
    (hf : ∀ᵐ ω ∂μ, (T.A ω, T.B ω) = f (T.a ω, T.b ω)) (i : Fin T.mA) (j : Fin T.mB)
    (x y : Bool) :
    obs T i j x y = if f (i, j) = (x, y) then 1 else 0 := by
  have hM : μ.real {ω | T.a ω = i ∧ T.b ω = j} ≠ 0 :=
    (ENNReal.toReal_pos (T.settings_pos i j) (measure_ne_top μ _)).ne'
  unfold obs
  split_ifs with hfx
  · have hS : μ.real {ω | T.A ω = x ∧ T.B ω = y ∧ T.a ω = i ∧ T.b ω = j} =
        μ.real {ω | T.a ω = i ∧ T.b ω = j} := by
      show (μ _).toReal = (μ _).toReal
      congr 1
      refine measure_congr (Filter.eventuallyEq_set.2 (hf.mono fun ω hω => ?_))
      simp only [Set.mem_setOf_eq]
      constructor
      · rintro ⟨_, _, ha, hb⟩
        exact ⟨ha, hb⟩
      · rintro ⟨ha, hb⟩
        rw [ha, hb, hfx, Prod.mk.injEq] at hω
        exact ⟨hω.1, hω.2, ha, hb⟩
    rw [hS, div_self hM]
  · have hS : μ {ω | T.A ω = x ∧ T.B ω = y ∧ T.a ω = i ∧ T.b ω = j} = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 hf)
      intro ω hω
      simp only [Set.mem_setOf_eq] at hω ⊢
      obtain ⟨hA, hB, ha, hb⟩ := hω
      intro heq
      apply hfx
      rw [← ha, ← hb, ← heq, hA, hB]
    have h0 : μ.real {ω | T.A ω = x ∧ T.B ω = y ∧ T.a ω = i ∧ T.b ω = j} = 0 := by
      show (μ _).toReal = 0
      rw [hS]
      simp
    rw [h0, zero_div]

theorem corr_det (T : BellTest Ω μ) (f : Fin T.mA × Fin T.mB → Bool × Bool)
    (hdet : ∀ i j x y, obs T i j x y = if f (i, j) = (x, y) then 1 else 0)
    (i : Fin T.mA) (j : Fin T.mB) :
    corr T i j = sgn (f (i, j)).1 * sgn (f (i, j)).2 := by
  unfold corr
  simp only [hdet]
  generalize f (i, j) = z
  obtain ⟨p, q⟩ := z
  cases p <;> cases q <;> norm_num [Fintype.sum_bool, sgn]

theorem sumY (T : BellTest Ω μ) (f : Fin T.mA × Fin T.mB → Bool × Bool)
    (hdet : ∀ i j x y, obs T i j x y = if f (i, j) = (x, y) then 1 else 0)
    (i : Fin T.mA) (j : Fin T.mB) (x : Bool) :
    obs T i j x true + obs T i j x false = if (f (i, j)).1 = x then 1 else 0 := by
  rw [hdet, hdet]
  generalize f (i, j) = z
  obtain ⟨p, q⟩ := z
  cases p <;> cases q <;> cases x <;> norm_num

theorem sumX (T : BellTest Ω μ) (f : Fin T.mA × Fin T.mB → Bool × Bool)
    (hdet : ∀ i j x y, obs T i j x y = if f (i, j) = (x, y) then 1 else 0)
    (i : Fin T.mA) (j : Fin T.mB) (y : Bool) :
    obs T i j true y + obs T i j false y = if (f (i, j)).2 = y then 1 else 0 := by
  rw [hdet, hdet]
  generalize f (i, j) = z
  obtain ⟨p, q⟩ := z
  cases p <;> cases q <;> cases y <;> norm_num

theorem chsh_det (p q r s : Bool) :
    |sgn p * sgn r + sgn p * sgn s + sgn q * sgn r - sgn q * sgn s| ≤ 2 := by
  rw [abs_le]
  cases p <;> cases q <;> cases r <;> cases s <;> norm_num [sgn]

theorem not_settings_det [IsFiniteMeasure μ] (T : BellTest Ω μ) (hq : QuantumStatistics T)
    (hv : BellViolation T) : ¬ OutcomesFromSettings T := by
  rintro ⟨f, hf⟩
  have hdet := obs_det T f hf
  have hA : ∀ (i : Fin T.mA) (j j' : Fin T.mB), (f (i, j)).1 = (f (i, j')).1 := by
    intro i j j'
    have h := (sumY T f hdet i j (f (i, j)).1).symm.trans
      ((margA T hq i j (f (i, j)).1).trans
        ((margA T hq i j' (f (i, j)).1).symm.trans (sumY T f hdet i j' (f (i, j)).1)))
    by_contra hne
    rw [if_pos (rfl : (f (i, j)).1 = (f (i, j)).1), if_neg (Ne.symm hne)] at h
    exact one_ne_zero h
  have hB : ∀ (i i' : Fin T.mA) (j : Fin T.mB), (f (i, j)).2 = (f (i', j)).2 := by
    intro i i' j
    have h := (sumX T f hdet i j (f (i, j)).2).symm.trans
      ((margB T hq i j (f (i, j)).2).trans
        ((margB T hq i' j (f (i, j)).2).symm.trans (sumX T f hdet i' j (f (i, j)).2)))
    by_contra hne
    rw [if_pos (rfl : (f (i, j)).2 = (f (i, j)).2), if_neg (Ne.symm hne)] at h
    exact one_ne_zero h
  have hc := corr_det T f hdet
  obtain ⟨i, i', j, j', hgt⟩ := hv
  rw [hc, hc, hc, hc, hA i j' j, hA i' j' j, hB i' i j, hB i' i j'] at hgt
  exact absurd hgt (not_lt.2 (chsh_det _ _ _ _))

theorem lam_to_outcomes (T : BellTest Ω μ) (hloc : LocalDeterministic T)
    (hg : LamFromSettings T) : OutcomesFromSettings T := by
  obtain ⟨⟨F, _, hF⟩, ⟨G, _, hG⟩⟩ := hloc
  obtain ⟨g, hg⟩ := hg
  refine ⟨fun p => (F (p.1, g p), G (p.2, g p)), ?_⟩
  filter_upwards [hF, hG, hg] with ω h1 h2 h3
  simp only [h1, h2, h3]

end General

theorem outcomes_from_init (w : World) (e : w.Exp) (hloc : LocalDeterministic (w.test e))
    (hinit : FixedByInitialData w.init (w.test e)) : OutcomesFromInit w e := by
  obtain ⟨⟨F, hFm, hF⟩, ⟨G, hGm, hG⟩⟩ := hloc
  obtain ⟨⟨s, hsm, hs⟩, ⟨g, hgm, hg⟩⟩ := hinit
  have m1 : Measurable fun z : ℝ => ((s z).1, g z) := by
    first
      | exact (measurable_fst.comp hsm).prodMk hgm
      | fun_prop
  have m2 : Measurable fun z : ℝ => ((s z).2, g z) := by
    first
      | exact (measurable_snd.comp hsm).prodMk hgm
      | fun_prop
  have m3 : Measurable fun z : ℝ => (F ((s z).1, g z), G ((s z).2, g z)) := by
    first
      | exact (hFm.comp m1).prodMk (hGm.comp m2)
      | fun_prop
  refine ⟨fun z => (F ((s z).1, g z), G ((s z).2, g z)), m3, ?_⟩
  filter_upwards [hF, hG, hs, hg] with r h1 h2 h3 h4
  simp only [h1, h2, h4, ← h3]

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  haveI := w.prob
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨hloc, hinit, _, _⟩ := hw.1 e
    exact outcomes_from_init w e hloc hinit
  · obtain ⟨e, hv⟩ := hw.2
    obtain ⟨hloc, _, hq, _⟩ := hw.1 e
    have h1 := not_settings_det (w.test e) hq hv
    exact ⟨e, h1, fun hg => h1 (lam_to_outcomes (w.test e) hloc hg)⟩

/-- The frozen local deterministic quantum model, in a world with constant initial data. -/
def wInit0 : World where
  μ := nu
  prob := nu_prob
  init := fun _ => 0
  init_meas := measurable_const
  Exp := Set.univ
  test := fun _ => test1

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨wInit0, fun hR => ?_⟩
  obtain ⟨Φ, _, hΦ⟩ := hR.1 e0
  have hpos : ∀ ω : Om, 0 < wtN ω := by decide +kernel
  have hnull : nu {r : ℝ | (decR r).2.2.1 = !(Φ 0).1 ∧ (decR r).2.2.2 = (Φ 0).2 ∧
      (decR r).1 = (0 : Fin 2) ∧ (decR r).2.1 = (0 : Fin 2)} = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 hΦ)
    intro r hr
    simp only [Set.mem_setOf_eq] at hr ⊢
    intro heq
    have heq' : ((decR r).2.2.1, (decR r).2.2.2) = Φ 0 := heq
    have h2 : (Φ 0).1 = (decR r).2.2.1 := by rw [← heq']
    have h3 := hr.1
    rw [h2] at h3
    generalize (decR r).2.2.1 = t at h3
    cases t <;> simp at h3
  have h0 : (nu {r : ℝ | (decR r).2.2.1 = !(Φ 0).1 ∧ (decR r).2.2.2 = (Φ 0).2 ∧
      (decR r).1 = (0 : Fin 2) ∧ (decR r).2.1 = (0 : Fin 2)}).toReal = 0 := by
    rw [hnull]
    simp
  have hz : (wtN ((0 : Fin 2), (0 : Fin 2), !(Φ 0).1, (Φ 0).2) : ℝ) / 80 = 0 :=
    (nuJoint 0 0 _ _).symm.trans h0
  have hp : (0 : ℝ) < (wtN ((0 : Fin 2), (0 : Fin 2), !(Φ 0).1, (Φ 0).2) : ℝ) :=
    Nat.cast_pos.2 (hpos _)
  linarith
