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

/-- CHSH combination of the actual correlations. -/
def chsh {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (i i' : Fin T.mA) (j j' : Fin T.mB) : ℝ :=
  corr T i j + corr T i j' + corr T i' j - corr T i' j'

/-- Probability that the hidden variable lies in `S`, given the setting pair `(i, j)`. -/
def condLam {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (S : Set ℝ) (i : Fin T.mA) (j : Fin T.mB) : ℝ :=
  μ.real {ω | T.lam ω ∈ S ∧ T.a ω = i ∧ T.b ω = j} / μ.real {ω | T.a ω = i ∧ T.b ω = j}

/-- In every Bell test, the excess of any CHSH combination over 2 is at most six times the
shift that some change of settings produces in the probability of some hidden-variable event. -/
def Result (w : World) : Prop :=
  ∀ (e : w.Exp) (i i' : Fin (w.test e).mA) (j j' : Fin (w.test e).mB),
    ∃ S : Set ℝ, MeasurableSet S ∧ ∃ (k : Fin (w.test e).mA) (l : Fin (w.test e).mB),
      |chsh (w.test e) i i' j j'| - 2 ≤
        6 * |condLam (w.test e) S k l - condLam (w.test e) S i' j'|

-- @@ Proof
open MeasureTheory

section Sets
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

def Pset (T : BellTest Ω μ) (k : Fin T.mA) (l : Fin T.mB) : Set Ω :=
  {ω | T.a ω = k ∧ T.b ω = l}

def Qset (T : BellTest Ω μ) (k : Fin T.mA) (l : Fin T.mB) : Set Ω :=
  {ω | T.A ω = T.B ω ∧ T.a ω = k ∧ T.b ω = l}

def Jset (T : BellTest Ω μ) (k : Fin T.mA) (l : Fin T.mB) (x y : Bool) : Set Ω :=
  {ω | T.A ω = x ∧ T.B ω = y ∧ T.a ω = k ∧ T.b ω = l}

def Lset (T : BellTest Ω μ) (S : Set ℝ) (k : Fin T.mA) (l : Fin T.mB) : Set Ω :=
  {ω | T.lam ω ∈ S ∧ T.a ω = k ∧ T.b ω = l}

theorem condLam_eq (T : BellTest Ω μ) (S : Set ℝ) (k : Fin T.mA) (l : Fin T.mB) :
    condLam T S k l = μ.real (Lset T S k l) / μ.real (Pset T k l) := rfl

theorem Pmeas (T : BellTest Ω μ) (k : Fin T.mA) (l : Fin T.mB) :
    MeasurableSet (Pset T k l) :=
  (T.a_meas (measurableSet_singleton k)).inter (T.b_meas (measurableSet_singleton l))

theorem Jmeas (T : BellTest Ω μ) (k : Fin T.mA) (l : Fin T.mB) (x y : Bool) :
    MeasurableSet (Jset T k l x y) :=
  (T.A_meas (measurableSet_singleton x)).inter
    ((T.B_meas (measurableSet_singleton y)).inter (Pmeas T k l))

theorem Lmeas (T : BellTest Ω μ) {S : Set ℝ} (hS : MeasurableSet S) (k : Fin T.mA)
    (l : Fin T.mB) : MeasurableSet (Lset T S k l) :=
  (T.lam_meas hS).inter (Pmeas T k l)

theorem Lsub (T : BellTest Ω μ) (S : Set ℝ) (k : Fin T.mA) (l : Fin T.mB) :
    Lset T S k l ⊆ Pset T k l :=
  fun _ h => h.2

end Sets

def Eset {mA mB : ℕ} (F : Fin mA × ℝ → Bool) (G : Fin mB × ℝ → Bool) (k : Fin mA)
    (l : Fin mB) : Set ℝ :=
  {r | F (k, r) = G (l, r)}

theorem Emeas {mA mB : ℕ} {F : Fin mA × ℝ → Bool} {G : Fin mB × ℝ → Bool}
    (hF : Measurable F) (hG : Measurable G) (k : Fin mA) (l : Fin mB) :
    MeasurableSet (Eset F G k l) := by
  have hf : Measurable fun r : ℝ => F (k, r) := by
    first
      | fun_prop
      | exact hF.comp measurable_prodMk_left
  have hg : Measurable fun r : ℝ => G (l, r) := by
    first
      | fun_prop
      | exact hG.comp measurable_prodMk_left
  have e : Eset F G k l =
      ((fun r : ℝ => F (k, r)) ⁻¹' {true} ∩ (fun r : ℝ => G (l, r)) ⁻¹' {true}) ∪
        ((fun r : ℝ => F (k, r)) ⁻¹' {false} ∩ (fun r : ℝ => G (l, r)) ⁻¹' {false}) := by
    ext r
    simp only [Eset, Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    cases h1 : F (k, r) <;> cases h2 : G (l, r) <;> simp
  rw [e]
  exact ((hf (measurableSet_singleton true)).inter (hg (measurableSet_singleton true))).union
    ((hf (measurableSet_singleton false)).inter (hg (measurableSet_singleton false)))

theorem bool3 : ∀ u v p q : Bool, u = p → u = q → v = p → v = q := by decide

theorem bool4 : ∀ u v p q : Bool, v = q → (u = p ∨ u = q) ∨ v = p := by decide

theorem realMono {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {s t : Set Ω} (h : s ⊆ t) : μ.real s ≤ μ.real t := by
  show (μ s).toReal ≤ (μ t).toReal
  exact ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono h)

theorem realUnion {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (s t : Set Ω) : μ.real (s ∪ t) ≤ μ.real s + μ.real t := by
  show (μ (s ∪ t)).toReal ≤ (μ s).toReal + (μ t).toReal
  rw [← ENNReal.toReal_add (measure_ne_top μ s) (measure_ne_top μ t)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top μ s, measure_ne_top μ t⟩)
    (measure_union_le s t)

theorem realAdd {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {s t : Set Ω} (hd : Disjoint s t) (ht : MeasurableSet t) :
    μ.real (s ∪ t) = μ.real s + μ.real t := by
  show (μ (s ∪ t)).toReal = (μ s).toReal + (μ t).toReal
  rw [measure_union hd ht, ENNReal.toReal_add (measure_ne_top μ s) (measure_ne_top μ t)]

theorem realInter {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {s t P : Set Ω} (ht : MeasurableSet t) (hs : s ⊆ P) (htP : t ⊆ P) :
    μ.real s + μ.real t - μ.real P ≤ μ.real (s ∩ t) := by
  have h : μ (s ∪ t) + μ (s ∩ t) = μ s + μ t := by
    first
      | exact measure_union_add_inter s ht
      | exact measure_union_add_inter₀ s ht.nullMeasurableSet
  have h' : μ.real (s ∪ t) + μ.real (s ∩ t) = μ.real s + μ.real t := by
    show (μ (s ∪ t)).toReal + (μ (s ∩ t)).toReal = (μ s).toReal + (μ t).toReal
    rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
      ← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), h]
  have hu : μ.real (s ∪ t) ≤ μ.real P := realMono (Set.union_subset hs htP)
  linarith

/-- CHSH inequality for one distribution, in set form. -/
theorem bellSets {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (P Y1 Y2 Y3 Y4 : Set Ω) (m2 : MeasurableSet Y2) (m3 : MeasurableSet Y3)
    (s1 : Y1 ⊆ P) (s2 : Y2 ⊆ P) (s3 : Y3 ⊆ P)
    (hi : Y1 ∩ Y2 ∩ Y3 ⊆ Y4) (hu : Y4 ⊆ Y1 ∪ Y2 ∪ Y3) :
    0 ≤ μ.real Y1 + μ.real Y2 + μ.real Y3 - μ.real Y4 ∧
      μ.real Y1 + μ.real Y2 + μ.real Y3 - μ.real Y4 ≤ 2 * μ.real P := by
  have a1 : μ.real Y1 + μ.real Y2 - μ.real P ≤ μ.real (Y1 ∩ Y2) := realInter m2 s1 s2
  have a2 : μ.real (Y1 ∩ Y2) + μ.real Y3 - μ.real P ≤ μ.real (Y1 ∩ Y2 ∩ Y3) :=
    realInter m3 (fun x hx => s1 hx.1) s3
  have a3 : μ.real (Y1 ∩ Y2 ∩ Y3) ≤ μ.real Y4 := realMono hi
  have b1 : μ.real Y4 ≤ μ.real (Y1 ∪ Y2 ∪ Y3) := realMono hu
  have b2 : μ.real (Y1 ∪ Y2 ∪ Y3) ≤ μ.real (Y1 ∪ Y2) + μ.real Y3 := realUnion _ _
  have b3 : μ.real (Y1 ∪ Y2) ≤ μ.real Y1 + μ.real Y2 := realUnion _ _
  constructor <;> linarith

/-- `E(k,l) = 2 P(A = B | k,l) - 1`, with no hidden-variable assumption. -/
theorem corr_formula {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (T : BellTest Ω μ) (k : Fin T.mA) (l : Fin T.mB) :
    corr T k l = 2 * (μ.real (Qset T k l) / μ.real (Pset T k l)) - 1 := by
  have hm : μ.real (Pset T k l) ≠ 0 :=
    (ENNReal.toReal_pos (T.settings_pos k l) (measure_ne_top μ _)).ne'
  have ho : ∀ x y, obs T k l x y = μ.real (Jset T k l x y) / μ.real (Pset T k l) :=
    fun _ _ => rfl
  have hc : corr T k l = obs T k l true true - obs T k l true false -
      obs T k l false true + obs T k l false false := by
    simp only [corr, Fintype.sum_bool, sgn]
    ring
  have eQ : Qset T k l = Jset T k l true true ∪ Jset T k l false false := by
    ext ω
    simp only [Qset, Jset, Set.mem_union, Set.mem_setOf_eq]
    cases h1 : T.A ω <;> cases h2 : T.B ω <;> simp
  have eP : Pset T k l = (Qset T k l ∪ Jset T k l true false) ∪ Jset T k l false true := by
    ext ω
    simp only [Pset, Qset, Jset, Set.mem_union, Set.mem_setOf_eq]
    cases h1 : T.A ω <;> cases h2 : T.B ω <;> simp
  have d1 : Disjoint (Jset T k l true true) (Jset T k l false false) :=
    Set.disjoint_left.2 fun ω h1 h2 => absurd (h1.1.symm.trans h2.1) (by decide)
  have d2 : Disjoint (Qset T k l) (Jset T k l true false) :=
    Set.disjoint_left.2 fun ω h1 h2 =>
      absurd (h2.1.symm.trans (h1.1.trans h2.2.1)) (by decide)
  have d3 : Disjoint (Qset T k l ∪ Jset T k l true false) (Jset T k l false true) := by
    refine Set.disjoint_union_left.2 ⟨?_, ?_⟩
    · exact Set.disjoint_left.2 fun ω h1 h2 =>
        absurd (h2.1.symm.trans (h1.1.trans h2.2.1)) (by decide)
    · exact Set.disjoint_left.2 fun ω h1 h2 => absurd (h1.1.symm.trans h2.1) (by decide)
  have hq : μ.real (Qset T k l) =
      μ.real (Jset T k l true true) + μ.real (Jset T k l false false) := by
    rw [eQ]
    exact realAdd d1 (Jmeas T k l false false)
  have hp : μ.real (Pset T k l) = μ.real (Qset T k l) + μ.real (Jset T k l true false) +
      μ.real (Jset T k l false true) := by
    rw [eP, realAdd d3 (Jmeas T k l false true), realAdd d2 (Jmeas T k l true false)]
  have h1 : μ.real (Qset T k l) / μ.real (Pset T k l) =
      μ.real (Jset T k l true true) / μ.real (Pset T k l) +
        μ.real (Jset T k l false false) / μ.real (Pset T k l) := by
    rw [hq, add_div]
  have h2 : μ.real (Qset T k l) / μ.real (Pset T k l) +
      μ.real (Jset T k l true false) / μ.real (Pset T k l) +
        μ.real (Jset T k l false true) / μ.real (Pset T k l) = 1 := by
    rw [← add_div, ← add_div, ← hp, div_self hm]
  rw [hc]
  simp only [ho]
  linarith

/-- Local determinism turns `A = B` into a hidden-variable event. -/
theorem QL {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (T : BellTest Ω μ) (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool)
    (hA : ∀ᵐ ω ∂μ, T.A ω = F (T.a ω, T.lam ω)) (hB : ∀ᵐ ω ∂μ, T.B ω = G (T.b ω, T.lam ω))
    (k : Fin T.mA) (l : Fin T.mB) :
    μ.real (Qset T k l) = μ.real (Lset T (Eset F G k l) k l) := by
  have h : Qset T k l =ᵐ[μ] Lset T (Eset F G k l) k l := by
    filter_upwards [hA, hB] with ω h1 h2
    have key : (T.A ω = T.B ω ∧ T.a ω = k ∧ T.b ω = l) ↔
        (F (k, T.lam ω) = G (l, T.lam ω) ∧ T.a ω = k ∧ T.b ω = l) := by
      constructor
      · rintro ⟨e, ea, eb⟩
        refine ⟨?_, ea, eb⟩
        rw [← ea, ← eb, ← h1, ← h2]
        exact e
      · rintro ⟨e, ea, eb⟩
        refine ⟨?_, ea, eb⟩
        rw [h1, h2, ea, eb]
        exact e
    first
      | exact key
      | exact propext key
  show (μ (Qset T k l)).toReal = (μ (Lset T (Eset F G k l) k l)).toReal
  rw [measure_congr h]

theorem chshAlg (ch c1 c2 c3 y1 y2 y3 y4 m : ℝ) (hm : 0 < m)
    (hch : ch = 2 * (c1 + c2 + c3 - y4 / m) - 2)
    (h0 : 0 ≤ y1 + y2 + y3 - y4) (h2 : y1 + y2 + y3 - y4 ≤ 2 * m) :
    |ch| - 2 ≤ 6 * |c1 - y1 / m| ∨ |ch| - 2 ≤ 6 * |c2 - y2 / m| ∨
      |ch| - 2 ≤ 6 * |c3 - y3 / m| := by
  have hz : (y1 + y2 + y3 - y4) / m = y1 / m + y2 / m + y3 / m - y4 / m := by ring
  have hz0 : 0 ≤ (y1 + y2 + y3 - y4) / m := div_nonneg h0 hm.le
  have hz2 : (y1 + y2 + y3 - y4) / m ≤ 2 := by
    rw [div_le_iff₀ hm]
    linarith
  have hb : |ch| ≤ 2 + 2 * (|c1 - y1 / m| + |c2 - y2 / m| + |c3 - y3 / m|) := by
    rw [abs_le]
    constructor <;>
      linarith [le_abs_self (c1 - y1 / m), neg_abs_le (c1 - y1 / m),
        le_abs_self (c2 - y2 / m), neg_abs_le (c2 - y2 / m),
        le_abs_self (c3 - y3 / m), neg_abs_le (c3 - y3 / m)]
  by_contra hn
  rw [not_or, not_or, not_le, not_le, not_le] at hn
  obtain ⟨n1, n2, n3⟩ := hn
  linarith

theorem chshBound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (T : BellTest Ω μ) (hT : LocalDeterministic T)
    (i i' : Fin T.mA) (j j' : Fin T.mB) :
    ∃ S : Set ℝ, MeasurableSet S ∧ ∃ (k : Fin T.mA) (l : Fin T.mB),
      |chsh T i i' j j'| - 2 ≤ 6 * |condLam T S k l - condLam T S i' j'| := by
  obtain ⟨⟨F, hF, hA⟩, ⟨G, hG, hB⟩⟩ := hT
  have hm : 0 < μ.real (Pset T i' j') :=
    ENNReal.toReal_pos (T.settings_pos i' j') (measure_ne_top μ _)
  have hcorr : ∀ k l, corr T k l = 2 * condLam T (Eset F G k l) k l - 1 := by
    intro k l
    rw [corr_formula T k l, QL T F G hA hB k l, condLam_eq]
  have hi : Lset T (Eset F G i j) i' j' ∩ Lset T (Eset F G i j') i' j' ∩
      Lset T (Eset F G i' j) i' j' ⊆ Lset T (Eset F G i' j') i' j' := by
    rintro ω ⟨⟨⟨e1, p1⟩, ⟨e2, -⟩⟩, ⟨e3, -⟩⟩
    exact ⟨bool3 (F (i, T.lam ω)) (F (i', T.lam ω)) (G (j, T.lam ω)) (G (j', T.lam ω))
      e1 e2 e3, p1⟩
  have hu : Lset T (Eset F G i' j') i' j' ⊆ Lset T (Eset F G i j) i' j' ∪
      Lset T (Eset F G i j') i' j' ∪ Lset T (Eset F G i' j) i' j' := by
    rintro ω ⟨e4, p4⟩
    rcases bool4 (F (i, T.lam ω)) (F (i', T.lam ω)) (G (j, T.lam ω)) (G (j', T.lam ω)) e4
      with (e | e) | e
    · exact Or.inl (Or.inl ⟨e, p4⟩)
    · exact Or.inl (Or.inr ⟨e, p4⟩)
    · exact Or.inr ⟨e, p4⟩
  obtain ⟨hZ0, hZ2⟩ := bellSets (μ := μ) (Pset T i' j')
    (Lset T (Eset F G i j) i' j') (Lset T (Eset F G i j') i' j')
    (Lset T (Eset F G i' j) i' j') (Lset T (Eset F G i' j') i' j')
    (Lmeas T (Emeas hF hG i j') i' j') (Lmeas T (Emeas hF hG i' j) i' j')
    (Lsub T _ i' j') (Lsub T _ i' j') (Lsub T _ i' j') hi hu
  have hch : chsh T i i' j j' = 2 * (condLam T (Eset F G i j) i j +
      condLam T (Eset F G i j') i j' + condLam T (Eset F G i' j) i' j -
      μ.real (Lset T (Eset F G i' j') i' j') / μ.real (Pset T i' j')) - 2 := by
    unfold chsh
    rw [hcorr i j, hcorr i j', hcorr i' j, hcorr i' j', condLam_eq T (Eset F G i' j') i' j']
    ring
  rcases chshAlg _ _ _ _ _ _ _ _ _ hm hch hZ0 hZ2 with h | h | h
  · exact ⟨Eset F G i j, Emeas hF hG i j, i, j, h⟩
  · exact ⟨Eset F G i j', Emeas hF hG i j', i, j', h⟩
  · exact ⟨Eset F G i' j, Emeas hF hG i' j, i', j, h⟩

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  unfold Result
  intro e i i' j j'
  have := w.prob
  exact chshBound (w.test e) (hw.1 e).1 i i' j j'

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkWorld (fun _ => 0), fun hR => ?_⟩
  have hc : ∀ (S : Set ℝ) (k : Fin 2) (l : Fin 2),
      condLam ((mkWorld (fun _ => 0)).test e0) S k l = nu.real {r : ℝ | (0 : ℝ) ∈ S} := by
    intro S k l
    show nu.real {r : ℝ | (0 : ℝ) ∈ S ∧ (decR r).1 = k ∧ (decR r).2.1 = l} /
      nu.real {r : ℝ | (decR r).1 = k ∧ (decR r).2.1 = l} = _
    rw [const_indep S k l, nuMarg k l, mul_div_assoc,
      div_self (by norm_num : (20 / 80 : ℝ) ≠ 0), mul_one]
  obtain ⟨i, i', j, j', hv⟩ := test1_bell
  obtain ⟨S, -, k, l, hb⟩ := hR e0 i i' j j'
  rw [hc S k l, hc S i' j', sub_self, abs_zero, mul_zero] at hb
  have h1 : chsh ((mkWorld (fun _ => 0)).test e0) i i' j j' =
      corr test1 i j + corr test1 i j' + corr test1 i' j - corr test1 i' j' := rfl
  rw [h1] at hb
  linarith
