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

/-- Conditional probability `P(λ ∈ s | a = i, b = j)` that the hidden variable lies in `s`,
given the pair of settings. -/
def condLam {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ) (s : Set ℝ)
    (i : Fin T.mA) (j : Fin T.mB) : ℝ :=
  μ.real {ω | T.lam ω ∈ s ∧ T.a ω = i ∧ T.b ω = j} / μ.real {ω | T.a ω = i ∧ T.b ω = j}

/-- The CHSH combination of the actual correlations. -/
def chsh {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (i i' : Fin T.mA) (j j' : Fin T.mB) : ℝ :=
  corr T i j + corr T i j' + corr T i' j - corr T i' j'

def Result (w : World) : Prop :=
  ∃ e : w.Exp, ∃ (i i' : Fin (w.test e).mA) (j j' : Fin (w.test e).mB),
    2 < |chsh (w.test e) i i' j j'| ∧
    ∃ s : Set ℝ, MeasurableSet s ∧ ∃ (k' : Fin (w.test e).mA) (l' : Fin (w.test e).mB),
      (k' = i ∨ k' = i') ∧ (l' = j ∨ l' = j') ∧
      |chsh (w.test e) i i' j j'| - 2 ≤
        6 * |condLam (w.test e) s i j - condLam (w.test e) s k' l'|

-- @@ Proof
open MeasureTheory

theorem alg (a b c d D : ℝ) (hD : 0 < D) (h : D = a + b + c + d) :
    a / D - b / D - c / D + d / D = 2 * ((a + d) / D) - 1 := by
  have e1 : a / D - b / D - c / D + d / D = (a - b - c + d) / D := by ring
  have e2 : 2 * ((a + d) / D) - 1 = (2 * (a + d) - D) / D := by
    rw [sub_div, div_self hD.ne', mul_div_assoc]
  rw [e1, e2]
  congr 1
  linarith

theorem meas_sec {α : Type} [MeasurableSpace α] (x : α) : Measurable (fun r : ℝ => (x, r)) := by
  first
    | exact measurable_prodMk_left
    | exact measurable_prod_mk_left
    | fun_prop

section Gen
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem mR_mono {s t : Set Ω} (h : s ⊆ t) : μ.real s ≤ μ.real t := by
  first
    | exact measureReal_mono h
    | exact ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono h)

theorem mR_union_le (s t : Set Ω) : μ.real (s ∪ t) ≤ μ.real s + μ.real t := by
  first
    | exact measureReal_union_le s t
    | exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ s, measure_ne_top μ t⟩)
        (measure_union_le s t)).trans_eq
        (ENNReal.toReal_add (measure_ne_top μ s) (measure_ne_top μ t))

theorem mR_union_add_inter (s : Set Ω) {t : Set Ω} (ht : MeasurableSet t) :
    μ.real (s ∪ t) + μ.real (s ∩ t) = μ.real s + μ.real t := by
  first
    | exact measureReal_union_add_inter s ht
    | (have h := congrArg ENNReal.toReal (measure_union_add_inter (μ := μ) s ht)
       rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
         ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at h
       exact h)

theorem mR_inter_add_diff (s : Set Ω) {t : Set Ω} (ht : MeasurableSet t) :
    μ.real (s ∩ t) + μ.real (s \ t) = μ.real s := by
  first
    | exact measureReal_inter_add_diff s ht
    | (have h := congrArg ENNReal.toReal (measure_inter_add_diff (μ := μ) s ht)
       rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at h
       exact h)

theorem mR_congr {s t : Set Ω} (h : s =ᵐ[μ] t) : μ.real s = μ.real t := by
  first
    | exact measureReal_congr h
    | exact congrArg ENNReal.toReal (measure_congr h)

theorem tri_le (R X Y Z W : Set Ω) (hY : MeasurableSet Y) (hZ : MeasurableSet Z)
    (hXR : X ⊆ R) (hYR : Y ⊆ R) (hZR : Z ⊆ R) (hW : X ∩ Y ∩ Z ⊆ W) :
    μ.real X + μ.real Y + μ.real Z ≤ 2 * μ.real R + μ.real W := by
  have h1 : μ.real (X ∪ Y) + μ.real (X ∩ Y) = μ.real X + μ.real Y :=
    mR_union_add_inter X hY
  have h2 : μ.real ((X ∩ Y) ∪ Z) + μ.real ((X ∩ Y) ∩ Z) = μ.real (X ∩ Y) + μ.real Z :=
    mR_union_add_inter (X ∩ Y) hZ
  have h3 : μ.real (X ∪ Y) ≤ μ.real R := mR_mono (Set.union_subset hXR hYR)
  have h4 : μ.real ((X ∩ Y) ∪ Z) ≤ μ.real R :=
    mR_mono (Set.union_subset (fun ω h => hXR h.1) hZR)
  have h5 : μ.real (X ∩ Y ∩ Z) ≤ μ.real W := mR_mono hW
  linarith

theorem sub3_le (X Y Z W : Set Ω) (hW : W ⊆ X ∪ Y ∪ Z) :
    μ.real W ≤ μ.real X + μ.real Y + μ.real Z := by
  have h1 : μ.real W ≤ μ.real (X ∪ Y ∪ Z) := mR_mono hW
  have h2 : μ.real (X ∪ Y ∪ Z) ≤ μ.real (X ∪ Y) + μ.real Z := mR_union_le _ _
  have h3 : μ.real (X ∪ Y) ≤ μ.real X + μ.real Y := mR_union_le _ _
  linarith

theorem split_bool (S : Set Ω) (h : Ω → Bool) (hh : Measurable h) :
    μ.real S = μ.real {ω | ω ∈ S ∧ h ω = true} + μ.real {ω | ω ∈ S ∧ h ω = false} := by
  have ht : MeasurableSet {ω | h ω = true} := hh (measurableSet_singleton true)
  have e1 : {ω | ω ∈ S ∧ h ω = true} = S ∩ {ω | h ω = true} := rfl
  have e2 : {ω | ω ∈ S ∧ h ω = false} = S \ {ω | h ω = true} := by
    ext ω
    simp
  rw [e1, e2]
  exact (mR_inter_add_diff S ht).symm

theorem four_split (r : Ω → Prop) (f g : Ω → Bool) (hf : Measurable f) (hg : Measurable g) :
    μ.real {ω | r ω} = μ.real {ω | f ω = true ∧ g ω = true ∧ r ω} +
      μ.real {ω | f ω = true ∧ g ω = false ∧ r ω} +
      μ.real {ω | f ω = false ∧ g ω = true ∧ r ω} +
      μ.real {ω | f ω = false ∧ g ω = false ∧ r ω} := by
  have a1 := split_bool (μ := μ) {ω | r ω} f hf
  have a2 := split_bool (μ := μ) {ω | ω ∈ {ω | r ω} ∧ f ω = true} g hg
  have a3 := split_bool (μ := μ) {ω | ω ∈ {ω | r ω} ∧ f ω = false} g hg
  have e : ∀ x y : Bool, {ω | ω ∈ {ω | ω ∈ {ω | r ω} ∧ f ω = x} ∧ g ω = y} =
      {ω | f ω = x ∧ g ω = y ∧ r ω} := by
    intro x y
    ext ω
    simp only [Set.mem_setOf_eq]
    tauto
  rw [e, e] at a2
  rw [e, e] at a3
  linarith

theorem agree_split (r : Ω → Prop) (f g : Ω → Bool) (hf : Measurable f) :
    μ.real {ω | f ω = g ω ∧ r ω} = μ.real {ω | f ω = true ∧ g ω = true ∧ r ω} +
      μ.real {ω | f ω = false ∧ g ω = false ∧ r ω} := by
  have a1 := split_bool (μ := μ) {ω | f ω = g ω ∧ r ω} f hf
  have e : ∀ x : Bool, {ω | ω ∈ {ω | f ω = g ω ∧ r ω} ∧ f ω = x} =
      {ω | f ω = x ∧ g ω = x ∧ r ω} := by
    intro x
    ext ω
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h3, h1.symm.trans h3, h2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1.trans h2.symm, h3⟩, h1⟩
  rw [e, e] at a1
  exact a1

end Gen

def agr {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool) (i : Fin T.mA) (j : Fin T.mB) :
    Set ℝ :=
  {r | F (i, r) = G (j, r)}

abbrev evt {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ) (s : Set ℝ)
    (i : Fin T.mA) (j : Fin T.mB) : Set Ω :=
  {ω | T.lam ω ∈ s ∧ T.a ω = i ∧ T.b ω = j}

section Test
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  (T : BellTest Ω μ)

theorem den_pos (i : Fin T.mA) (j : Fin T.mB) :
    0 < μ.real {ω | T.a ω = i ∧ T.b ω = j} :=
  ENNReal.toReal_pos (T.settings_pos i j) (measure_ne_top μ _)

theorem evt_meas {s : Set ℝ} (hs : MeasurableSet s) (i : Fin T.mA) (j : Fin T.mB) :
    MeasurableSet (evt T s i j) :=
  (T.lam_meas hs).inter
    ((T.a_meas (measurableSet_singleton i)).inter (T.b_meas (measurableSet_singleton j)))

theorem agr_meas (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool) (hF : Measurable F)
    (hG : Measurable G) (i : Fin T.mA) (j : Fin T.mB) : MeasurableSet (agr T F G i j) := by
  have h1 : Measurable (fun r : ℝ => F (i, r)) := hF.comp (meas_sec i)
  have h2 : Measurable (fun r : ℝ => G (j, r)) := hG.comp (meas_sec j)
  have e : agr T F G i j =
      ((fun r : ℝ => F (i, r)) ⁻¹' {true} ∩ (fun r : ℝ => G (j, r)) ⁻¹' {true}) ∪
      ((fun r : ℝ => F (i, r)) ⁻¹' {false} ∩ (fun r : ℝ => G (j, r)) ⁻¹' {false}) := by
    ext r
    simp only [agr, Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    generalize F (i, r) = u
    generalize G (j, r) = v
    cases u <;> cases v <;> simp
  rw [e]
  exact ((h1 (measurableSet_singleton true)).inter (h2 (measurableSet_singleton true))).union
    ((h1 (measurableSet_singleton false)).inter (h2 (measurableSet_singleton false)))

theorem obs_ld (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool)
    (hA : ∀ᵐ ω ∂μ, T.A ω = F (T.a ω, T.lam ω)) (hB : ∀ᵐ ω ∂μ, T.B ω = G (T.b ω, T.lam ω))
    (i : Fin T.mA) (j : Fin T.mB) (x y : Bool) :
    obs T i j x y =
      μ.real {ω | F (i, T.lam ω) = x ∧ G (j, T.lam ω) = y ∧ T.a ω = i ∧ T.b ω = j} /
        μ.real {ω | T.a ω = i ∧ T.b ω = j} := by
  have key : ∀ ω, T.A ω = F (T.a ω, T.lam ω) → T.B ω = G (T.b ω, T.lam ω) →
      ((T.A ω = x ∧ T.B ω = y ∧ T.a ω = i ∧ T.b ω = j) ↔
        (F (i, T.lam ω) = x ∧ G (j, T.lam ω) = y ∧ T.a ω = i ∧ T.b ω = j)) := by
    intro ω h1 h2
    constructor
    · rintro ⟨r1, r2, r3, r4⟩
      refine ⟨?_, ?_, r3, r4⟩
      · rw [← r3, ← h1]
        exact r1
      · rw [← r4, ← h2]
        exact r2
    · rintro ⟨r1, r2, r3, r4⟩
      refine ⟨?_, ?_, r3, r4⟩
      · rw [h1, r3]
        exact r1
      · rw [h2, r4]
        exact r2
  have hae : {ω | T.A ω = x ∧ T.B ω = y ∧ T.a ω = i ∧ T.b ω = j} =ᵐ[μ]
      {ω | F (i, T.lam ω) = x ∧ G (j, T.lam ω) = y ∧ T.a ω = i ∧ T.b ω = j} := by
    filter_upwards [hA, hB] with ω h1 h2
    first
      | exact key ω h1 h2
      | exact propext (key ω h1 h2)
  unfold obs
  rw [mR_congr hae]

theorem corr_agr (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool)
    (hF : Measurable F) (hG : Measurable G)
    (hA : ∀ᵐ ω ∂μ, T.A ω = F (T.a ω, T.lam ω)) (hB : ∀ᵐ ω ∂μ, T.B ω = G (T.b ω, T.lam ω))
    (i : Fin T.mA) (j : Fin T.mB) :
    corr T i j = 2 * condLam T (agr T F G i j) i j - 1 := by
  have hf : Measurable (fun ω => F (i, T.lam ω)) := hF.comp ((meas_sec i).comp T.lam_meas)
  have hg : Measurable (fun ω => G (j, T.lam ω)) := hG.comp ((meas_sec j).comp T.lam_meas)
  have hq : μ.real {ω | T.a ω = i ∧ T.b ω = j} =
      μ.real {ω | F (i, T.lam ω) = true ∧ G (j, T.lam ω) = true ∧ T.a ω = i ∧ T.b ω = j} +
      μ.real {ω | F (i, T.lam ω) = true ∧ G (j, T.lam ω) = false ∧ T.a ω = i ∧ T.b ω = j} +
      μ.real {ω | F (i, T.lam ω) = false ∧ G (j, T.lam ω) = true ∧ T.a ω = i ∧ T.b ω = j} +
      μ.real {ω | F (i, T.lam ω) = false ∧ G (j, T.lam ω) = false ∧ T.a ω = i ∧ T.b ω = j} :=
    four_split (fun ω => T.a ω = i ∧ T.b ω = j) (fun ω => F (i, T.lam ω))
      (fun ω => G (j, T.lam ω)) hf hg
  have ha : μ.real {ω | F (i, T.lam ω) = G (j, T.lam ω) ∧ T.a ω = i ∧ T.b ω = j} =
      μ.real {ω | F (i, T.lam ω) = true ∧ G (j, T.lam ω) = true ∧ T.a ω = i ∧ T.b ω = j} +
      μ.real {ω | F (i, T.lam ω) = false ∧ G (j, T.lam ω) = false ∧ T.a ω = i ∧ T.b ω = j} :=
    agree_split (fun ω => T.a ω = i ∧ T.b ω = j) (fun ω => F (i, T.lam ω))
      (fun ω => G (j, T.lam ω)) hf
  have hpos := den_pos T i j
  have hc : condLam T (agr T F G i j) i j =
      μ.real {ω | F (i, T.lam ω) = G (j, T.lam ω) ∧ T.a ω = i ∧ T.b ω = j} /
        μ.real {ω | T.a ω = i ∧ T.b ω = j} := rfl
  have hal := alg _ _ _ _ _ hpos hq
  unfold corr
  simp only [Fintype.sum_bool, obs_ld T F G hA hB, sgn]
  rw [hc, ha]
  linarith

theorem chsh_ref (F : Fin T.mA × ℝ → Bool) (G : Fin T.mB × ℝ → Bool)
    (hF : Measurable F) (hG : Measurable G) (i i' : Fin T.mA) (j j' : Fin T.mB) :
    0 ≤ condLam T (agr T F G i j) i j + condLam T (agr T F G i j') i j +
        condLam T (agr T F G i' j) i j - condLam T (agr T F G i' j') i j ∧
    condLam T (agr T F G i j) i j + condLam T (agr T F G i j') i j +
        condLam T (agr T F G i' j) i j - condLam T (agr T F G i' j') i j ≤ 2 := by
  have hpos := den_pos T i j
  have hsub : ∀ s : Set ℝ, evt T s i j ⊆ {ω | T.a ω = i ∧ T.b ω = j} := fun s ω h => h.2
  have hin : evt T (agr T F G i j) i j ∩ evt T (agr T F G i j') i j ∩
      evt T (agr T F G i' j) i j ⊆ evt T (agr T F G i' j') i j := by
    intro ω hω
    simp only [evt, agr, Set.mem_inter_iff, Set.mem_setOf_eq] at hω ⊢
    obtain ⟨⟨⟨e1, r⟩, ⟨e2, -⟩⟩, ⟨e3, -⟩⟩ := hω
    exact ⟨e3.trans (e1.symm.trans e2), r⟩
  have hcov : evt T (agr T F G i' j') i j ⊆ evt T (agr T F G i j) i j ∪
      evt T (agr T F G i j') i j ∪ evt T (agr T F G i' j) i j := by
    intro ω hω
    simp only [evt, agr, Set.mem_union, Set.mem_setOf_eq] at hω ⊢
    obtain ⟨e4, r⟩ := hω
    by_cases p : F (i, T.lam ω) = G (j, T.lam ω)
    · exact Or.inl (Or.inl ⟨p, r⟩)
    · by_cases q : F (i, T.lam ω) = G (j', T.lam ω)
      · exact Or.inl (Or.inr ⟨q, r⟩)
      · refine Or.inr ⟨?_, r⟩
        rw [e4]
        revert p q
        generalize F (i, T.lam ω) = u
        generalize G (j, T.lam ω) = v
        generalize G (j', T.lam ω) = z
        cases u <;> cases v <;> cases z <;> simp
  have t := tri_le (μ := μ) {ω | T.a ω = i ∧ T.b ω = j} _ _ _ _
    (evt_meas T (agr_meas T F G hF hG i j') i j) (evt_meas T (agr_meas T F G hF hG i' j) i j)
    (hsub _) (hsub _) (hsub _) hin
  have u := sub3_le (μ := μ) _ _ _ _ hcov
  have hc : ∀ s : Set ℝ, condLam T s i j =
      μ.real (evt T s i j) / μ.real {ω | T.a ω = i ∧ T.b ω = j} := fun s => rfl
  simp only [hc]
  rw [show ∀ p q r s D : ℝ, p / D + q / D + r / D - s / D = (p + q + r - s) / D from
    fun p q r s D => by ring]
  constructor
  · exact div_nonneg (by linarith) hpos.le
  · first
      | exact (div_le_iff₀ hpos).mpr (by linarith)
      | exact (div_le_iff hpos).mpr (by linarith)

theorem dep_bound (hLD : LocalDeterministic T) (i i' : Fin T.mA) (j j' : Fin T.mB) :
    ∃ s : Set ℝ, MeasurableSet s ∧ ∃ (k' : Fin T.mA) (l' : Fin T.mB),
      (k' = i ∨ k' = i') ∧ (l' = j ∨ l' = j') ∧
      |chsh T i i' j j'| - 2 ≤ 6 * |condLam T s i j - condLam T s k' l'| := by
  obtain ⟨⟨F, hF, hA⟩, ⟨G, hG, hB⟩⟩ := hLD
  have c1 := corr_agr T F G hF hG hA hB i j
  have c2 := corr_agr T F G hF hG hA hB i j'
  have c3 := corr_agr T F G hF hG hA hB i' j
  have c4 := corr_agr T F G hF hG hA hB i' j'
  obtain ⟨b0, b2⟩ := chsh_ref T F G hF hG i i' j j'
  have hdef : chsh T i i' j j' = corr T i j + corr T i j' + corr T i' j - corr T i' j' := rfl
  have a1 := le_abs_self
    (condLam T (agr T F G i j') i j - condLam T (agr T F G i j') i j')
  have a1' := neg_abs_le
    (condLam T (agr T F G i j') i j - condLam T (agr T F G i j') i j')
  have a2 := le_abs_self
    (condLam T (agr T F G i' j) i j - condLam T (agr T F G i' j) i' j)
  have a2' := neg_abs_le
    (condLam T (agr T F G i' j) i j - condLam T (agr T F G i' j) i' j)
  have a3 := le_abs_self
    (condLam T (agr T F G i' j') i j - condLam T (agr T F G i' j') i' j')
  have a3' := neg_abs_le
    (condLam T (agr T F G i' j') i j - condLam T (agr T F G i' j') i' j')
  have hS : |chsh T i i' j j'| ≤ 2 + 2 *
      (|condLam T (agr T F G i j') i j - condLam T (agr T F G i j') i j'| +
       |condLam T (agr T F G i' j) i j - condLam T (agr T F G i' j) i' j| +
       |condLam T (agr T F G i' j') i j - condLam T (agr T F G i' j') i' j'|) := by
    rw [abs_le]
    constructor <;> linarith
  by_cases h1 : |chsh T i i' j j'| - 2 ≤
      6 * |condLam T (agr T F G i j') i j - condLam T (agr T F G i j') i j'|
  · exact ⟨agr T F G i j', agr_meas T F G hF hG i j', i, j', Or.inl rfl, Or.inr rfl, h1⟩
  · by_cases h2 : |chsh T i i' j j'| - 2 ≤
        6 * |condLam T (agr T F G i' j) i j - condLam T (agr T F G i' j) i' j|
    · exact ⟨agr T F G i' j, agr_meas T F G hF hG i' j, i', j, Or.inr rfl, Or.inl rfl, h2⟩
    · refine ⟨agr T F G i' j', agr_meas T F G hF hG i' j', i', j', Or.inr rfl, Or.inr rfl, ?_⟩
      push_neg at h1 h2
      linarith

theorem cond_const (c : ℝ) (hc : ∀ ω, T.lam ω = c) (s : Set ℝ) (k : Fin T.mA)
    (l : Fin T.mB) (k' : Fin T.mA) (l' : Fin T.mB) :
    condLam T s k l = condLam T s k' l' := by
  have one : c ∈ s → ∀ (p : Fin T.mA) (q : Fin T.mB), condLam T s p q = 1 := by
    intro h p q
    have e : {ω | T.lam ω ∈ s ∧ T.a ω = p ∧ T.b ω = q} = {ω | T.a ω = p ∧ T.b ω = q} := by
      ext ω
      simp [hc ω, h]
    unfold condLam
    rw [e, div_self (den_pos T p q).ne']
  have zero : c ∉ s → ∀ (p : Fin T.mA) (q : Fin T.mB), condLam T s p q = 0 := by
    intro h p q
    have e : {ω | T.lam ω ∈ s ∧ T.a ω = p ∧ T.b ω = q} = ∅ := by
      ext ω
      simp [hc ω, h]
    unfold condLam
    rw [e]
    simp
  by_cases h : c ∈ s
  · rw [one h, one h]
  · rw [zero h, zero h]

end Test

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  obtain ⟨hall, e, i, i', j, j', hv⟩ := hw
  haveI := w.prob
  exact ⟨e, i, i', j, j', hv, dep_bound (w.test e) (hall e).1 i i' j j'⟩

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkWorld (fun _ : Om => (0 : ℝ)), ?_⟩
  rintro ⟨e, i, i', j, j', hS, s, -, k', l', -, -, hle⟩
  haveI : IsProbabilityMeasure (mkWorld (fun _ : Om => (0 : ℝ))).μ :=
    (mkWorld (fun _ : Om => (0 : ℝ))).prob
  have hlam : ∀ ω, ((mkWorld (fun _ : Om => (0 : ℝ))).test e).lam ω = 0 := fun _ => rfl
  rw [cond_const _ 0 hlam s i j k' l', sub_self, abs_zero, mul_zero] at hle
  linarith
