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

/-- Conditional probability that the hidden variable lies in `s`, given settings `(i, j)`. -/
def condLam {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ) (s : Set ℝ)
    (i : Fin T.mA) (j : Fin T.mB) : ℝ :=
  μ.real {ω | T.lam ω ∈ s ∧ T.a ω = i ∧ T.b ω = j} / μ.real {ω | T.a ω = i ∧ T.b ω = j}

/-- The CHSH combination of actual correlations. -/
def chsh {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (T : BellTest Ω μ)
    (i i' : Fin T.mA) (j j' : Fin T.mB) : ℝ :=
  corr T i j + corr T i j' + corr T i' j - corr T i' j'

/-- In every Bell test, the observed CHSH value forces some hidden-variable event to shift its
probability by at least `(|S| - 2)/6` between two setting choices. -/
def Result (w : World) : Prop :=
  ∀ e : w.Exp, ∀ (i i' : Fin (w.test e).mA) (j j' : Fin (w.test e).mB),
    ∃ s : Set ℝ, MeasurableSet s ∧ ∃ (k k' : Fin (w.test e).mA) (l l' : Fin (w.test e).mB),
      (|chsh (w.test e) i i' j j'| - 2) / 6 ≤
        |condLam (w.test e) s k l - condLam (w.test e) s k' l'|

-- @@ Proof
open MeasureTheory

theorem measC {α : Type} [MeasurableSpace α] {f g : α → Bool} (hf : Measurable f)
    (hg : Measurable g) : MeasurableSet {r | f r = g r} := by
  have e : {r | f r = g r} = (f ⁻¹' {true} ∩ g ⁻¹' {true}) ∪ (f ⁻¹' {false} ∩ g ⁻¹' {false}) := by
    ext r
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    cases h1 : f r <;> cases h2 : g r <;> simp
  rw [e]
  exact ((hf (measurableSet_singleton _)).inter (hg (measurableSet_singleton _))).union
    ((hf (measurableSet_singleton _)).inter (hg (measurableSet_singleton _)))

theorem bool4 : ∀ p p' q q' : Bool, (p' = q' → p = q ∨ p = q' ∨ p' = q) ∧
    (¬ p' = q' → ¬ p = q ∨ ¬ p = q' ∨ ¬ p' = q) := by decide

theorem chsh_sets {α : Type} [MeasurableSpace α] (ρ : Measure α) [IsFiniteMeasure ρ]
    {D1 D2 D3 D4 : Set α} (h1 : MeasurableSet D1) (h2 : MeasurableSet D2)
    (h3 : MeasurableSet D3) (h4 : MeasurableSet D4)
    (hs : D4 ⊆ D1 ∪ D2 ∪ D3) (hs' : D4ᶜ ⊆ D1ᶜ ∪ D2ᶜ ∪ D3ᶜ) :
    0 ≤ ρ.real D1 + ρ.real D2 + ρ.real D3 - ρ.real D4 ∧
      ρ.real D1 + ρ.real D2 + ρ.real D3 - ρ.real D4 ≤ 2 * ρ.real Set.univ := by
  have u : ∀ X Y Z W : Set α, W ⊆ X ∪ Y ∪ Z → ρ.real W ≤ ρ.real X + ρ.real Y + ρ.real Z := by
    intro X Y Z W h
    have a1 : ρ.real W ≤ ρ.real (X ∪ Y ∪ Z) := measureReal_mono h
    have a2 : ρ.real (X ∪ Y ∪ Z) ≤ ρ.real (X ∪ Y) + ρ.real Z := by
      first
        | exact measureReal_union_le _ _
        | exact measureReal_union_le
    have a3 : ρ.real (X ∪ Y) ≤ ρ.real X + ρ.real Y := by
      first
        | exact measureReal_union_le _ _
        | exact measureReal_union_le
    linarith
  have c1 : ρ.real D1ᶜ = ρ.real Set.univ - ρ.real D1 := measureReal_compl h1
  have c2 : ρ.real D2ᶜ = ρ.real Set.univ - ρ.real D2 := measureReal_compl h2
  have c3 : ρ.real D3ᶜ = ρ.real Set.univ - ρ.real D3 := measureReal_compl h3
  have c4 : ρ.real D4ᶜ = ρ.real Set.univ - ρ.real D4 := measureReal_compl h4
  have l1 := u D1 D2 D3 D4 hs
  have l2 := u _ _ _ _ hs'
  constructor
  · linarith
  · linarith

theorem ratio_bounds {a b c d U : ℝ} (hU : 0 < U) (h0 : 0 ≤ a + b + c - d)
    (h2 : a + b + c - d ≤ 2 * U) :
    0 ≤ a / U + b / U + c / U - d / U ∧ a / U + b / U + c / U - d / U ≤ 2 := by
  have e : a / U + b / U + c / U - d / U = (a + b + c - d) / U := by ring
  rw [e]
  refine ⟨div_nonneg h0 hU.le, ?_⟩
  first
    | (rw [div_le_iff₀ hU]; linarith)
    | (rw [div_le_iff hU]; linarith)

theorem alg {a b c d D U : ℝ} (hU : 0 < U) (h1 : a + d = D) (h2 : b + c = U - D) :
    a / U - b / U - c / U + d / U = 2 * (D / U) - 1 := by
  have h : a - b - c + d = 2 * D - U := by linarith
  calc a / U - b / U - c / U + d / U = (a - b - c + d) / U := by ring
    _ = (2 * D - U) / U := by rw [h]
    _ = 2 * (D / U) - 1 := by rw [sub_div, div_self hU.ne', mul_div_assoc]

def Cset {m n : ℕ} (F : Fin m × ℝ → Bool) (G : Fin n × ℝ → Bool) (k : Fin m) (l : Fin n) :
    Set ℝ := {r | F (k, r) = G (l, r)}

section General
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

def Ev (T : BellTest Ω μ) (k : Fin T.mA) (l : Fin T.mB) : Set Ω :=
  {ω | T.a ω = k ∧ T.b ω = l}

theorem evMeas (T : BellTest Ω μ) (k : Fin T.mA) (l : Fin T.mB) : MeasurableSet (Ev T k l) :=
  (T.a_meas (measurableSet_singleton k)).inter (T.b_meas (measurableSet_singleton l))

theorem ev_pos [IsFiniteMeasure μ] (T : BellTest Ω μ) (k : Fin T.mA) (l : Fin T.mB) :
    0 < (μ.restrict (Ev T k l)).real Set.univ := by
  rw [measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter]
  show 0 < (μ (Ev T k l)).toReal
  exact ENNReal.toReal_pos (T.settings_pos k l) (measure_ne_top _ _)

theorem condLam_eq (T : BellTest Ω μ) (s : Set ℝ) (hs : MeasurableSet s)
    (k : Fin T.mA) (l : Fin T.mB) :
    condLam T s k l = (μ.restrict (Ev T k l)).real (T.lam ⁻¹' s) /
      (μ.restrict (Ev T k l)).real Set.univ := by
  unfold condLam
  rw [measureReal_restrict_apply (T.lam_meas hs), measureReal_restrict_apply MeasurableSet.univ,
    Set.univ_inter] <;> rfl

theorem obs_eq' (T : BellTest Ω μ) (k : Fin T.mA) (l : Fin T.mB) (x y : Bool) :
    obs T k l x y = (μ.restrict (Ev T k l)).real {ω | T.A ω = x ∧ T.B ω = y} /
      (μ.restrict (Ev T k l)).real Set.univ := by
  have hm : MeasurableSet {ω | T.A ω = x ∧ T.B ω = y} :=
    (T.A_meas (measurableSet_singleton x)).inter (T.B_meas (measurableSet_singleton y))
  have e : {ω | T.A ω = x ∧ T.B ω = y ∧ T.a ω = k ∧ T.b ω = l} =
      {ω | T.A ω = x ∧ T.B ω = y} ∩ Ev T k l := by
    ext ω
    simp only [Ev, Set.mem_inter_iff, Set.mem_setOf_eq] <;> tauto
  unfold obs
  rw [e, measureReal_restrict_apply hm, measureReal_restrict_apply MeasurableSet.univ,
    Set.univ_inter] <;> rfl

theorem corr_formula [IsFiniteMeasure μ] (T : BellTest Ω μ) (F : Fin T.mA × ℝ → Bool)
    (G : Fin T.mB × ℝ → Bool)
    (hA : ∀ᵐ ω ∂μ, T.A ω = F (T.a ω, T.lam ω)) (hB : ∀ᵐ ω ∂μ, T.B ω = G (T.b ω, T.lam ω))
    (k : Fin T.mA) (l : Fin T.mB) (hC : MeasurableSet (Cset F G k l)) :
    corr T k l = 2 * condLam T (Cset F G k l) k l - 1 := by
  have hEm := evMeas T k l
  have hU := ev_pos T k l
  have hAB : ∀ x y : Bool, MeasurableSet {ω | T.A ω = x ∧ T.B ω = y} := fun x y =>
    (T.A_meas (measurableSet_singleton x)).inter (T.B_meas (measurableSet_singleton y))
  have hDm : MeasurableSet {ω | T.A ω = T.B ω} := measC T.A_meas T.B_meas
  have hDl : (μ.restrict (Ev T k l)).real {ω | T.A ω = T.B ω} =
      (μ.restrict (Ev T k l)).real (T.lam ⁻¹' Cset F G k l) := by
    have h1 : ∀ᵐ ω ∂(μ.restrict (Ev T k l)), ω ∈ Ev T k l := ae_restrict_mem hEm
    have h2 : ∀ᵐ ω ∂(μ.restrict (Ev T k l)), T.A ω = F (T.a ω, T.lam ω) :=
      ae_restrict_of_ae hA
    have h3 : ∀ᵐ ω ∂(μ.restrict (Ev T k l)), T.B ω = G (T.b ω, T.lam ω) :=
      ae_restrict_of_ae hB
    have hae : {ω | T.A ω = T.B ω} =ᵐ[μ.restrict (Ev T k l)] T.lam ⁻¹' Cset F G k l := by
      refine Filter.eventuallyEq_set.mpr ?_
      filter_upwards [h1, h2, h3] with ω hω ha hb
      have hω' : T.a ω = k ∧ T.b ω = l := hω
      show T.A ω = T.B ω ↔ F (k, T.lam ω) = G (l, T.lam ω)
      rw [ha, hb, hω'.1, hω'.2]
    show ((μ.restrict (Ev T k l)) {ω | T.A ω = T.B ω}).toReal =
      ((μ.restrict (Ev T k l)) (T.lam ⁻¹' Cset F G k l)).toReal
    rw [measure_congr hae]
  have hs1 : (μ.restrict (Ev T k l)).real {ω | T.A ω = true ∧ T.B ω = true} +
      (μ.restrict (Ev T k l)).real {ω | T.A ω = false ∧ T.B ω = false} =
      (μ.restrict (Ev T k l)).real {ω | T.A ω = T.B ω} := by
    have hd : Disjoint {ω | T.A ω = true ∧ T.B ω = true}
        {ω | T.A ω = false ∧ T.B ω = false} := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      simp only [Set.mem_setOf_eq] at h1 h2
      exact absurd (h1.1.symm.trans h2.1) (by decide)
    have e : {ω | T.A ω = T.B ω} = {ω | T.A ω = true ∧ T.B ω = true} ∪
        {ω | T.A ω = false ∧ T.B ω = false} := by
      ext ω
      simp only [Set.mem_union, Set.mem_setOf_eq]
      cases h1 : T.A ω <;> cases h2 : T.B ω <;> simp
    rw [e, measureReal_union hd (hAB false false)]
  have hs2 : (μ.restrict (Ev T k l)).real {ω | T.A ω = true ∧ T.B ω = false} +
      (μ.restrict (Ev T k l)).real {ω | T.A ω = false ∧ T.B ω = true} =
      (μ.restrict (Ev T k l)).real {ω | T.A ω = T.B ω}ᶜ := by
    have hd : Disjoint {ω | T.A ω = true ∧ T.B ω = false}
        {ω | T.A ω = false ∧ T.B ω = true} := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      simp only [Set.mem_setOf_eq] at h1 h2
      exact absurd (h1.1.symm.trans h2.1) (by decide)
    have e : {ω | T.A ω = T.B ω}ᶜ = {ω | T.A ω = true ∧ T.B ω = false} ∪
        {ω | T.A ω = false ∧ T.B ω = true} := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_setOf_eq]
      cases h1 : T.A ω <;> cases h2 : T.B ω <;> simp
    rw [e, measureReal_union hd (hAB false true)]
  have hcomp : (μ.restrict (Ev T k l)).real {ω | T.A ω = T.B ω}ᶜ =
      (μ.restrict (Ev T k l)).real Set.univ -
        (μ.restrict (Ev T k l)).real {ω | T.A ω = T.B ω} := measureReal_compl hDm
  have hc : corr T k l = obs T k l true true - obs T k l true false - obs T k l false true +
      obs T k l false false := by
    simp only [corr, Fintype.sum_bool, sgn]
    ring
  rw [hc, obs_eq', obs_eq', obs_eq', obs_eq', condLam_eq T _ hC k l, ← hDl]
  exact alg hU hs1 (hs2.trans hcomp)

theorem key [IsFiniteMeasure μ] (T : BellTest Ω μ) (hT : LocalDeterministic T)
    (i i' : Fin T.mA) (j j' : Fin T.mB) :
    ∃ s : Set ℝ, MeasurableSet s ∧ ∃ (k k' : Fin T.mA) (l l' : Fin T.mB),
      (|chsh T i i' j j'| - 2) / 6 ≤ |condLam T s k l - condLam T s k' l'| := by
  obtain ⟨⟨F, hF, hA⟩, ⟨G, hG, hB⟩⟩ := hT
  have hFk : ∀ k : Fin T.mA, Measurable (fun r : ℝ => F (k, r)) := fun k => by
    first
      | fun_prop
      | exact hF.comp (measurable_const.prodMk measurable_id)
      | exact hF.comp (measurable_const.prod_mk measurable_id)
  have hGl : ∀ l : Fin T.mB, Measurable (fun r : ℝ => G (l, r)) := fun l => by
    first
      | fun_prop
      | exact hG.comp (measurable_const.prodMk measurable_id)
      | exact hG.comp (measurable_const.prod_mk measurable_id)
  have hCm : ∀ k l, MeasurableSet (Cset F G k l) := fun k l => by
    show MeasurableSet {r : ℝ | F (k, r) = G (l, r)}
    exact measC (hFk k) (hGl l)
  have hcorr : ∀ k l, corr T k l = 2 * condLam T (Cset F G k l) k l - 1 :=
    fun k l => corr_formula T F G hA hB k l (hCm k l)
  have hsub : T.lam ⁻¹' Cset F G i' j' ⊆
      T.lam ⁻¹' Cset F G i j ∪ T.lam ⁻¹' Cset F G i j' ∪ T.lam ⁻¹' Cset F G i' j := by
    intro ω h
    rcases (bool4 (F (i, T.lam ω)) (F (i', T.lam ω)) (G (j, T.lam ω)) (G (j', T.lam ω))).1 h
      with h1 | h1 | h1
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h1)
    · exact Or.inr h1
  have hsub' : (T.lam ⁻¹' Cset F G i' j')ᶜ ⊆
      (T.lam ⁻¹' Cset F G i j)ᶜ ∪ (T.lam ⁻¹' Cset F G i j')ᶜ ∪ (T.lam ⁻¹' Cset F G i' j)ᶜ := by
    intro ω h
    rcases (bool4 (F (i, T.lam ω)) (F (i', T.lam ω)) (G (j, T.lam ω)) (G (j', T.lam ω))).2 h
      with h1 | h1 | h1
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h1)
    · exact Or.inr h1
  obtain ⟨hlo, hhi⟩ := chsh_sets (μ.restrict (Ev T i j)) (T.lam_meas (hCm i j))
    (T.lam_meas (hCm i j')) (T.lam_meas (hCm i' j)) (T.lam_meas (hCm i' j')) hsub hsub'
  have hr := ratio_bounds (ev_pos T i j) hlo hhi
  rw [← condLam_eq T _ (hCm i j) i j, ← condLam_eq T _ (hCm i j') i j,
    ← condLam_eq T _ (hCm i' j) i j, ← condLam_eq T _ (hCm i' j') i j] at hr
  obtain ⟨hr0, hr2⟩ := hr
  have hS : chsh T i i' j j' = corr T i j + corr T i j' + corr T i' j - corr T i' j' := rfl
  have c1 := hcorr i j
  have c2 := hcorr i j'
  have c3 := hcorr i' j
  have c4 := hcorr i' j'
  have a2 := le_abs_self (condLam T (Cset F G i j') i j' - condLam T (Cset F G i j') i j)
  have b2 := neg_abs_le (condLam T (Cset F G i j') i j' - condLam T (Cset F G i j') i j)
  have a3 := le_abs_self (condLam T (Cset F G i' j) i' j - condLam T (Cset F G i' j) i j)
  have b3 := neg_abs_le (condLam T (Cset F G i' j) i' j - condLam T (Cset F G i' j) i j)
  have a4 := le_abs_self (condLam T (Cset F G i' j') i' j' - condLam T (Cset F G i' j') i j)
  have b4 := neg_abs_le (condLam T (Cset F G i' j') i' j' - condLam T (Cset F G i' j') i j)
  have habs : |chsh T i i' j j'| - 2 ≤
      2 * (|condLam T (Cset F G i j') i j' - condLam T (Cset F G i j') i j| +
        |condLam T (Cset F G i' j) i' j - condLam T (Cset F G i' j) i j| +
        |condLam T (Cset F G i' j') i' j' - condLam T (Cset F G i' j') i j|) := by
    rcases le_total 0 (chsh T i i' j j') with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_nonpos h]; linarith
  by_cases h2 : (|chsh T i i' j j'| - 2) / 6 ≤
      |condLam T (Cset F G i j') i j' - condLam T (Cset F G i j') i j|
  · exact ⟨Cset F G i j', hCm i j', i, i, j', j, h2⟩
  by_cases h3 : (|chsh T i i' j j'| - 2) / 6 ≤
      |condLam T (Cset F G i' j) i' j - condLam T (Cset F G i' j) i j|
  · exact ⟨Cset F G i' j, hCm i' j, i', i, j, j, h3⟩
  by_cases h4 : (|chsh T i i' j j'| - 2) / 6 ≤
      |condLam T (Cset F G i' j') i' j' - condLam T (Cset F G i' j') i j|
  · exact ⟨Cset F G i' j', hCm i' j', i', i, j', j, h4⟩
  exfalso
  push_neg at h2 h3 h4
  linarith

end General

theorem main : ∀ w : World, Hypothesis w → Result w := by
  intro w hw
  unfold Result
  intro e i i' j j'
  haveI := w.prob
  exact key (w.test e) (hw.1 e).1 i i' j j'

theorem obs_gen (t : Om → ℝ) (i j : Fin 2) (x y : Bool) :
    obs (mkTest t) i j x y = (wtN (i, j, x, y) : ℝ) / 20 := by
  show nu.real {r : ℝ | (decR r).2.2.1 = x ∧ (decR r).2.2.2 = y ∧ (decR r).1 = i ∧
      (decR r).2.1 = j} /
    nu.real {r : ℝ | (decR r).1 = i ∧ (decR r).2.1 = j} = _
  rw [nuJoint, nuMarg]
  ring

theorem corr_gen (t : Om → ℝ) (i j : Fin 2) :
    corr (mkTest t) i j =
      ∑ x : Bool, ∑ y : Bool, sgn x * sgn y * ((wtN (i, j, x, y) : ℝ) / 20) := by
  unfold corr
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    congrArg (fun u => sgn x * sgn y * u) (obs_gen t i j x y)

theorem chsh0 :
    2 < chsh (mkTest (fun _ => (0 : ℝ))) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) := by
  have h00 := corr_gen (fun _ => (0 : ℝ)) 0 0
  have h01 := corr_gen (fun _ => (0 : ℝ)) 0 1
  have h10 := corr_gen (fun _ => (0 : ℝ)) 1 0
  have h11 := corr_gen (fun _ => (0 : ℝ)) 1 1
  unfold chsh
  rw [h00, h01, h10, h11]
  norm_num [Fintype.sum_bool, sgn, wtN]

theorem condLam0 (s : Set ℝ) (k l k' l' : Fin 2) :
    condLam (mkTest (fun _ => (0 : ℝ))) s k l = condLam (mkTest (fun _ => (0 : ℝ))) s k' l' := by
  show nu.real {r : ℝ | (0 : ℝ) ∈ s ∧ (decR r).1 = k ∧ (decR r).2.1 = l} /
      nu.real {r : ℝ | (decR r).1 = k ∧ (decR r).2.1 = l} =
    nu.real {r : ℝ | (0 : ℝ) ∈ s ∧ (decR r).1 = k' ∧ (decR r).2.1 = l'} /
      nu.real {r : ℝ | (decR r).1 = k' ∧ (decR r).2.1 = l'}
  by_cases hs : (0 : ℝ) ∈ s
  · have e : ∀ k1 l1 : Fin 2, {r : ℝ | (0 : ℝ) ∈ s ∧ (decR r).1 = k1 ∧ (decR r).2.1 = l1} =
        {r : ℝ | (decR r).1 = k1 ∧ (decR r).2.1 = l1} := fun k1 l1 =>
      Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩
    rw [e, e, nuMarg, nuMarg]
  · have e : ∀ k1 l1 : Fin 2,
        {r : ℝ | (0 : ℝ) ∈ s ∧ (decR r).1 = k1 ∧ (decR r).2.1 = l1} = ∅ := fun k1 l1 =>
      Set.ext fun _ => ⟨fun h => (hs h.1).elim, fun h => h.elim⟩
    rw [e, e]
    simp

theorem needs : ∃ w, ¬ Result w := by
  refine ⟨mkWorld (fun _ => (0 : ℝ)), fun h => ?_⟩
  obtain ⟨s, -, k, k', l, l', hle⟩ := h e0 (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2)
  have hc0 : ∀ k1 k2 l1 l2 : Fin 2,
      condLam (mkTest (fun _ => (0 : ℝ))) s k1 l1 -
        condLam (mkTest (fun _ => (0 : ℝ))) s k2 l2 = 0 := by
    intro k1 k2 l1 l2
    rw [condLam0 s k1 l1 k2 l2, sub_self]
  have key0 : (|chsh (mkTest (fun _ => (0 : ℝ))) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2)
      (1 : Fin 2)| - 2) / 6 ≤ 0 :=
    le_trans hle (le_of_eq ((congrArg abs (hc0 k k' l l')).trans abs_zero))
  have h2 := chsh0
  have h3 := le_abs_self
    (chsh (mkTest (fun _ => (0 : ℝ))) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2))
  linarith
