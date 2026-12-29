import CriticalFK.P574OneChild
import CriticalFK.P574Count
import CriticalFK.P574Raw
import CriticalFK.P398Scales

/-! At a typical scale of the biased sample the window of a helper run lies in a fixed
compact set, up to small probability. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P574
open I01 S08

/-! ### Units -/

/-- The time unit at the level `i + h`. -/
def unitAt (c : S20.ScaleParameters) (s : S20.LargeParameters) (h i : ℤ) : ℝ :=
  S20.tangentTime s (Real.log c.shellRatio * ((i + h : ℤ) : ℝ))
def lowAt (j : ℕ) (r : ℝ) : ℕ := ⌊S20.windowInner j * r⌋₊
abbrev perAt (r : ℝ) : ℝ := (2 / Real.pi^2) * r * Real.log r

/-- The window number `j` in the unit `r`, cut at `κ`, is outside `L`. -/
def Outside (κ j : ℕ) (L : Set VectorPath) (r : ℝ) : Set (ℕ → RawMove) :=
  {x | cut κ (win r (perAt r) (lowAt j r) x) ∉ L}

lemma outside_measurable (κ j : ℕ) {L : Set VectorPath} (hL : IsCompact L) (r : ℝ) :
    MeasurableSet (Outside κ j L r) :=
  ((continuous_cut κ).measurable.comp (measurable_win _ _ _)) hL.measurableSet.compl

lemma outside_reads (κ j : ℕ) (L : Set VectorPath) {r : ℝ} (hr : 0 < r) :
    Reads (lowAt j r) (lowAt j r + span r κ) (Outside κ j L r) := by
  intro x y h
  simp only [Outside, mem_ofPred_eq]
  rw [cut_win_dep r (perAt r) hr (lowAt j r) κ fun i h1 h2 => h i ⟨h1,h2⟩]

section Units
variable {c : S20.ScaleParameters} {s : ℕ → S20.LargeParameters}

lemma levels_lower (c : S20.ScaleParameters) (s : S20.LargeParameters) :
    (c.bMinus - c.aPlus) / Real.log c.shellRatio * s.N - 1 ≤
      ((S20.logLevels c s).card : ℝ) := by
  have hf := Int.lt_floor_add_one (c.bMinus * s.N / Real.log c.shellRatio)
  have hc := Int.ceil_lt_add_one (c.aPlus * s.N / Real.log c.shellRatio)
  have hn : (⌊c.bMinus * s.N / Real.log c.shellRatio⌋ + 1 -
      ⌈c.aPlus * s.N / Real.log c.shellRatio⌉ : ℤ) ≤ ((S20.logLevels c s).card : ℤ) := by
    unfold S20.logLevels
    rw [Int.card_Icc]
    exact Int.self_le_toNat _
  have hn' : ((⌊c.bMinus * s.N / Real.log c.shellRatio⌋ : ℤ) : ℝ) + 1 -
      ((⌈c.aPlus * s.N / Real.log c.shellRatio⌉ : ℤ) : ℝ) ≤
      ((S20.logLevels c s).card : ℝ) := by exact_mod_cast hn
  have : (c.bMinus - c.aPlus) / Real.log c.shellRatio * s.N =
      c.bMinus * s.N / Real.log c.shellRatio - c.aPlus * s.N / Real.log c.shellRatio := by ring
  linarith

lemma log_ratio (hs : S20.AdmissibleSequence c s) :
    2 ≤ c.shellRatio ∧ Real.log 2 ≤ Real.log c.shellRatio := by
  have h := (P398.valid_facts hs.1).2.2.2.2.2.2.2
  exact ⟨h,Real.log_le_log (by norm_num) (by exact_mod_cast h)⟩

lemma units_large (hs : S20.AdmissibleSequence c s) (h : ℤ) {M : ℝ} (hM : 1 ≤ M) :
    ∀ᶠ n in atTop, ∀ i ∈ S20.logLevels c (s n),
      M ≤ unitAt c (s n) h i ∧ M * unitAt c (s n) h i ≤ (s n).T := by
  obtain ⟨hR,hlog⟩ := log_ratio hs
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : 0 < Real.log c.shellRatio := hl2.trans_le hlog
  have hf := P398.valid_facts hs.1
  have hN : Tendsto (fun n => ((s n).N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.2.2.2.1
  set H := |(h : ℝ)| * Real.log c.shellRatio with hH
  have hH0 : 0 ≤ H := by positivity
  have hhH : -H ≤ Real.log c.shellRatio * h ∧ Real.log c.shellRatio * h ≤ H := by
    have := abs_le.mp (le_refl |(h : ℝ)|)
    constructor <;> nlinarith
  have hlM : 0 ≤ Real.log M := Real.log_nonneg hM
  filter_upwards [P398.logs_large hs H (Real.log M), hN.eventually_ge_atTop (H + Real.log M)]
    with n h1 h2 i hi
  obtain ⟨hi1,hi2⟩ := Finset.mem_Icc.mp hi
  have hi1' : c.aPlus * (s n).N ≤ Real.log c.shellRatio * i := by
    have := (div_le_iff₀ hl).mp (Int.ceil_le.mp hi1); linarith
  have hi2' : Real.log c.shellRatio * i ≤ c.bMinus * (s n).N := by
    have := (le_div_iff₀ hl).mp (Int.le_floor.mp hi2); linarith
  have hN0 : 0 ≤ ((s n).N : ℝ) := Nat.cast_nonneg _
  set y := Real.log c.shellRatio * ((i + h : ℤ) : ℝ) with hy
  have hy' : y = Real.log c.shellRatio * i + Real.log c.shellRatio * h := by
    rw [hy]; push_cast; ring
  have hy1 : Real.log M ≤ y := by
    have : (s n).N ≤ c.aPlus * (s n).N := le_mul_of_one_le_left hN0 hf.2.2.2.2.2.1.le
    linarith [hhH.1]
  have hy2 : y ≤ c.exponents.b * (s n).N + H := by
    have : c.bMinus * (s n).N ≤ c.exponents.b * (s n).N :=
      mul_le_mul_of_nonneg_right hf.2.2.2.2.2.2.1.le hN0
    linarith [hhH.2]
  obtain ⟨h3,h4⟩ := h1 y ⟨hlM.trans hy1,hy2⟩
  have hM0 : 0 < M := by linarith
  refine ⟨(Real.log_le_log_iff hM0 h3).mp h4, ?_⟩
  have hT : 0 ≤ (s n).T := Nat.cast_nonneg _
  have h5 : Real.exp (-y) ≤ M⁻¹ := by
    rw [← Real.exp_log hM0, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  calc M * ((s n).T * Real.exp (-y)) ≤ M * ((s n).T * M⁻¹) := by gcongr
    _ = (s n).T := by field_simp

lemma unit_ratio (hs : S20.AdmissibleSequence c s) (n : ℕ) (h : ℤ) {i i' : ℤ} {m : ℕ}
    (hi : i + m ≤ i') : unitAt c (s n) h i' ≤ unitAt c (s n) h i / 2^m := by
  obtain ⟨-,hlog⟩ := log_ratio hs
  have hT : 0 ≤ (s n).T := Nat.cast_nonneg _
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm : (m : ℝ) ≤ (i' : ℝ) - i := by
    have : ((i + m : ℤ) : ℝ) ≤ i' := by exact_mod_cast hi
    push_cast at this; linarith
  unfold unitAt S20.tangentTime
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hT
  rw [le_div_iff₀ (by positivity)]
  have : (2:ℝ)^m = Real.exp (m * Real.log 2) := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [this, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  push_cast
  have h1 : (m:ℝ) * Real.log 2 ≤ ((i' : ℝ) - i) * Real.log c.shellRatio :=
    mul_le_mul hm hlog hl2.le ((Nat.cast_nonneg m).trans hm)
  nlinarith

end Units

/-- Spaced levels have disjoint windows. -/
lemma windows_apart {j κ m : ℕ} (hm : 2 * (j+1) * (κ+2) ≤ 2^m) {r r' : ℝ}
    (hr : 2 * ((j:ℝ)+1) ≤ r) (hr' : 0 ≤ r') (h : r' ≤ r / 2^m) :
    lowAt j r' + span r' κ ≤ lowAt j r := by
  have hj : (0:ℝ) < (j:ℝ)+1 := by positivity
  have hr0 : 0 < r := by linarith
  have h1 : ((lowAt j r' + span r' κ : ℕ) : ℝ) ≤ ((κ:ℝ)+2) * r' := by
    have hw : S20.windowInner j ≤ 1 := by
      unfold S20.windowInner; rw [div_le_one hj]; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
    have hw0 : 0 ≤ S20.windowInner j := by unfold S20.windowInner; positivity
    have h2 : ((lowAt j r' : ℕ) : ℝ) ≤ S20.windowInner j * r' := Nat.floor_le (by positivity)
    have h3 : ((span r' κ : ℕ) : ℝ) ≤ ((κ:ℝ)+1) * r' := Nat.floor_le (by positivity)
    push_cast
    nlinarith
  have h2 : ((κ:ℝ)+2) * r' ≤ r / (2 * ((j:ℝ)+1)) := by
    have hm' : 2 * ((j:ℝ)+1) * ((κ:ℝ)+2) ≤ 2^m := by exact_mod_cast hm
    calc _ ≤ ((κ:ℝ)+2) * (r / 2^m) := by gcongr
      _ ≤ _ := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
  have h3 : S20.windowInner j * r = 2 * (r / (2 * ((j:ℝ)+1))) := by
    unfold S20.windowInner; field_simp
  have h4 : 1 ≤ r / (2 * ((j:ℝ)+1)) := (one_le_div (by positivity)).mpr hr
  have h5 : S20.windowInner j * r < (lowAt j r : ℝ) + 1 := Nat.lt_floor_add_one _
  have h6 : ((lowAt j r' + span r' κ : ℕ) : ℝ) < ((lowAt j r + 1 : ℕ) : ℝ) := by
    push_cast at h1 ⊢; linarith
  exact Nat.lt_succ_iff.mp (by exact_mod_cast h6)

/-! ### The lift -/

section Lift
variable (c : S20.ScaleParameters) (buffers : S19.Buffers) (s : ℕ → S20.LargeParameters)
  (interval : ℕ → ℕ)

/-- What is used of `HelperRawAdmissible`. -/
def LiftFacts : Prop := ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ n in atTop,
  let E := helperExperiment c buffers s interval
  IsProbabilityMeasure (helperLaw c.moment (s n).p) ∧
  (∀ x, E.bad n x ⊆ E.candidates n) ∧
  ((E.candidates n).card : ℝ) ≤ C₁ * Real.exp ((c.exponents.b - 1) * (s n).N) ∧
  ENNReal.ofReal (Real.exp (-c.failureExponent * (s n).N)) ≤
    helperLaw c.moment (s n).p (S20.liftEvent c E n)

lemma liftFacts_of (h : ∃ n₀, S20.RawAdmissible c
    (helperExperiment c buffers (fun n => s (n+n₀)) (fun n => interval (n+n₀)))) :
    LiftFacts c buffers s interval := by
  obtain ⟨n₀,-,h1,⟨C₁,hC,h2⟩,h3,-⟩ := h
  refine ⟨C₁,hC,?_⟩
  filter_upwards [eventually_ge_atTop n₀] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ⟨(h1 m).1, (h2 m).1, (h2 m).2.1, h3 m⟩

variable {c buffers s interval}

lemma lifted_bound (hs : S20.AdmissibleSequence c s) (h : LiftFacts c buffers s interval) :
    ∃ c₀ : ℝ, 0 ≤ c₀ ∧ ∀ᶠ n in atTop,
      let E := helperExperiment c buffers s interval
      IsProbabilityMeasure (finiteBalancedLaw (s n).p) ∧
      IsProbabilityMeasure (S20.liftedLaw c E n) ∧
      ∀ (B : Set (HelperSample × (Fin c.moment → ℤ))) (β : ℝ≥0∞),
        (∀ t, helperLaw c.moment (s n).p {x | (x,t) ∈ B} ≤ β) →
        S20.liftedLaw c E n B ≤ ENNReal.ofReal (Real.exp (c₀ * (s n).N)) * β := by
  obtain ⟨C₁,hC,h⟩ := h
  have hf := P398.valid_facts hs.1
  have hfe : 0 < c.failureExponent := hs.1.2.2.2.2.2.1
  have hb : 0 < c.exponents.b - 1 := by linarith [hf.2.1]
  refine ⟨c.failureExponent + c.moment * (C₁ + (c.exponents.b - 1)), by positivity, ?_⟩
  filter_upwards [h, hs.2.2.2.1.eventually_ge_atTop 1] with n ⟨h1,h2,h3,h4⟩ hN
  intro E
  have hN' : (1:ℝ) ≤ (s n).N := by exact_mod_cast hN
  have hPE : helperLaw c.moment (s n).p (S20.liftEvent c E n) ≠ 0 := fun h0 => by
    have h4' := h4
    rw [show helperLaw c.moment (s n).p (S20.liftEvent c (helperExperiment c buffers s interval) n)
      = 0 from h0] at h4'
    exact absurd h4' (not_le.mpr (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))
  have hne : ∀ x ∈ S20.liftEvent c E n, (E.bad n x).Nonempty := fun x hx => by
    have : (0:ℝ) < ((E.bad n x).card : ℝ) := (Real.exp_pos _).trans hx
    exact Finset.card_pos.mp (by exact_mod_cast this)
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · have := h1.measure_univ
    rw [helperLaw_apply] at this
    simpa using this
  · exact P395.lift_prob (P := helperLaw c.moment (s n).p) .of_discrete (fun _ => .of_discrete)
      hne hPE
  · intro B β hβ
    refine (lift_le (helperLaw c.moment (s n).p) (E.candidates n) c.moment .of_discrete
      (fun _ => .of_discrete) h2 hne hPE .of_discrete hβ).trans (mul_le_mul_left ?_ _)
    have e1 : (helperLaw c.moment (s n).p (S20.liftEvent c E n))⁻¹ ≤
        ENNReal.ofReal (Real.exp (c.failureExponent * (s n).N)) := by
      refine (ENNReal.inv_le_inv.mpr h4).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
      congr 2; ring
    have e2 : ((E.candidates n).card : ℝ≥0∞) ≤
        ENNReal.ofReal (Real.exp ((C₁ + (c.exponents.b - 1)) * (s n).N)) := by
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal (h3.trans ?_)
      rw [add_mul, Real.exp_add]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have := Real.add_one_le_exp (C₁ * (s n).N)
      nlinarith
    calc _ ≤ ENNReal.ofReal (Real.exp (c.failureExponent * (s n).N)) *
          ENNReal.ofReal (Real.exp ((C₁ + (c.exponents.b - 1)) * (s n).N)) ^ c.moment := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; ring

lemma typical_apply {Ω : Type*} [MeasurableSpace Ω] (E : S20.MainExperiment Ω) (n : ℕ)
    [IsProbabilityMeasure (S20.liftedLaw c E n)]
    {A : Set ((Ω × (Fin c.moment → ℤ)) × ℤ)} (hA : MeasurableSet A) :
    S20.typicalLaw c E n A = ((S20.logLevels c (E.parameters n)).card : ℝ≥0∞)⁻¹ *
      ∑ i ∈ S20.logLevels c (E.parameters n), S20.liftedLaw c E n {x | (x,i) ∈ A} := by
  unfold S20.typicalLaw
  rw [Measure.prod_apply_symm hA, S20.uniformOn, lintegral_smul_measure,
    lintegral_finset_sum_measure]
  simp only [lintegral_dirac, smul_eq_mul]
  rfl

end Lift

end CriticalFK.P574
