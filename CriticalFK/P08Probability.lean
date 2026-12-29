import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic

/-! The elementary maximum comparison used in the area bootstrap. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace CriticalFK.P08

theorem independent_union_probability
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → E}
    (hX : Measurable X) (hY : Measurable Y) (hi : IndepFun X Y P)
    (hlaw : P.map Y = P.map X) {S : Set E} (hS : MeasurableSet S) :
    P.real (X ⁻¹' S ∪ Y ⁻¹' S) =
      2 * P.real (X ⁻¹' S) - P.real (X ⁻¹' S) ^ 2 := by
  have he : P (Y ⁻¹' S) = P (X ⁻¹' S) := by
    rw [← Measure.map_apply hY hS, hlaw, Measure.map_apply hX hS]
  have heR : P.real (Y ⁻¹' S) = P.real (X ⁻¹' S) := congrArg ENNReal.toReal he
  have hiR : P.real (X ⁻¹' S ∩ Y ⁻¹' S) =
      P.real (X ⁻¹' S) * P.real (X ⁻¹' S) := by
    change (P _).toReal = _
    rw [hi.measure_inter_preimage_eq_mul S S hS hS, he, ENNReal.toReal_mul]
    rfl
  have h := measureReal_union_add_inter (μ := P) (s := X ⁻¹' S) (hS.preimage hY)
  rw [heR, hiR] at h
  nlinarith

/-- The good harmonic event is independent of the pair of inner fields. -/
theorem independent_good_event_comparison
    {Ω E H : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → E} {R : Ω → H}
    (hX : Measurable X) (hY : Measurable Y)
    (hi : IndepFun X Y P) (hlaw : P.map Y = P.map X)
    (hiR : IndepFun (fun ω => (X ω, Y ω)) R P)
    {S : Set E} (hS : MeasurableSet S) {G : Set H} (hG : MeasurableSet G)
    (hp : (3 / 4 : ℝ) ≤ P.real (R ⁻¹' G))
    {A : Set Ω}
    (hsub : ∀ᵐ ω ∂P, (X ω ∈ S ∨ Y ω ∈ S) → R ω ∈ G → ω ∈ A) :
    (3 / 4 : ℝ) * (2 * P.real (X ⁻¹' S) - P.real (X ⁻¹' S) ^ 2) ≤
      P.real A := by
  let U : Set (E × E) := {p | p.1 ∈ S ∨ p.2 ∈ S}
  have hU : MeasurableSet U := (hS.preimage measurable_fst).union
    (hS.preimage measurable_snd)
  have he : (fun ω => (X ω, Y ω)) ⁻¹' U = X ⁻¹' S ∪ Y ⁻¹' S := rfl
  have hint := hiR.measure_inter_preimage_eq_mul U G hU hG
  rw [he] at hint
  have hle : P ((X ⁻¹' S ∪ Y ⁻¹' S) ∩ R ⁻¹' G) ≤ P A := by
    apply measure_mono_ae
    filter_upwards [hsub] with ω hω
    exact fun h => hω h.1 h.2
  have hleR := ENNReal.toReal_mono (measure_ne_top P A) hle
  rw [hint, ENNReal.toReal_mul] at hleR
  change P.real (X ⁻¹' S ∪ Y ⁻¹' S) * P.real (R ⁻¹' G) ≤ P.real A at hleR
  have hmul := mul_le_mul_of_nonneg_left hp
    (measureReal_nonneg (μ := P) (s := X ⁻¹' S ∪ Y ⁻¹' S))
  rw [independent_union_probability hX hY hi hlaw hS] at hmul hleR
  nlinarith

/-- Once tightness makes the child tail at most `1/2`, the maximum
comparison contracts the tail by `8/9` at each fixed enlargement. -/
theorem maximum_comparison_contraction {p q : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (h : (3 / 4 : ℝ) * (2 * p - p ^ 2) ≤ q) :
    p ≤ (8 / 9 : ℝ) * q := by
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hp')]

/-- An integrable harmonic majorant gives the fixed good event. -/
theorem exists_good_level {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Ω → ℝ≥0∞}
    (hD : Measurable D) (hDf : (∫⁻ ω, D ω ∂P) ≠ ⊤) :
    ∃ M : ℝ, 0 ≤ M ∧
      (3 / 4 : ℝ) ≤ P.real {ω | D ω ≤ ENNReal.ofReal (Real.exp M)} := by
  let I := ∫⁻ ω, D ω ∂P
  let R : ℝ := 4 * I.toReal + 1
  have hI : 0 ≤ I.toReal := ENNReal.toReal_nonneg
  have hR : 1 ≤ R := by dsimp [R]; linarith
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hmark := mul_meas_ge_le_lintegral (μ := P) hD (ENNReal.ofReal R)
  have hmarkR := ENNReal.toReal_mono hDf hmark
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hR0.le] at hmarkR
  change R * P.real {ω | ENNReal.ofReal R ≤ D ω} ≤ I.toReal at hmarkR
  have hbad : P.real {ω | ENNReal.ofReal R < D ω} ≤ 1 / 4 := by
    have hm := measureReal_mono (μ := P)
      (show {ω | ENNReal.ofReal R < D ω} ⊆ {ω | ENNReal.ofReal R ≤ D ω}
        from fun ω h => (show ENNReal.ofReal R < D ω from h).le)
    have hp := measureReal_nonneg (μ := P) (s := {ω | ENNReal.ofReal R ≤ D ω})
    have hp' := mul_le_mul_of_nonneg_left hm hR0.le
    dsimp [R] at hmarkR hp'
    nlinarith [mul_nonneg hI (sub_nonneg.mpr hR)]
  refine ⟨Real.log R, Real.log_nonneg hR, ?_⟩
  rw [Real.exp_log hR0]
  have he : {ω | D ω ≤ ENNReal.ofReal R} = {ω | ENNReal.ofReal R < D ω}ᶜ := by
    ext ω
    simp
  have he1 : P.real univ = 1 := by simp [Measure.real]
  rw [he, measureReal_compl (measurableSet_lt measurable_const hD), he1]
  linarith

/-- A contraction on geometric thresholds gives a polynomial tail. -/
theorem polynomial_of_contraction {A T : ℝ} (hA : 1 < A) (hT : 1 ≤ T) :
    ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧
      ∀ p : ℝ → ℝ, Antitone p → p T ≤ 1 →
        (∀ t, T ≤ t → p (A * t) ≤ (8 / 9 : ℝ) * p t) →
        ∀ t, T ≤ t → p t ≤ C * t ^ (-a) := by
  have hA0 : 0 < A := zero_lt_one.trans hA
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  let a : ℝ := Real.log (9 / 8) / Real.log A
  have ha : 0 < a := div_pos (Real.log_pos (by norm_num)) (Real.log_pos hA)
  have hpow : A ^ (-a) = (8 / 9 : ℝ) := by
    rw [Real.rpow_def_of_pos hA0]
    have he : Real.log A * -a = -Real.log (9 / 8) := by
      dsimp [a]
      field_simp [(Real.log_pos hA).ne']
    rw [he, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  refine ⟨a, (A * T) ^ a, ha, (Real.rpow_pos_of_pos (mul_pos hA0 hT0) a).le,
    fun p hp hpT hstep t ht => ?_⟩
  have hseq : ∀ n : ℕ, p (A ^ n * T) ≤ (8 / 9 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simpa using hpT
    | succ n ih =>
      have hn : T ≤ A ^ n * T := le_mul_of_one_le_left hT0.le
        (one_le_pow₀ hA.le)
      calc p (A ^ (n + 1) * T) = p (A * (A ^ n * T)) := by congr 1; ring
        _ ≤ (8 / 9 : ℝ) * p (A ^ n * T) := hstep _ hn
        _ ≤ (8 / 9 : ℝ) * (8 / 9 : ℝ) ^ n := by gcongr
        _ = _ := by ring
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near
    ((le_div_iff₀ hT0).2 (by simpa using ht)) hA
  have hnt : A ^ n * T ≤ t := (le_div_iff₀ hT0).1 hn
  have hupper : t / (A * T) ≤ A ^ n := by
    apply (div_le_iff₀ (mul_pos hA0 hT0)).2
    have h := (div_lt_iff₀ hT0).1 hn'
    rw [pow_succ, mul_assoc] at h
    exact h.le
  calc p t ≤ p (A ^ n * T) := hp hnt
    _ ≤ (8 / 9 : ℝ) ^ n := hseq n
    _ = (A ^ n) ^ (-a) := by
      rw [← hpow, ← Real.rpow_mul_natCast hA0.le, ← Real.rpow_natCast_mul hA0.le]
      congr 1
      ring
    _ ≤ (t / (A * T)) ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos (div_pos (hT0.trans_le ht) (mul_pos hA0 hT0))
        hupper (by linarith)
    _ = (A * T) ^ a * t ^ (-a) := by
      rw [Real.div_rpow (hT0.trans_le ht).le (mul_pos hA0 hT0).le,
        Real.rpow_neg (mul_pos hA0 hT0).le, div_eq_mul_inv, inv_inv, mul_comm]

end CriticalFK.P08
