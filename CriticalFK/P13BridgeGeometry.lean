import CriticalFK.P13Wiener
import CriticalFK.ST3Loops

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical

namespace CriticalFK.P13
open ST3

def bridgeC (z : ℂ) (t : ℝ) (w : C(ℝ≥0, ℂ)) (s : ℝ) : ℂ :=
  z + (Real.sqrt t : ℂ) * (w s.toNNReal - w 0 - (s : ℂ) * (w 1 - w 0))

lemma sphere_dist_complex_le (z w : ℂ) :
    dist (OnePoint.some z : Sphere) (OnePoint.some w) ≤ Real.pi * ‖z - w‖ := by
  apply (IGBlueprint.Lib.CurveBorel.sdist_le_pi_mul _ _).trans
  apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
  change ‖z - w‖ / (Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2)) ≤ ‖z - w‖
  apply div_le_self (norm_nonneg _)
  have hz : 1 ≤ Real.sqrt (1 + ‖z‖ ^ 2) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [sq_nonneg ‖z‖])
  have hw : 1 ≤ Real.sqrt (1 + ‖w‖ ^ 2) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [sq_nonneg ‖w‖])
  nlinarith

lemma bridgeC_bound (z : ℂ) (t : ℝ) (w : C(ℝ≥0, ℂ)) (s : ℝ) (hs : s ∈ Icc 0 1) :
    ‖bridgeC z t w s - z‖ ≤ Real.sqrt t * (4 * pathSize w) := by
  have h0 := norm_le_pathSize w 0 (by norm_num)
  have h1 := norm_le_pathSize w 1 le_rfl
  have hs' := norm_le_pathSize w s.toNNReal ((Real.toNNReal_le_iff_le_coe).mpr hs.2)
  have h10 : ‖w 1 - w 0‖ ≤ 2 * pathSize w := (norm_sub_le _ _).trans (by linarith)
  have h20 : ‖w s.toNNReal - w 0‖ ≤ 2 * pathSize w := (norm_sub_le _ _).trans (by linarith)
  have hb : ‖w s.toNNReal - w 0 - (s : ℂ) * (w 1 - w 0)‖ ≤ 4 * pathSize w := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    have hmul : s * ‖w 1 - w 0‖ ≤ 2 * pathSize w := by
      calc _ ≤ 1 * ‖w 1 - w 0‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
        _ ≤ _ := by simpa using h10
    linarith
  simp only [bridgeC, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg t)]
  exact mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg t)

lemma bridgeParam_continuous (z : ℂ) (t : ℝ) (w : C(ℝ≥0, ℂ)) :
    Continuous (AddCircle.liftIco (1 : ℝ) 0 (fun s => (OnePoint.some (bridgeC z t w s) : Sphere))) := by
  apply AddCircle.liftIco_zero_continuous
  · simp [bridgeC]
  · apply Continuous.continuousOn
    unfold bridgeC
    fun_prop

def bridgeParam (z : ℂ) (t : ℝ) (w : C(ℝ≥0, ℂ)) : ParametrizedLoop :=
  ⟨_, bridgeParam_continuous z t w⟩

lemma bridgeParam_eval (z : ℂ) (t : ℝ) (w : C(ℝ≥0, ℂ)) (s : ℝ)
    (hs : s ∈ Ico 0 1) : bridgeParam z t w (s : LoopCircle) = OnePoint.some (bridgeC z t w s) :=
  AddCircle.liftIco_zero_coe_apply (f := fun s => (OnePoint.some (bridgeC z t w s) : Sphere)) hs

lemma bridge_root_mem (z : ℂ) (t : ℝ) (w : C(ℝ≥0, ℂ)) :
    OnePoint.some z ∈ (loopOf (bridgeParam z t w)).trace := by
  rw [trace_loopOf]
  refine ⟨0, ?_⟩
  rw [← AddCircle.coe_zero, bridgeParam_eval _ _ _ _ (by norm_num)]
  simp [bridgeC]

lemma bridge_diameter_bound (z : ℂ) (t : ℝ) (w : C(ℝ≥0, ℂ)) :
    (loopOf (bridgeParam z t w)).diameter ≤ Real.sqrt t * (8 * Real.pi * pathSize w) := by
  have hb (s : LoopCircle) : dist (bridgeParam z t w s) (OnePoint.some z) ≤
      Real.pi * (Real.sqrt t * (4 * pathSize w)) := by
    let r := AddCircle.equivIco (1 : ℝ) 0 s
    have hr : (r : ℝ) ∈ Icc 0 1 := ⟨r.property.1, by simpa using r.property.2.le⟩
    exact (sphere_dist_complex_le (bridgeC z t w r) z).trans
      (mul_le_mul_of_nonneg_left (bridgeC_bound z t w r hr) Real.pi_pos.le)
  unfold Loop.diameter
  rw [trace_loopOf]
  apply Metric.diam_le_of_forall_dist_le (by positivity [pathSize_nonneg w])
  rintro x ⟨s, rfl⟩ y ⟨u, rfl⟩
  have hd := dist_triangle (bridgeParam z t w s) (OnePoint.some z) (bridgeParam z t w u)
  rw [dist_comm (OnePoint.some z)] at hd
  nlinarith [hb s, hb u]

lemma bridge_diameter_pos (z : ℂ) (t : ℝ) (ht : 0 < t) (w : C(ℝ≥0, ℂ))
    (hw : w (1 / 2) - w 0 - (1 / 2 : ℂ) * (w 1 - w 0) ≠ 0) :
    0 < (loopOf (bridgeParam z t w)).diameter := by
  have hx := bridge_root_mem z t w
  have hy : OnePoint.some (bridgeC z t w (1 / 2)) ∈ (loopOf (bridgeParam z t w)).trace := by
    rw [trace_loopOf]
    exact ⟨((1 / 2 : ℝ) : LoopCircle), bridgeParam_eval _ _ _ _ (by norm_num)⟩
  have hne : (OnePoint.some z : Sphere) ≠ OnePoint.some (bridgeC z t w (1 / 2)) := by
    intro he
    have he' : z = bridgeC z t w (1 / 2) := by simpa using he
    have hs : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
    have hhalf : (1 / 2 : ℝ).toNNReal = (1 / 2 : ℝ≥0) := by
      apply NNReal.eq
      norm_num [Real.toNNReal_of_nonneg]
    have hz : (Real.sqrt t : ℂ) * (w (1 / 2) - w 0 - (1 / 2 : ℂ) * (w 1 - w 0)) = 0 := by
      have h : z + (Real.sqrt t : ℂ) * (w (1 / 2) - w 0 - (1 / 2 : ℂ) * (w 1 - w 0)) = z := by
        simpa only [bridgeC, hhalf, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using he'.symm
      exact add_left_cancel (h.trans (add_zero z).symm)
    exact hw ((mul_eq_zero.mp hz).resolve_left hs)
  have hc : IsCompact (loopOf (bridgeParam z t w)).trace := by
    rw [trace_loopOf]
    exact isCompact_range (bridgeParam z t w).continuous
  exact (dist_pos.mpr hne).trans_le (Metric.dist_le_diam_of_mem hc.isBounded hx hy)

end CriticalFK.P13
