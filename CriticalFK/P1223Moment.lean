import CriticalFK.P1223Strip
import CriticalFK.P1223Kernel
import IGBlueprint.Lib.N79_1PosFrmBox

/-! P1223: the mean of the integral of the field over the smoothed quadrants of a thin box. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open LQGMetric QuantumZipper QuantumZipper.K3
open scoped ENNReal
namespace CriticalFK.P1223

theorem norm_kt_le {w m : ℝ} (hw : 0 < w) (hm : 0 < m) (N : ℕ) (q : ℂ) :
    ‖zbRiesz hWin (kt hw hm N q)‖ ≤
      2 * Real.sqrt (Real.pi * ((N : ℝ) + 2) ^ 4) * Real.sqrt (w ^ 3) := by
  have h := norm_zbRiesz_box_le (R := (N : ℝ) + 2) (a := (N + 2) * w) (by positivity)
    (by positivity) (kt hw hm N q) fun z => by
      rw [kt_apply, abs_of_nonneg (ker_mem w N m q z).1]
      by_cases hz : z ∈ KK w N m
      · have h : z.re ∈ Icc (-((N : ℝ) + 2)) (N + 2) ∧ z.im ∈ Icc (1 / m) (((N : ℝ) + 2) * w) := hz
        rw [bI_of_mem h.1 ⟨(by positivity : (0 : ℝ) ≤ 1 / m).trans h.2.1, h.2.2⟩]
        exact (ker_mem w N m q z).2
      · rw [ker_zero hw hm q z hz]
        exact bI_nonneg _ _ _
  refine h.trans (le_of_eq ?_)
  rw [mul_assoc 2 (Real.sqrt _) (Real.sqrt _), ← Real.sqrt_mul (by positivity)]
  congr 2
  ring

theorem lintegral_kt_le {w m : ℝ} (hw : 0 < w) (hm : 0 < m) (N : ℕ) (q : ℂ) :
    ∫⁻ k, ‖k (kt hw hm N q)‖ₑ ∂gffLaw hWin (fun _ => 0) ≤
      ENNReal.ofReal (2 * Real.sqrt (Real.pi * ((N : ℝ) + 2) ^ 4) * Real.sqrt (w ^ 3)) := by
  have : IsProbabilityMeasure (gffLaw hWin fun _ => (0 : ℝ)) :=
    Lib.N25_2.isProbabilityMeasure_gffLaw Lib.N37_3.hWin_adm locallyIntegrableOn_zero
  rw [← eLpNorm_one_eq_lintegral_enorm]
  refine (eLpNorm_le_eLpNorm_of_exponent_le one_le_two
    (measurable_distOn_apply _).aestronglyMeasurable).trans ?_
  rw [Lib.N37_3Ob.eLpNorm_eval]
  exact ENNReal.ofReal_le_ofReal (norm_kt_le hw hm N q)

/-- The lower limit of the integrals over the corners. -/
def Y {w : ℝ} (hw : 0 < w) (N : ℕ) (k : HField) : ℝ≥0∞ :=
  liminf (fun j : ℕ => ∫⁻ q in box w N, ‖k (kt hw (by positivity : (0 : ℝ) < (j : ℝ) + 1) N q)‖ₑ)
    atTop

theorem measurable_int {w m : ℝ} (hw : 0 < w) (hm : 0 < m) (N : ℕ) :
    Measurable fun k : HField => ∫⁻ q in box w N, ‖k (kt hw hm N q)‖ₑ :=
  Measurable.lintegral_prod_left' (f := fun p : ℂ × HField => ‖p.2 (kt hw hm N p.1)‖ₑ)
    (measurable_kt hw hm).enorm

theorem measurable_Y {w : ℝ} (hw : 0 < w) (N : ℕ) : Measurable (Y hw N) :=
  Measurable.liminf fun _ => measurable_int hw _ N

/-- The constant of the mean. -/
def cN (N : ℕ) : ℝ := 2 * Real.sqrt (Real.pi * ((N : ℝ) + 2) ^ 4) * (2 * N * N)

theorem cN_nonneg (N : ℕ) : 0 ≤ cN N := by unfold cN; positivity

/-- **The mean is of order `w ^ (5/2)`.** -/
theorem lintegral_Y_le {w : ℝ} (hw : 0 < w) (N : ℕ) :
    ∫⁻ k, Y hw N k ∂gffLaw hWin (fun _ => 0) ≤ ENNReal.ofReal (cN N * (w * Real.sqrt (w ^ 3))) := by
  have : IsProbabilityMeasure (gffLaw hWin fun _ => (0 : ℝ)) :=
    Lib.N25_2.isProbabilityMeasure_gffLaw Lib.N37_3.hWin_adm locallyIntegrableOn_zero
  refine (lintegral_liminf_le fun _ => measurable_int hw _ N).trans ?_
  refine (liminf_le_liminf (Eventually.of_forall fun j => ?_)).trans_eq
    (liminf_const (f := (atTop : Filter ℕ)) _)
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  rw [lintegral_lintegral_swap (f := fun (k : HField) (q : ℂ) => ‖k (kt hw hj N q)‖ₑ)
    ((measurable_kt hw hj).enorm.comp measurable_swap).aemeasurable]
  refine (lintegral_mono fun q => lintegral_kt_le hw hj N q).trans ?_
  rw [setLIntegral_const, box, IGBlueprint.Lib.N79_1Pos.Frm.vol_box, Real.volume_Icc,
    Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [cN]
  ring

end CriticalFK.P1223
