import CriticalFK.F03SectorGeometry
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

def sectorArc (z : ℂ) (u : ℝ) : ℂ :=
  (‖z‖ : ℂ) * Complex.exp ((u * z.arg : ℝ) * Complex.I)

lemma sectorArc_zero (z : ℂ) : sectorArc z 0 = (‖z‖ : ℂ) := by simp [sectorArc]

lemma sectorArc_one (z : ℂ) : sectorArc z 1 = z := by
  simpa only [sectorArc, one_mul] using Complex.norm_mul_exp_arg_mul_I z

lemma norm_sectorArc (z : ℂ) (u : ℝ) : ‖sectorArc z u‖ = ‖z‖ := by
  simp [sectorArc, norm_mul, Complex.norm_exp, Complex.mul_re, abs_of_nonneg (norm_nonneg z)]

lemma sectorArc_hasDerivAt (z : ℂ) (u : ℝ) :
    HasDerivAt (sectorArc z) (((z.arg : ℂ) * Complex.I) * sectorArc z u) u := by
  have h := ((((hasDerivAt_id u).mul_const z.arg).ofReal_comp).mul_const Complex.I).cexp.const_mul
    (‖z‖ : ℂ)
  convert! h using 1
  simp only [id_eq, one_mul]
  unfold sectorArc
  ring

lemma sectorArc_mem {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ∈ slitSector ε)
    {u : ℝ} (hu : u ∈ Icc 0 1) : sectorArc z u ∈ slitSector ε := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz.1
  have harg : |u * z.arg| ≤ |z.arg| := by
    rw [abs_mul, abs_of_nonneg hu.1]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (abs_nonneg z.arg)]
  have hθ : u * z.arg ∈ Ioc (-π) π := by
    have hlt : |u * z.arg| < π := lt_of_le_of_lt harg (by linarith [hz.2])
    exact ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩
  have he : (sectorArc z u).arg = u * z.arg := by
    rw [sectorArc, Complex.arg_real_mul _ hr, Complex.arg_exp]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    exact (toIocMod_eq_self Real.two_pi_pos).mpr (by
      convert! hθ using 1 <;> ring)
  refine ⟨?_, ?_⟩
  · intro h
    have hn := norm_sectorArc z u
    rw [h, norm_zero] at hn
    exact hr.ne' hn.symm
  · rw [he]
    exact harg.trans_lt hz.2

/-- A logarithmic derivative bound controls motion along a fixed-radius sector arc. -/
theorem sectorArc_displacement_bound {f : ℂ → ℂ} {ε R C : ℝ}
    (hε : 0 < ε) (hC : 0 ≤ C)
    (hf : ∀ z ∈ smallSector ε R, DifferentiableAt ℂ f z)
    (hb : ∀ z ∈ smallSector ε R, ‖z‖ * ‖deriv f z‖ ≤ C)
    {z : ℂ} (hz : z ∈ smallSector ε R) :
    ‖f z - f (‖z‖ : ℂ)‖ ≤ π * C := by
  have hmem (u : ℝ) (hu : u ∈ Icc 0 1) : sectorArc z u ∈ smallSector ε R := by
    refine ⟨sectorArc_mem hε hz.1 hu, ?_⟩
    have hr := hz.2
    simpa only [Metric.mem_ball, dist_zero_right, norm_sectorArc] using hr
  have hd (u : ℝ) (hu : u ∈ Icc 0 1) :
      HasDerivAt (fun u => f (sectorArc z u))
        ((((z.arg : ℂ) * Complex.I) * sectorArc z u) * deriv f (sectorArc z u)) u := by
    simpa only [Function.comp_def, smul_eq_mul] using
      ((hf _ (hmem u hu)).hasDerivAt).scomp u (sectorArc_hasDerivAt z u)
  have hnorm (u : ℝ) (hu : u ∈ Icc 0 1) :
      ‖(((z.arg : ℂ) * Complex.I) * sectorArc z u) * deriv f (sectorArc z u)‖ ≤ π * C := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
      mul_one, norm_sectorArc]
    have hbound := hb _ (hmem u hu)
    rw [norm_sectorArc] at hbound
    calc
      _ = |z.arg| * (‖z‖ * ‖deriv f (sectorArc z u)‖) := by ring
      _ ≤ |z.arg| * C := mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
      _ ≤ π * C := mul_le_mul_of_nonneg_right (by linarith [hz.1.2]) hC
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun u hu => (hd u hu).hasDerivWithinAt)
    (fun u hu => hnorm u (Ico_subset_Icc_self hu)) 1 (show (1 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
  simpa only [sectorArc_one, sectorArc_zero, sub_zero, mul_one] using h

end CriticalFK.F03
