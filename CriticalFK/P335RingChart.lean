import CriticalFK.P30RingEL3
import CriticalFK.P335Chart

/-! P335: the continuous radial family and its conformal rectangle chart. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P335
open CriticalFK.S15 CriticalFK.P30

variable {L : ℝ} {h : ℂ → ℂ} {D Γa Γb : Set ℂ}

def ringZ (L s : ℝ) (t : Time) : ℂ :=
  ((-L + t * L : ℝ) : ℂ) + ((s * (2 * Real.pi) : ℝ) : ℂ) * Complex.I

theorem ringZ_mem (hL : 0 < L) (s : ℝ) (t : Time) :
    Complex.exp (ringZ L s t) ∈ cann (Real.exp (-L)) := by
  constructor
  · rw [Complex.norm_exp]; apply Real.exp_le_exp.2
    simp only [ringZ, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero]
    nlinarith [t.2.1]
  · rw [Complex.norm_exp]; apply Real.exp_le_one_iff.2
    simp only [ringZ, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero]
    nlinarith [t.2.2]

def ringRay (H : RingPar L h D Γa Γb) (s : ℝ) : Curve ℂ :=
  ⟨fun t => h (Complex.exp (ringZ L s t)),
    H.cont.comp_continuous (by unfold ringZ; fun_prop) (ringZ_mem H.pos s)⟩

theorem continuous_ringRay (H : RingPar L h D Γa Γb) : Continuous (ringRay H) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact H.cont.comp_continuous (by unfold ringZ; fun_prop)
    (fun q => ringZ_mem H.pos q.1 q.2)

theorem ringRay_through (H : RingPar L h D Γa Γb) (s : ℝ) :
    ringRay H s ∈ crossingFamily D Γa Γb := by
  have hn : ∀ t : Time, ‖Complex.exp (ringZ L s t)‖ = Real.exp (-L + t * L) :=
    fun t => by rw [Complex.norm_exp]; simp [ringZ]
  refine ⟨H.inner _ ?_, H.outer _ ?_, fun t h0 h1 => H.bij.mapsTo ?_⟩
  · rw [hn]; simp
  · rw [hn]; simp
  · constructor
    · rw [hn]; exact Real.exp_lt_exp.2 (by nlinarith [H.pos])
    · rw [hn]; exact Real.exp_lt_one_iff.2 (by nlinarith [H.pos])

theorem ring_exp_mem {z : ℂ} (hz : z ∈ strip L 0 (0 + 2 * Real.pi)) :
    Complex.exp z ∈ ann (Real.exp (-L)) := exp_mem_ann hz.1

def ringChart (H : RingPar L h D Γa Γb) :
    ConfChart volume volume (strip L 0 (0 + 2 * Real.pi))
      ((h ∘ Complex.exp) '' strip L 0 (0 + 2 * Real.pi)) :=
  holoChart (isOpen_strip _ _ _)
    (H.diff.comp Complex.differentiable_exp.differentiableOn (fun _ => ring_exp_mem))
    (H.bij.injOn.comp (injOn_exp_strip L 0) (fun _ => ring_exp_mem))

theorem ringZ_seg (L s : ℝ) (t : Time) :
    seg ((⟨-L, 0⟩ : ℂ) + s • (⟨0, 2 * Real.pi⟩ : ℂ)) (⟨L, 0⟩ : ℂ) t =
      ringZ L s t := by
  rw [seg_apply]; apply Complex.ext <;> simp [ringZ]

theorem ringChart_corr (H : RingPar L h D Γa Γb) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (ringChart H).Corr
      (seg ((⟨-L, 0⟩ : ℂ) + s • (⟨0, 2 * Real.pi⟩ : ℂ)) (⟨L, 0⟩ : ℂ))
      (ringRay H s) := by
  intro t h0 h1
  have hz : ringZ L s t ∈ strip L 0 (0 + 2 * Real.pi) := by
    have hp := Real.pi_pos
    have hL := H.pos
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [ringZ, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, zero_add,
      sub_self, add_zero] <;> nlinarith [hs.1, hs.2]
  rw [ringZ_seg]
  refine ⟨hz, ?_⟩
  exact (holoChart_g (f := h ∘ Complex.exp) _ _ _ hz).symm

theorem ring_strip_subset (hL : 0 < L) :
    strip L 0 (0 + 2 * Real.pi) ⊆
      (fun z : ℂ => (⟨-L, 0⟩ : ℂ) +
        (z.re • (⟨0, 2 * Real.pi⟩ : ℂ) + z.im • (⟨L, 0⟩ : ℂ))) ''
        (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) := by
  intro z hz
  have hp : 0 < 2 * Real.pi := by positivity
  refine ⟨⟨z.im / (2 * Real.pi), (z.re + L) / L⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · exact div_nonneg hz.2.1.le hp.le
  · apply (div_le_iff₀ hp).2; linarith [hz.2.2]
  · apply (le_div_iff₀ hL).2; linarith [hz.1.1]
  · apply (div_le_iff₀ hL).2; linarith [hz.1.2]
  · apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    · rw [div_mul_cancel₀ _ hL.ne']; ring
    · rw [div_mul_cancel₀ _ hp.ne']; ring

theorem ring_chart_volume_lt_top (H : RingPar L h D Γa Γb) :
    volume ((h ∘ Complex.exp) '' strip L 0 (0 + 2 * Real.pi)) < ∞ := by
  apply (measure_mono (show (h ∘ Complex.exp) '' strip L 0 (0 + 2 * Real.pi) ⊆
    h '' cann (Real.exp (-L)) from ?_)).trans_lt
    ((isCompact_cann _).image_of_continuousOn H.cont).measure_lt_top
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨Complex.exp z, ⟨(ring_exp_mem hz).1.le, (ring_exp_mem hz).2.le⟩, rfl⟩

theorem ring_crs (L : ℝ) :
    crs (⟨0, 2 * Real.pi⟩ : ℂ) (⟨L, 0⟩ : ℂ) = -(2 * Real.pi * L) := by
  simp [crs]

theorem ring_coefficient (hL : 0 < L) :
    ‖(⟨L, 0⟩ : ℂ)‖ₑ / ENNReal.ofReal |crs (⟨0, 2 * Real.pi⟩ : ℂ) (⟨L, 0⟩ : ℂ)| =
      ENNReal.ofReal (1 / (2 * Real.pi)) := by
  have hn : ‖(⟨L, 0⟩ : ℂ)‖ₑ = ENNReal.ofReal L := by
    rw [← ofReal_norm_eq_enorm]
    change ENNReal.ofReal ‖(L : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
  rw [hn, ring_crs, abs_neg, abs_of_pos (by positivity),
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  field_simp

theorem ring_density_energy_le (H : RingPar L h D Γa Γb) :
    energy volume (chartDensity (ringChart H) (ENNReal.ofReal (1 / (2 * Real.pi)))) ≤
      ENNReal.ofReal (L / (2 * Real.pi)) := by
  rw [energy_chartDensity]
  calc ENNReal.ofReal (1 / (2 * Real.pi)) ^ 2 * volume (strip L 0 (0 + 2 * Real.pi)) ≤
      ENNReal.ofReal (1 / (2 * Real.pi)) ^ 2 * ENNReal.ofReal (L * (2 * Real.pi)) := by
        gcongr
        simpa using volume_strip_le H.pos.le (a := 0) (b := 0 + 2 * Real.pi)
    _ = _ := by
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      <;> ring

end CriticalFK.P335
