import CriticalFK.P25Green
import IGBlueprint.Lib.N51_1FinKrnFld
import InteractingSLE.GFF.LocalSets.Projection
import InteractingSLE.Spec.Sec7.LocalExtDCov

/-! P25: the Green energy of a test on an open part of the half-plane is bounded by its weighted
square integral over that part (also for tests which cross the boundary of the part). -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory TopologicalSpace
open scoped ENNReal RealInnerProductSpace
open QuantumZipper (H zeroGFFTestCov zeroSpace)
open LQGMetric (DistOn TestOn)
open InteractingSLE InteractingSLE.GFF InteractingSLE.LocalSets
namespace CriticalFK.P25

abbrev HT := TestOn upperHalfPlaneOpens

/-- The constant of the bound. -/
def cH : ℝ := (2 * Real.pi) ^ 3
theorem cH_pos : 0 < cH := by unfold cH; positivity

theorem green_half (φ : HT) : zeroGFFTestCov H φ φ ≤ cH * ∫ z : ℂ, (φ z * ‖z‖) ^ 2 :=
  IGBlueprint.Lib.N51_1Fin.Krn.green_half φ

theorem ne_zero_of_H {z : ℂ} (hz : z ∈ H) : z ≠ 0 := fun h => by
  have : (0 : ℝ) < z.im := hz
  rw [h] at this; exact lt_irrefl _ this

theorem sq_le_green {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H) (φ : HT) {f : ℂ → ℝ}
    (hf : f ∈ zeroSpace D) (hE : 0 < energyC f) :
    (∫ z, φ z * f z) ^ 2 ≤ zeroGFFTestCov D φ φ * energyC f := by
  have h := ofReal_zeroGFFTestCov_eq_iSup hD hDH φ
  have h1 : ENNReal.ofReal ((∫ z, φ z * f z) ^ 2 / energyC f) ≤
      ENNReal.ofReal (zeroGFFTestCov D φ φ) := by
    rw [h]
    exact le_iSup₂_of_le (f := fun f (_ : f ∈ {f | f ∈ zeroSpace D ∧ 0 < energyC f}) =>
      ENNReal.ofReal ((∫ z, φ z * f z) ^ 2 / energyC f)) f ⟨hf, hE⟩ le_rfl
  rwa [ENNReal.ofReal_le_ofReal_iff (zeroGFFTestCov_self_nonneg hD hDH φ), div_le_iff₀ hE] at h1

/-- Hardy's inequality for test functions of the half-plane. -/
theorem hardy {f : ℂ → ℝ} (hf : f ∈ zeroSpace H) (hE : 0 < energyC f) :
    ∫ z : ℂ, (f z / ‖z‖) ^ 2 ≤ cH * energyC f := by
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z : ℂ => f z / ‖z‖ ^ 2 := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport f
    · exact hf.1.contDiffAt.div ((contDiff_norm_sq ℝ).contDiffAt)
        (pow_ne_zero 2 (norm_ne_zero_iff.2 (ne_zero_of_H (hf.2.2 hz))))
    · have : (fun z : ℂ => f z / ‖z‖ ^ 2) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with w hw
        simp [hw]
      exact contDiffAt_const.congr_of_eventuallyEq this
  have ht : tsupport (fun z : ℂ => f z / ‖z‖ ^ 2) ⊆ tsupport f :=
    closure_mono fun z hz => Function.mem_support.2 fun h =>
      (Function.mem_support.1 hz) (by simp [h])
  let ψ : HT := ⟨fun z => f z / ‖z‖ ^ 2, hs, hf.2.1.of_isClosed_subset (isClosed_tsupport _) ht,
    ht.trans hf.2.2⟩
  set I := ∫ z : ℂ, (f z / ‖z‖) ^ 2 with hI
  have e1 : ∫ z : ℂ, (ψ z * ‖z‖) ^ 2 = I := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show (f z / ‖z‖ ^ 2 * ‖z‖) ^ 2 = (f z / ‖z‖) ^ 2
    by_cases hz : ‖z‖ = 0
    · simp [hz]
    · congr 1; field_simp
  have e2 : ∫ z, ψ z * f z = I := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show f z / ‖z‖ ^ 2 * f z = (f z / ‖z‖) ^ 2
    ring
  have hI0 : 0 ≤ I := integral_nonneg fun z => sq_nonneg _
  have h1 := sq_le_green QuantumZipper.isOpen_H subset_rfl ψ hf hE
  have h2 := green_half ψ
  rw [e1] at h2
  rw [e2] at h1
  have h3 : I ^ 2 ≤ cH * I * energyC f := h1.trans (by gcongr)
  rcases hI0.eq_or_lt with h0 | h0
  · rw [← h0]; exact (mul_pos cH_pos hE).le
  · nlinarith

theorem cs_two (φ : HT) : HasCompactSupport fun z : ℂ => (φ z * ‖z‖) ^ 2 := by
  refine φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (closure_mono fun z hz =>
    Function.mem_support.2 fun h => (Function.mem_support.1 hz) ?_)
  have h' : φ z = 0 := h
  simp [h']

theorem integrable_wt (φ : HT) : Integrable fun z : ℂ => (φ z * ‖z‖) ^ 2 :=
  ((φ.continuous.mul continuous_norm).pow 2).integrable_of_hasCompactSupport (cs_two φ)

theorem memLp_wt {g : ℂ → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) (D : Set ℂ) :
    MemLp g (ENNReal.ofReal 2) (volume.restrict D) := by
  have h : MemLp g 2 (volume.restrict D) := (hg.memLp_of_hasCompactSupport hs).restrict D
  rwa [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp] at h

theorem cs_mul {D : Set ℂ} {u v : ℂ → ℝ} (hu : MemLp u (ENNReal.ofReal 2) (volume.restrict D))
    (hv : MemLp v (ENNReal.ofReal 2) (volume.restrict D)) :
    |∫ z in D, u z * v z| ≤ √(∫ z in D, u z ^ 2) * √(∫ z in D, v z ^ 2) := by
  have hCS := integral_mul_norm_le_Lp_mul_Lq (μ := volume.restrict D)
    (Real.HolderConjugate.two_two) hu hv
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← Real.sqrt_eq_rpow] at hCS
  refine (abs_integral_le_integral_abs).trans (le_trans (le_of_eq ?_) hCS)
  simp only [abs_mul]

/-- The bound for an open part. -/
theorem green_le {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H) (φ : HT) :
    zeroGFFTestCov D φ φ ≤ cH * ∫ z in D, (φ z * ‖z‖) ^ 2 := by
  have h0 : 0 ≤ ∫ z in D, (φ z * ‖z‖) ^ 2 := integral_nonneg fun z => sq_nonneg _
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg cH_pos.le h0),
    ofReal_zeroGFFTestCov_eq_iSup hD hDH φ]
  refine iSup₂_le fun f hf => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨hf, hE⟩ := hf
  have hfH : f ∈ zeroSpace H := ⟨hf.1, hf.2.1, hf.2.2.trans hDH⟩
  rw [div_le_iff₀ hE]
  have hc : Continuous fun z : ℂ => f z / ‖z‖ := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport f
    · exact hf.1.continuous.continuousAt.div continuous_norm.continuousAt
        (norm_ne_zero_iff.2 (ne_zero_of_H (hfH.2.2 hz)))
    · have : (fun z : ℂ => f z / ‖z‖) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with w hw
        simp [hw]
      exact continuousAt_const.congr this.symm
  have hsupp : HasCompactSupport fun z : ℂ => f z / ‖z‖ :=
    hf.2.1.of_isClosed_subset (isClosed_tsupport _) (closure_mono fun z hz =>
      Function.mem_support.2 fun h => (Function.mem_support.1 hz) (by simp [h]))
  have hL1 := memLp_wt (φ.continuous.mul continuous_norm)
    (φ.hasCompactSupport.mul_right (f' := fun z : ℂ => ‖z‖)) D
  have hL2 := memLp_wt hc hsupp D
  have e : ∫ z, φ z * f z = ∫ z in D, (φ z * ‖z‖) * (f z / ‖z‖) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport fun h' => hz (hf.2.2 h'), mul_zero]]
    refine setIntegral_congr_fun hD.measurableSet fun z hz => ?_
    have := norm_ne_zero_iff.2 (ne_zero_of_H (hDH hz))
    show φ z * f z = _
    field_simp
  have h1 : |∫ z, φ z * f z| ≤ √(∫ z in D, (φ z * ‖z‖) ^ 2) * √(∫ z in D, (f z / ‖z‖) ^ 2) := by
    rw [e]; exact cs_mul hL1 hL2
  have h2 : ∫ z in D, (f z / ‖z‖) ^ 2 ≤ cH * energyC f := by
    refine (setIntegral_le_integral ?_ (Eventually.of_forall fun z => sq_nonneg _)).trans
      (hardy hfH hE)
    have hi := (hc.memLp_of_hasCompactSupport (p := 2) (μ := volume) hsupp).integrable_sq
    exact hi
  have h3 : 0 ≤ ∫ z in D, (f z / ‖z‖) ^ 2 := integral_nonneg fun z => sq_nonneg _
  calc (∫ z, φ z * f z) ^ 2 = |∫ z, φ z * f z| ^ 2 := (sq_abs _).symm
    _ ≤ (√(∫ z in D, (φ z * ‖z‖) ^ 2) * √(∫ z in D, (f z / ‖z‖) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = (∫ z in D, (φ z * ‖z‖) ^ 2) * ∫ z in D, (f z / ‖z‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h0, Real.sq_sqrt h3]
    _ ≤ (∫ z in D, (φ z * ‖z‖) ^ 2) * (cH * energyC f) := by gcongr
    _ = _ := by ring

/-- `|√G(φ) − √G(ψ)| ≤ √G(φ − ψ)`. -/
theorem sqrt_green_sub_le {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H) (φ ψ : HT) :
    |√(zeroGFFTestCov D φ φ) - √(zeroGFFTestCov D ψ ψ)| ≤
      √(zeroGFFTestCov D (φ - ψ : HT) (φ - ψ : HT)) := by
  simp only [zeroGFFTestCov_eq_inner_covVec hD hDH, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _), covVec_sub hD hDH]
  exact abs_norm_sub_norm_le _ _

/-- Dominated convergence for Green energies. -/
theorem tendsto_green {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H) (φ : HT) (φs : ℕ → HT)
    (hle : ∀ n z, |φ z - φs n z| ≤ |φ z|)
    (hlim : ∀ᵐ z ∂volume.restrict D, Tendsto (fun n => φs n z) atTop (𝓝 (φ z))) :
    Tendsto (fun n => zeroGFFTestCov D (φ - φs n : HT) (φ - φs n : HT)) atTop (𝓝 0) ∧
    Tendsto (fun n => zeroGFFTestCov D (φs n) (φs n)) atTop (𝓝 (zeroGFFTestCov D φ φ)) := by
  have h1 : Tendsto (fun n => ∫ z in D, ((φ z - φs n z) * ‖z‖) ^ 2) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := volume.restrict D)
      (F := fun n z => ((φ z - φs n z) * ‖z‖) ^ 2) (f := fun _ => (0 : ℝ))
      (fun z => (φ z * ‖z‖) ^ 2)
      (fun n => (((φ.continuous.sub (φs n).continuous).mul continuous_norm).pow
        2).aestronglyMeasurable) ((integrable_wt φ).restrict)
      (fun n => Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow, mul_pow]
        exact mul_le_mul_of_nonneg_right (sq_le_sq.2 (hle n z)) (sq_nonneg _))
      (hlim.mono fun z hz => by
        have : Tendsto (fun n => ((φ z - φs n z) * ‖z‖) ^ 2) atTop
            (𝓝 (((φ z - φ z) * ‖z‖) ^ 2)) :=
          ((tendsto_const_nhds.sub hz).mul_const _).pow 2
        simpa using this)
    simpa using this
  have h2 : Tendsto (fun n => zeroGFFTestCov D (φ - φs n : HT) (φ - φs n : HT)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => zeroGFFTestCov_self_nonneg hD hDH _)
      (fun n => green_le hD hDH (φ - φs n)) ?_
    simpa using h1.const_mul cH
  refine ⟨h2, ?_⟩
  have h3 : Tendsto (fun n => √(zeroGFFTestCov D (φs n) (φs n))) atTop
      (𝓝 √(zeroGFFTestCov D φ φ)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
      (by simpa using (Real.continuous_sqrt.tendsto _).comp h2)
    rw [dist_comm, Real.dist_eq]
    exact sqrt_green_sub_le hD hDH φ (φs n)
  have h4 := h3.pow 2
  simpa only [Real.sq_sqrt (zeroGFFTestCov_self_nonneg hD hDH _)] using h4

end CriticalFK.P25
