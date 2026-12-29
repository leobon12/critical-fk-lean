import CriticalFK.P209Cut
import CriticalFK.P209SideId
import IGBlueprint.Lib.N21_3Clopen
import IGBlueprint.Lib.N21_2FinWP

/-! P209: the conditional value at the wall and at its parent differ by the phase of the gap. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical

namespace CriticalFK.P209
open S10 P202

section
variable {J : AuxiliaryField} (hJ : Nice J) {W P : Wall} (hW : Occurs (walls false J) W)
  (hP : Occurs (walls true J) P) {s t : Side} (hE : Enc (walls true J) W s P t) {φ : PlaneTest}
  (hφ : tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow W s))
include hJ hW hP hE hφ

theorem ld_green : greenCov (points (offL (sideWindow W s) (ld J s t W P))) φ φ =
    greenCov (points (offL (sideWindow P t) (lyr J P t))) φ φ := by
  have hWv := valid_of (hJ.valid false) hW
  have hNC : ∀ V, Occurs (walls true J) V → NoCrossing W V := fun V hV => hJ.noCross W V hW hV
  have h1 := enc_trace (hJ.valid true) hWv hP hE hNC
  set C := offL (sideWindow W s) (ld J s t W P) with hC
  set O := offL (sideWindow P t) (lyr J P t) with hO
  have eC : points C = pt ⁻¹' (W.side s ∩ hol (walls true J) P t) := ld_off hJ hW hP hE
  have eO : points O = pt ⁻¹' hol (walls true J) P t := points_off hJ hP t
  have hCO : points C ⊆ points O := by rw [eC, eO]; exact preimage_mono inter_subset_right
  have hd : points O \ points C = pt ⁻¹' (W.side s.opp ∩ hol (walls true J) P t) := by
    rw [eC, eO]
    ext z
    constructor
    · rintro ⟨h2, h3⟩
      have h4 : pt z ∈ W.side s ∪ W.side s.opp := by
        rw [(sides hWv s).union]; exact fun h => disjoint_left.1 h1 h h2
      exact ⟨h4.resolve_left fun h => h3 ⟨h, h2⟩, h2⟩
    · rintro ⟨h2, h3⟩
      exact ⟨h3, fun h => (sides hWv s).disj.le_bot ⟨h.1, h2⟩⟩
  have hdo : IsOpen (points O \ points C) := by
    rw [hd]
    exact ((side_open hWv s.opp).inter (hol_open (hJ.valid true))).preimage hcoe.continuous
  have hz : ∀ z ∉ points C, (O : Set ℂ).indicator (φ : ℂ → ℝ) z = 0 := by
    intro z hz
    by_cases hzO : z ∈ points O
    · rw [indicator_of_mem (show z ∈ (O : Set ℂ) from hzO)]
      refine image_eq_zero_of_notMem_tsupport fun h => hz ?_
      have h5 := hφ h
      rw [points_sideWindow hWv] at h5
      rw [eO] at hzO; rw [eC]
      exact ⟨h5, hzO⟩
    · exact indicator_of_notMem hzO _
  have k1 : greenCov (points O) φ φ = QuantumZipper.zeroGFFTestCov (O : Set ℂ) ((O : Set ℂ).indicator φ) ((O : Set ℂ).indicator φ) :=
    (InteractingSLE.GFF.zeroGFFTestCov_indicator O φ.continuous φ.hasCompactSupport φ.continuous φ.hasCompactSupport).symm
  have k2 := Lib.N21_3.zeroGFFTestCov_eq_of_isClopen_general C.isOpen hCO hdo hz
  have k3 : (O : Set ℂ).indicator (φ : ℂ → ℝ) = (C : Set ℂ).indicator φ := by
    funext z
    by_cases h : z ∈ points C
    · rw [indicator_of_mem (show z ∈ (C : Set ℂ) from h), indicator_of_mem (show z ∈ (O : Set ℂ) from hCO h)]
    · rw [hz z h, indicator_of_notMem (show z ∉ (C : Set ℂ) from h)]
  rw [k1]
  refine Eq.trans ?_ k2.symm
  rw [k3]
  exact (InteractingSLE.GFF.zeroGFFTestCov_indicator C φ.continuous φ.hasCompactSupport φ.continuous φ.hasCompactSupport).symm

theorem ld_int : ∫ z, layerMean (sideWindow W s) (ld J s t W P) z * φ z =
    (∫ z, layerMean (sideWindow P t) (lyr J P t) z * φ z) + gap J W P * mass φ := by
  have hWv := valid_of (hJ.valid false) hW
  have hi : Integrable (φ : ℂ → ℝ) := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hm : Integrable fun z => layerMean (sideWindow P t) (lyr J P t) z * φ z := by
    refine hi.bdd_mul (c := |P.datum t| + |2 * heightGap| + |2 * heightGap|)
      (measurable_layerMean_z _ _).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    exact abs_layerMean_le (hJ.side true P hP t).label z
  unfold mass
  rw [← integral_const_mul, ← integral_add hm (hi.const_mul _)]
  refine integral_congr_ae ?_
  have h0 := measure_eq_zero_iff_ae_notMem.1 (ld_null hJ hW hP hE)
  filter_upwards [h0] with z hz
  by_cases hzD : z ∈ points (sideWindow W s)
  · have h1 : pt z ∈ W.side s ∩ hol (walls true J) P t := by
      have h2 : z ∈ points (offL (sideWindow W s) (ld J s t W P)) := by
        rw [points_offL]; exact ⟨hzD, fun h => hz ⟨h, hzD⟩⟩
      rwa [ld_off hJ hW hP hE] at h2
    rw [ld_mean hJ hW hP hE h1, add_mul]
  · have h1 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hzD (hφ h)
    rw [h1]; simp

/-- **The two values.** -/
theorem ld_LP : LP s φ (W, ld J s t W P) = cis (gap J W P * mass φ) * LP t φ (P, lyr J P t) := by
  have hWv := valid_of (hJ.valid false) hW
  have hPv := valid_of (hJ.valid true) hP
  unfold LP
  simp only [sw_eq hWv, sw_eq hPv]
  rw [ld_green hJ hW hP hE hφ, ld_int hJ hW hP hE hφ, Lib.N21_2Fin.cis_charGaussian]
end

end CriticalFK.P209
