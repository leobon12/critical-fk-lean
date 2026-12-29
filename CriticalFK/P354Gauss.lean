import CriticalFK.P354Path
import CriticalFK.P354Potential
import MoT.S08KC

/-! P354: the centered bridge and the lateral field together are a Gaussian field; its shift by `f` with support in the slab. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P354
open MoT.S03F1 MoT.S03F3 MoT.S03J1

/-- The field of the centered bridge and of the lateral part. -/
def noiseField (T : ℝ≥0) (p : MoT.HalfPath × PlaneField) : S01.CylinderField := P50.fieldOf (noisePath T p.1) p.2

theorem measurable_noiseField (T : ℝ≥0) : Measurable (noiseField T) :=
  P50.measurable_fieldOf.comp (((measurable_noisePath T).comp measurable_fst).prodMk measurable_snd)

/-- Its covariance. -/
def kerS (T : ℝ≥0) (z w : ℂ) : ℝ := MoT.latC z w + covBr T (Real.log ‖z‖) (Real.log ‖w‖)

theorem ker_kerS {T : ℝ≥0} (hT : 0 < T) : Ker deletedPlane (kerS T) := by
  have H := gpath_noise hT
  refine ⟨fun z w => by unfold kerS; rw [(ker_latC deletedPlane).symm, H.symm], fun φ ψ => ?_⟩
  obtain ⟨C, hC0, hC⟩ := H.grow
  obtain ⟨M, R, hφ⟩ := test_bdf φ
  obtain ⟨M', R', hψ⟩ := test_bdf ψ
  have i1 : Integrable (fun p : ℂ × ℂ => covBr T (Real.log ‖p.1‖) (Real.log ‖p.2‖) * φ p.1 * ψ p.2) (volume.prod volume) := by
    refine ((hφ.log_int.mul_prod hψ.log_int).const_mul (C ^ 2)).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact (((H.cont.measurable.comp ((measurable_logn.comp measurable_fst).prodMk (measurable_logn.comp measurable_snd))).mul
        (hφ.meas.comp measurable_fst)).mul (hψ.meas.comp measurable_snd)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc _ ≤ C ^ 2 * ((1 + |Real.log ‖p.1‖|) * (1 + |Real.log ‖p.2‖|)) * |φ p.1| * |ψ p.2| := by
            gcongr; exact H.cov_le hC _ _
        _ = _ := by ring
  refine (((ker_latC deletedPlane).int φ ψ).add i1).congr (ae_of_all _ fun p => ?_)
  simp only [Pi.add_apply, kerS]; ring

theorem gauss_noise {T : ℝ≥0} (hT : 0 < T) :
    IsGauss deletedPlane (kerS T) (MoT.wiener.prod S01.lateralLaw) (noiseField T) := by
  have H := gpath_noise hT
  refine ⟨inferInstance, (measurable_noiseField T).aemeasurable, fun φ => ?_⟩
  obtain ⟨M, R, hR⟩ := test_bdf φ
  have e1 : ∀ p : MoT.HalfPath × PlaneField, cis (noiseField T p φ) =
      cis (∫ z, noisePath T p.1 (Real.log ‖z‖) * φ z) * cis (p.2 (asTest ⊤ φ)) := fun p => by
    have h1 : radFld deletedPlane (noisePath T p.1) φ = ∫ z, noisePath T p.1 (Real.log ‖z‖) * φ z :=
      MoT.S03F4.regular_eval (MoT.S03S2.loc_cont (P50.log_cont_deleted _)) φ
    have h2 : restrictField deletedPlane p.2 φ = p.2 (asTest ⊤ φ) := restrict_eval le_top _ _
    rw [← cis_add, add_comm, ← h1, ← h2]; rfl
  simp only [e1]
  rw [integral_prod_mul (fun w : MoT.HalfPath => cis (∫ z, noisePath T w (Real.log ‖z‖) * φ z))
    (fun Y : PlaneField => cis (Y (asTest ⊤ φ)))]
  have e2 : ∫ w, cis (∫ z, noisePath T w (Real.log ‖z‖) * φ z) ∂MoT.wiener =
      ∫ X : C(ℝ, ℝ), cis (∫ z, X (Real.log ‖z‖) * φ z) ∂(MoT.wiener.map (noisePath T)) :=
    (integral_map (measurable_noisePath T).aemeasurable (continuous_cis.measurable.comp
      (GPath.meas_int measurable_logn hR.meas)).aestronglyMeasurable).symm
  have e3 : ∫ Y : PlaneField, cis (Y (asTest ⊤ φ)) ∂S01.lateralLaw = charGaussian 0 (∫ z, ∫ w, MoT.latC z w * φ z * φ w) := by
    have h := MoT.S08K.lat_gauss.2 (asTest ⊤ φ)
    simp only [asTest_apply (le_top : deletedPlane ≤ ⊤)] at h
    exact h
  rw [e2, e3, H.char_int measurable_logn hR.meas hR.log_int]
  refine (charGaussian_mul _ _).trans ?_
  congr 1
  have i1 := H.int_cov (ν := (volume : Measure ℂ)) measurable_logn hR.meas hR.log_int
  have i2 := (ker_latC deletedPlane).int φ φ
  have i3 := (ker_kerS hT).int φ φ
  unfold pair
  rw [← integral_prod _ i1, ← integral_prod _ i2, ← integral_prod _ i3, ← integral_add i1 i2]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [kerS]; ring

theorem pot_kerS {T : ℝ≥0} (hT : 0 < T) (f : Test deletedPlane) (hs : ∀ w ∈ tsupport f, |Real.log ‖w‖| ≤ T) {z : ℂ}
    (hz : z ∈ points deletedPlane) : potT (kerS T) (dirTest f) z = f z := by
  obtain ⟨a, b, h⟩ := covBr_affine hT (Real.log ‖z‖)
  refine potential f ⟨a, b, fun w hw => ?_⟩
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 ((P50.mem_deleted z).1 hz)
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 ((P50.mem_deleted w).1 (f.tsupport_subset hw))
  rw [← h _ (hs w hw), ← logmax hz0 hw0]
  unfold kerS MoT.latC kerC
  ring

/-- **The shift of the centered field**, with the law of the pairing. -/
theorem noise_shift {T : ℝ≥0} (hT : 0 < T) (f : Test deletedPlane) (hs : ∀ w ∈ tsupport f, |Real.log ‖w‖| ≤ T) :
    ((MoT.wiener.prod S01.lateralLaw).map (noiseField T)).map (fun h => h (dirTest f)) =
      gaussianReal 0 (Real.toNNReal (S16.shiftEnergy f)) ∧
    ((MoT.wiener.prod S01.lateralLaw).map (noiseField T)).map (fun h => h + regular deletedPlane f) =
      ((MoT.wiener.prod S01.lateralLaw).map (noiseField T)).withDensity
        fun h => S16.gaussianLikelihood (S16.shiftEnergy f) (h (dirTest f)) := by
  have hg := gauss_noise hT
  have hK := ker_kerS hT
  constructor
  · have h1 := ((isGauss_iff_gau.1 hg).law hK (φ := dirTest f) trivial).2
    have h2 : pair (kerS T) (dirTest f) (dirTest f) = S16.shiftEnergy f := by
      rw [← integral_potT, ← energy]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ points deletedPlane
      · simp only [pot_kerS hT f hs hz, dirTest_neg]; ring
      · simp only [test_off (dirTest f) hz, test_off f hz]; ring
    rw [h2] at h1
    rw [Measure.map_map (measurable_eval _) (measurable_noiseField T)]
    exact h1
  · have h1 := shift_gauss hK ((isGauss_iff_law hg.meas).1 hg) f 0 (ae_of_all _ fun z hz => by rw [pot_kerS hT f hs hz, sub_zero])
    simp only [sub_zero, energy] at h1
    exact h1

end CriticalFK.P354
