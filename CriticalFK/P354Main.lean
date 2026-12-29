import CriticalFK.P354Gauss
import CriticalFK.P354Split
import CriticalFK.P354Transfer
import CriticalFK.S16StatementsGaussian

/-! P354: `S16.SlabGaussianFormula`, without hypotheses. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P354
open CriticalFK.P35

/-- The slab field is the sum of the two independent parts, for end points below the barrier. -/
theorem slabField_split {K : ℝ} {T : ℝ≥0} (hT : 0 < T) {ends : Measure (ℝ × ℝ)} [IsProbabilityMeasure ends]
    (he : ∀ᵐ xy ∂ends, xy.1 < K ∧ xy.2 < K) :
    (fun s : (ℝ × ℝ) × S16.SlabNoise => S16.slabField T K s.1 s.2) =ᵐ[ends.prod S16.slabNoiseLaw]
      fun s => restField K T (s.1, (s.2.2.1, s.2.2.2.1)) + noiseField T (s.2.1, s.2.2.2.2) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he, Measure.quasiMeasurePreserving_snd.ae ae_noise_zero] with s hs hw
  have h1 : S16.slabField T K s.1 s.2 = P50.fieldOf (slabPath K T (s.1, s.2)) s.2.2.2.2 := by
    unfold S16.slabField P50.fieldOf MoT.S03F3.radFld
    congr 2
    funext z
    exact slabRadial_eq hT hs.1 hs.2 hw.1 hw.2.1 hw.2.2 _
  rw [h1, slabPath_split K hT s.1 s.2 hw.1, fieldOf_add]
  rfl

theorem sampler_split {K : ℝ} {T : ℝ≥0} (hT : 0 < T) (ends : Measure (ℝ × ℝ)) [IsProbabilityMeasure ends]
    (he : ∀ᵐ xy ∂ends, xy.1 < K ∧ xy.2 < K) :
    S16.slabSampler T K ends = ((ends.prod (S01.vectorWiener.prod S01.vectorWiener)).prod
      ((MoT.wiener.prod S01.lateralLaw).map (noiseField T))).map fun p => restField K T p.1 + p.2 := by
  have mO := mp_order ends
  have mN := measurable_noiseField T
  have mD := measurable_restField K T
  have mS : Measurable fun p : Rest × S01.CylinderField => restField K T p.1 + p.2 :=
    MoT.S03S2.meas_add (mD.comp measurable_fst) measurable_snd
  have ae1 := mO.quasiMeasurePreserving.ae_eq_comp (slabField_split hT he)
  have mA : AEMeasurable (fun s : (ℝ × ℝ) × S16.SlabNoise => S16.slabField T K s.1 s.2) (ends.prod S16.slabNoiseLaw) := by
    refine ⟨_, measurable_slabMap K T, ?_⟩
    filter_upwards [slabField_split hT he, Measure.quasiMeasurePreserving_snd.ae ae_noise_zero] with s hs hw
    rw [hs, slabPath_split K hT s.1 s.2 hw.1, fieldOf_add]; rfl
  have e1 : S16.slabSampler T K ends = ((ends.prod (S01.vectorWiener.prod S01.vectorWiener)).prod
      (MoT.wiener.prod S01.lateralLaw)).map ((fun s : (ℝ × ℝ) × S16.SlabNoise => S16.slabField T K s.1 s.2) ∘ order) := by
    unfold S16.slabSampler
    rw [← AEMeasurable.map_map_of_aemeasurable (by rw [mO.map_eq]; exact mA) mO.measurable.aemeasurable, mO.map_eq]
  have e2 : (ends.prod (S01.vectorWiener.prod S01.vectorWiener)).prod ((MoT.wiener.prod S01.lateralLaw).map (noiseField T)) =
      ((ends.prod (S01.vectorWiener.prod S01.vectorWiener)).prod (MoT.wiener.prod S01.lateralLaw)).map
        (Prod.map id (noiseField T)) := by
    rw [← Measure.map_prod_map _ _ measurable_id mN, Measure.map_id]
  rw [e1, e2, Measure.map_map mS (measurable_id.prodMap mN)]
  exact Measure.map_congr ae1

/-- **The exact Gaussian formula on the slab.** -/
theorem SlabGaussianFormula_of : S16.SlabGaussianFormula := by
  intro m K ends _ f hm he hf Q
  let T : ℝ≥0 := ⟨m, hm.le⟩
  have hT : 0 < T := hm
  have hin : ∀ w ∈ tsupport f, w ≠ 0 ∧ |Real.log ‖w‖| ≤ T := fun w hw => by
    have h1 := hf.2.2 hw
    rw [points_slab] at h1
    exact ⟨h1.1, abs_le.2 ⟨h1.2.1.le, h1.2.2.le⟩⟩
  let F : Test deletedPlane := ⟨f, hf.1, hf.2.1, fun w hw => (P50.mem_deleted w).2 (hin w hw).1⟩
  have hs : ∀ w ∈ tsupport (F : ℂ → ℝ), |Real.log ‖w‖| ≤ T := fun w hw => (hin w hw).2
  have hQ : Q = _ := sampler_split hT ends he
  obtain ⟨g1, g2⟩ := noise_shift hT F hs
  have mN := measurable_noiseField T
  have mD := measurable_restField K T
  have hμ : IsProbabilityMeasure ((MoT.wiener.prod S01.lateralLaw).map (noiseField T)) :=
    (Measure.isProbabilityMeasure_map_iff mN.aemeasurable).2 inferInstance
  have h0 := restField_dir K hT F hs
  have k1 := pairing_sum (ends.prod (S01.vectorWiener.prod S01.vectorWiener)) ((MoT.wiener.prod S01.lateralLaw).map (noiseField T)) mD h0
  have k2 := shift_sum (ends.prod (S01.vectorWiener.prod S01.vectorWiener)) ((MoT.wiener.prod S01.lateralLaw).map (noiseField T)) mD h0
    (regular deletedPlane F) (S16.shiftEnergy F) g2
  rw [← hQ] at k1 k2
  have mS : Measurable fun p : Rest × S01.CylinderField => restField K T p.1 + p.2 :=
    MoT.S03S2.meas_add (mD.comp measurable_fst) measurable_snd
  have mA : Measurable (S16.addCylinder f) := Lib.N25_2.measurable_add_fld _
  have mE : Measurable (S16.exteriorReader (S01.slabWindow (-m) m)) :=
    Lib.N2_3R.measurable_restrictField fun z hz => (interior_subset hz).1
  have hext := exterior_shift hf
  have k3 : Q.map (S16.addCylinder f) = Q.withDensity fun h =>
      S16.gaussianLikelihood (S16.shiftEnergy f) (S16.dirichletPairing f h) := k2
  refine ⟨?_, shiftEnergy_nonneg f, MoT.S03F1.measurable_eval (dirTest F), k1.trans g1, k3, hext, ?_⟩
  · rw [hQ]; exact (Measure.isProbabilityMeasure_map_iff mS.aemeasurable).2 inferInstance
  · rw [← k3, Measure.map_map (mE.prodMk measurable_id') mA]
    refine congrArg (fun g => Q.map g) (funext fun h => ?_)
    exact Prod.ext (hext h).symm rfl

end CriticalFK.P354
