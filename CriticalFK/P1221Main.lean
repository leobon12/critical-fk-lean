import CriticalFK.P1221Local

/-! Agreement on the larger disk survives erasure and common resampling. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1221
open S10 P801 P1022 P203 P1092 InteractingSLE.GFF

variable {n R T : ℕ}

/-- The selected interior projection of the original field, as a function on
the space of a coupling. -/
theorem projection_markov {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hR : n + 1 ≤ R) (c : ℝ) {h : Ω → Fld (fieldBall R)}
    (hm : Measurable h) (hlaw : P.map h = gffLaw (fieldBall R) (fun _ => c)) :
    IsMarkovDecomposition (fieldBall (n + 1)) (fieldBall R)
      (fun ω => h ω - regular (fieldBall R) (fun _ => c))
      (fun ω => interiorProjection n R hR (h ω - regular (fieldBall R) (fun _ => c))) P := by
  apply interiorProjection_markov hR
  have hz := Lib.N25_2.isZeroBoundaryGFF_gffLaw (fieldBall_admissible R)
    (m := fun _ => c) ((continuous_const.locallyIntegrable).locallyIntegrableOn _)
  refine InteractingSLE.WangWu.isZeroBoundaryGFF_of_map_eq hz
    ((Lib.N25_2.measurable_sub_fld _).comp hm) ?_
  rw [← hlaw, Measure.map_map (Lib.N25_2.measurable_sub_fld _) hm]
  rfl

/-- Deterministic part: common projections and a common fresh field leave the
difference of the two fields unchanged. -/
theorem readout_agreement (p e f : Bool) (hR : n + 1 ≤ R) (hT : n + 1 ≤ T)
    {x : ResampleSpace R T}
    (hx : x.1 ∈ FieldAgreement (n + 1) R T)
    (hz : restrictDist (fieldBall (n + 1)) (interiorProjection n R hR
        (x.1.1 - regular (fieldBall R) (fun _ => diskBoundary p e))) =
      restrictDist (fieldBall (n + 1)) (interiorProjection n T hT
        (x.1.2 - regular (fieldBall T) (fun _ => diskBoundary p f)))) :
    resampleReadout p e f n R T hR hT x ∈ FieldAgreement (n + 1) R T := by
  have hU := fieldBall_mono hR
  have hV := fieldBall_mono hT
  obtain ⟨j, hj⟩ := Lib.N21_2Fin.reduce_eq_iff.mp hx
  apply Lib.N21_2Fin.reduce_eq_iff.mpr
  refine ⟨j, ?_⟩
  rw [Lib.N25_2.restrictField_eq hU, Lib.N25_2.restrictField_eq hV] at hj ⊢
  have hw : restrictDist (fieldBall (n + 1)) (restrictField (fieldBall R) x.2) =
      restrictDist (fieldBall (n + 1)) (restrictField (fieldBall T) x.2) := by
    rw [Lib.N25_2.restrictField_eq (fieldBall_mono (le_max_left R T)),
      Lib.N25_2.restrictField_eq (fieldBall_mono (le_max_right R T)),
      Lib.N25_2.restrictDist_restrictDist hU (fieldBall_mono (le_max_left R T)),
      Lib.N25_2.restrictDist_restrictDist hV (fieldBall_mono (le_max_right R T))]
  change restrictDist _ x.1.2 - restrictDist _ (interiorProjection n T hT _) +
      restrictDist _ (restrictField (fieldBall T) x.2) =
    (restrictDist _ x.1.1 - restrictDist _ (interiorProjection n R hR _) +
      restrictDist _ (restrictField (fieldBall R) x.2)) + regular _ _
  rw [hj, ← hz, ← hw, shift]
  abel

theorem agreement_mono {m : ℕ} (hnm : n ≤ m) (hR : m ≤ R) (hT : m ≤ T) :
    FieldAgreement m R T ⊆ FieldAgreement n R T := by
  intro x hx
  obtain ⟨j, hj⟩ := Lib.N21_2Fin.reduce_eq_iff.mp hx
  apply Lib.N21_2Fin.reduce_eq_iff.mpr
  refine ⟨j, ?_⟩
  have hU := fieldBall_mono hnm
  rw [Lib.N25_2.restrictField_eq (fieldBall_mono hT),
    Lib.N25_2.restrictField_eq (fieldBall_mono hR)] at hj
  rw [Lib.N25_2.restrictField_eq (hU.trans (fieldBall_mono hT)),
    Lib.N25_2.restrictField_eq (hU.trans (fieldBall_mono hR)),
    ← Lib.N25_2.restrictDist_restrictDist hU (fieldBall_mono hT),
    ← Lib.N25_2.restrictDist_restrictDist hU (fieldBall_mono hR), hj, shift, shift,
    ← restrictDist_regular_const hU]
  rfl

/-- The resampling bound without any collar. -/
theorem resampled_agreement (p e f : Bool) (hR : n + 1 ≤ R) (hT : n + 1 ≤ T)
    {P : Measure (DiskPair R T)} (hp : FieldPair p e f R T P) :
    (resampledLaw p e f n R T hR hT P) (FieldAgreement (n + 1) R T)ᶜ ≤
      P (FieldAgreement (n + 1) R T)ᶜ := by
  have := hp.1
  have := freshNoise_probability n (max R T) (hR.trans (le_max_left R T))
  have hA : MeasurableSet (FieldAgreement (n + 1) R T) := measurable_fieldAgreement hR hT
  have hz := ae_projection_eq (fieldBall_admissible (n + 1)) (fieldBall_mono hR)
    (fieldBall_mono hT) (diskBoundary p e) (diskBoundary p f)
    (projection_markov hR _ measurable_fst hp.2.1)
    (projection_markov hT _ measurable_snd hp.2.2) hA fun x hx => by
      obtain ⟨j, hj⟩ := Lib.N21_2Fin.reduce_eq_iff.mp hx
      rw [Lib.N25_2.restrictField_eq (fieldBall_mono hR),
        Lib.N25_2.restrictField_eq (fieldBall_mono hT)] at hj
      exact ⟨_, hj⟩
  rw [resampledLaw, Measure.map_apply (measurable_resampleReadout p e f n R T hR hT) hA.compl]
  calc
    _ ≤ (P.prod (freshNoise n (max R T) (hR.trans (le_max_left R T))))
        (Prod.fst ⁻¹' (FieldAgreement (n + 1) R T)ᶜ) := by
      apply measure_mono_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hz] with x hx hbad hgood
      exact hbad (readout_agreement p e f hR hT hgood (hx hgood))
    _ = _ := by
      rw [← Measure.map_apply measurable_fst hA.compl, Measure.map_fst_prod]
      simp

theorem Gap2_of : P1092.Gap2 := by
  intro p e f n R T hR hT hR' hT' P hp
  exact (measure_mono (compl_subset_compl.2 (agreement_mono (by omega) hR hT))).trans
    ((resampled_agreement p e f hR hT hp).trans
      (measure_mono (compl_subset_compl.2 (agreement_mono (by omega) hR' hT'))))

#print axioms Gap2_of
end CriticalFK.P1221
