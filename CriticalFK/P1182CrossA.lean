import CriticalFK.P1092Resample
import CriticalFK.P1220Main
import CriticalFK.P1221Main

/-! P1182: retained couplings of two disk fields with ANY two boundary constants `u`, `v`,
first part: coupling, resampling, marginals, agreement. The proofs are those of P1092, P1220 and
P1221; there the constants are `u`, `v` with one parity `p`, which
is never used. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1182.Cross
open S10 P801 P1022 P203 P1092 Lib.N25_2 InteractingSLE.GFF

def FieldPair (u v : ℝ) (R T : ℕ) (P : Measure (DiskPair R T)) : Prop :=
  IsProbabilityMeasure P ∧
  P.map Prod.fst = gffLaw (fieldBall R) (fun _ => u) ∧
  P.map Prod.snd = gffLaw (fieldBall T) (fun _ => v)

theorem canonical_admissible (hF : S43.U6_1a) {u v : ℝ} {n R T : ℕ}
    {P : Measure (DiskPair R T)} (hp : FieldPair u v R T P)
    {flags : MeasurableSpace (DiskPair R T)} {G : Set (DiskPair R T)}
    (hflags : flags ≤ (Prod.instMeasurableSpace : MeasurableSpace (DiskPair R T)))
    (hG : MeasurableSet[flags] G)
    (halign : ∀ᵐ x ∂P, x ∈ G →
      Nonempty (AlignedRealLift (fieldBall R) (fieldBall T) (fieldBall n) x.1 x.2))
    (hm : @RoundInteriorMarkov _ flags Prod.instMeasurableSpace P
      (fieldBall R) (fieldBall T) (fieldBall n)
      Prod.fst Prod.snd G) : 
      @AdmissiblePair _ (MeasurableSpace.comap Prod.fst inferInstance)
        (MeasurableSpace.comap Prod.snd inferInstance) flags (by exact Prod.instMeasurableSpace)
        P (fieldBall R) (fieldBall T) (fieldBall n) u v
        Prod.fst Prod.snd (fun x => diskHierarchy (fieldBall R) u x.1)
        (fun x => diskHierarchy (fieldBall T) v x.2) G := by
  letI : MeasurableSpace (DiskPair R T) := Prod.instMeasurableSpace
  letI := hp.1
  have hf := measurable_diskHierarchy hF (fieldBall R) u
  have hk := measurable_diskHierarchy hF (fieldBall T) v
  refine ⟨hp.1, ⟨measurable_fst, hf.comp measurable_fst, ?_⟩,
    ⟨measurable_snd, hk.comp measurable_snd, ?_⟩,
    hf.comp (by exact Measurable.of_comap_le le_rfl),
    hk.comp (by exact Measurable.of_comap_le le_rfl),
    measurable_fst.comap_le, measurable_snd.comap_le, hflags, hG, halign, ?_, hm⟩
  · change P.map ((fun h => (h, diskHierarchy (fieldBall R) u h)) ∘
      Prod.fst) = _
    have hh := Measure.map_map (μ := P) (measurable_id.prodMk hf)
      (measurable_fst : Measurable (Prod.fst : DiskPair R T → Fld (fieldBall R)))
    rw [hp.2.1] at hh
    exact hh.symm
  · change P.map ((fun h => (h, diskHierarchy (fieldBall T) v h)) ∘
      Prod.snd) = _
    have hh := Measure.map_map (μ := P) (measurable_id.prodMk hk)
      (measurable_snd : Measurable (Prod.snd : DiskPair R T → Fld (fieldBall T)))
    rw [hp.2.2] at hh
    exact hh.symm
  · change LQGMetric.CondIndepEv (MeasurableSpace.comap id inferInstance) _ _ P
    rw [MeasurableSpace.comap_id]
    exact InteractingSLE.Sec6.condIndepEv_of_le_aeSigma
      le_rfl measurable_snd.comap_le
      (measurable_fst.comap_le.trans (InteractingSLE.LocalSets.le_aeSigma _ _))

theorem raw (u v : ℝ) (n : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, n < N ∧
    ∀ R T : ℕ, N ≤ R → N ≤ T → ∃ P : Measure (DiskPair R T), FieldPair u v R T P ∧
      P (FieldAgreement n R T)ᶜ ≤ ENNReal.ofReal ε := by
  let μ (c : ℝ) (R : ℕ) := (gffLaw (fieldBall R) (fun _ => c)).map (fun h =>
      reduceField commonPeriod (restrictField (fieldBall n) h))
  let ρ := auxiliaryLaw.map (localField (fieldBall n))
  have (c : ℝ) (R : ℕ) : IsProbabilityMeasure (gffLaw (fieldBall R) (fun _ => c)) :=
    P201.gff_prob (fieldBall_boundedDisk R).2 _
  have (c : ℝ) (R : ℕ) : IsFiniteMeasure (μ c R) := by
    dsimp [μ]; infer_instance
  letI := auxiliaryLaw_probability
  haveI : IsFiniteMeasure ρ := by dsimp [ρ]; infer_instance
  have hh (c : ℝ) : ∀ᶠ R in atTop, tv (μ c R) ρ < ε / 2 :=
    (fieldBall_localField_tendsto (fun _ => c) n).eventually_lt_const (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hh u).and (hh v))
  refine ⟨max (n + 1) N, (by omega), ?_⟩
  intro R T hR hT
  have hnR : n ≤ R := by omega
  have hnT : n ≤ T := by omega
  have hR' : tv (μ u R) ρ < ε / 2 := (hN R (by omega)).1
  have hT' : tv (μ v T) ρ < ε / 2 := (hN T (by omega)).2
  letI := LQGMetric.standardBorelSpace_distOn (fieldBall R)
  letI := LQGMetric.standardBorelSpace_distOn (fieldBall T)
  letI := local_auxiliary_standardBorel (fieldBall n) (fieldBall_nonempty n)
  obtain ⟨Q, hQ₁, hQ₂, hb⟩ := P38.exists_coupling_local_eq
    (gffLaw (fieldBall R) (fun _ => u))
    (gffLaw (fieldBall T) (fun _ => v))
    ((Lib.N21_2Fin.measurable_reduce commonPeriod).comp
      (measurable_restrictField (fieldBall_mono hnR)))
    ((Lib.N21_2Fin.measurable_reduce commonPeriod).comp
      (measurable_restrictField (fieldBall_mono hnT)))
  refine ⟨Q, ⟨Q.prop, hQ₁, hQ₂⟩, hb.trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  change tv (μ u R) (μ v T) ≤ ε
  have ht : tv (μ u R) (μ v T) ≤ tv (μ u R) ρ + tv ρ (μ v T) := tv_triangle
  rw [tv_comm ρ] at ht
  linarith

/-- Add the same fresh extended field to both erased fields. -/
def resampleReadout (u v : ℝ) (n R T : ℕ)
    (hR : n + 1 ≤ R) (hT : n + 1 ≤ T) (x : ResampleSpace R T) : DiskPair R T :=
  (erasedField u n R hR x.1.1 + restrictField (fieldBall R) x.2,
   erasedField v n T hT x.1.2 + restrictField (fieldBall T) x.2)

theorem measurable_resampleReadout (u v : ℝ) (n R T : ℕ)
    (hR : n + 1 ≤ R) (hT : n + 1 ≤ T) :
    Measurable (resampleReadout u v n R T hR hT) := by
  have hleft : Measurable fun x : ResampleSpace R T =>
      erasedField u n R hR x.1.1 :=
    (measurable_erasedField _ _ _ _).comp (measurable_fst.comp measurable_fst)
  have hright : Measurable fun x : ResampleSpace R T =>
      erasedField v n T hT x.1.2 :=
    (measurable_erasedField _ _ _ _).comp (measurable_snd.comp measurable_fst)
  have hnoiseR := (measurable_restrictField (fieldBall_mono (le_max_left R T))).comp
    (measurable_snd : Measurable (Prod.snd : ResampleSpace R T → _))
  have hnoiseT := (measurable_restrictField (fieldBall_mono (le_max_right R T))).comp
    (measurable_snd : Measurable (Prod.snd : ResampleSpace R T → _))
  apply Measurable.prodMk
  · exact LQGMetric.measurable_distOn_iff.2 fun φ =>
      ((LQGMetric.measurable_distOn_apply φ).comp hleft).add
        ((LQGMetric.measurable_distOn_apply φ).comp hnoiseR)
  · exact LQGMetric.measurable_distOn_iff.2 fun φ =>
      ((LQGMetric.measurable_distOn_apply φ).comp hright).add
        ((LQGMetric.measurable_distOn_apply φ).comp hnoiseT)

def resampledLaw (u v : ℝ) (n R T : ℕ)
    (hR : n + 1 ≤ R) (hT : n + 1 ≤ T) (P : Measure (DiskPair R T)) :
    Measure (DiskPair R T) :=
  (P.prod (freshNoise n (max R T) (hR.trans (le_max_left R T)))).map
    (resampleReadout u v n R T hR hT)

theorem resampledLaw_probability (u v : ℝ) (n R T : ℕ)
    (hR : n + 1 ≤ R) (hT : n + 1 ≤ T) (P : Measure (DiskPair R T))
    [IsProbabilityMeasure P] :
    IsProbabilityMeasure (resampledLaw u v n R T hR hT P) := by
  let := freshNoise_probability n (max R T) (hR.trans (le_max_left R T))
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_resampleReadout u v n R T hR hT).aemeasurable).2 inferInstance

theorem marginals (u v : ℝ) (n R T : ℕ) (hR : n + 1 ≤ R) (hT : n + 1 ≤ T)
    (P : Measure (DiskPair R T)) (hp : FieldPair u v R T P) :
    FieldPair u v R T (resampledLaw u v n R T hR hT P) := by
  have := hp.1
  have hm := measurable_resampleReadout u v n R T hR hT
  refine ⟨resampledLaw_probability u v n R T hR hT P, ?_, ?_⟩
  · unfold resampledLaw
    rw [Measure.map_map measurable_fst hm]
    exact P1220.resample_ambient _ hR (le_max_left R T) measurable_fst hp.2.1
  · unfold resampledLaw
    rw [Measure.map_map measurable_snd hm]
    exact P1220.resample_ambient _ hT (le_max_right R T) measurable_snd hp.2.2

variable {n R T : ℕ}

/-- Deterministic part: common projections and a common fresh field leave the
difference of the two fields unchanged. -/
theorem readout_agreement (u v : ℝ) (hR : n + 1 ≤ R) (hT : n + 1 ≤ T)
    {x : ResampleSpace R T}
    (hx : x.1 ∈ FieldAgreement (n + 1) R T)
    (hz : restrictDist (fieldBall (n + 1)) (interiorProjection n R hR
        (x.1.1 - regular (fieldBall R) (fun _ => u))) =
      restrictDist (fieldBall (n + 1)) (interiorProjection n T hT
        (x.1.2 - regular (fieldBall T) (fun _ => v)))) :
    resampleReadout u v n R T hR hT x ∈ FieldAgreement (n + 1) R T := by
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

/-- The resampling bound without any collar. -/
theorem resampled_agreement (u v : ℝ) (hR : n + 1 ≤ R) (hT : n + 1 ≤ T)
    {P : Measure (DiskPair R T)} (hp : FieldPair u v R T P) :
    (resampledLaw u v n R T hR hT P) (FieldAgreement (n + 1) R T)ᶜ ≤
      P (FieldAgreement (n + 1) R T)ᶜ := by
  have := hp.1
  have := freshNoise_probability n (max R T) (hR.trans (le_max_left R T))
  have hA : MeasurableSet (FieldAgreement (n + 1) R T) := measurable_fieldAgreement hR hT
  have hz := P1221.ae_projection_eq (fieldBall_admissible (n + 1)) (fieldBall_mono hR)
    (fieldBall_mono hT) u v
    (P1221.projection_markov hR _ measurable_fst hp.2.1)
    (P1221.projection_markov hT _ measurable_snd hp.2.2) hA fun x hx => by
      obtain ⟨j, hj⟩ := Lib.N21_2Fin.reduce_eq_iff.mp hx
      rw [Lib.N25_2.restrictField_eq (fieldBall_mono hR),
        Lib.N25_2.restrictField_eq (fieldBall_mono hT)] at hj
      exact ⟨_, hj⟩
  rw [resampledLaw, Measure.map_apply (measurable_resampleReadout u v n R T hR hT) hA.compl]
  calc
    _ ≤ (P.prod (freshNoise n (max R T) (hR.trans (le_max_left R T))))
        (Prod.fst ⁻¹' (FieldAgreement (n + 1) R T)ᶜ) := by
      apply measure_mono_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hz] with x hx hbad hgood
      exact hbad (readout_agreement u v hR hT hgood (hx hgood))
    _ = _ := by
      rw [← Measure.map_apply measurable_fst hA.compl, Measure.map_fst_prod]
      simp

theorem agreement (u v : ℝ) (n R T : ℕ) (hR : n + 1 ≤ R) (hT : n + 1 ≤ T)
    (hR' : n + 2 ≤ R) (hT' : n + 2 ≤ T) (P : Measure (DiskPair R T))
    (hp : FieldPair u v R T P) :
    (resampledLaw u v n R T hR hT P) (FieldAgreement n R T)ᶜ ≤
      P (FieldAgreement (n + 2) R T)ᶜ := by
  exact (measure_mono (compl_subset_compl.2 (P1221.agreement_mono (by omega) hR hT))).trans
    ((resampled_agreement u v hR hT hp).trans
      (measure_mono (compl_subset_compl.2 (P1221.agreement_mono (by omega) hR' hT'))))

end CriticalFK.P1182.Cross
