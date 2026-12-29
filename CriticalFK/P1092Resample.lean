import CriticalFK.P1092Raw
import IGBlueprint.Lib.N22_1AmbientGaussian

/-! A fixed simultaneous interior-resampling law. The three analytic
properties of this law are the independent obligations in P1092Plan. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1092
open S10 P801 P1022 P203 Lib.N25_2 InteractingSLE.GFF

theorem fieldBall_admissible (R : ℕ) : LQGMetric.ZBAdmissible (fieldBall R) :=
  LQGMetric.zbAdmissible_of_isBounded (fieldBall_boundedDisk R).2

/-- The zero-boundary component on the intermediate disk, extended to
the original ambient disk. Values on exceptional fields are immaterial. -/
def interiorProjection (n R : ℕ) (hR : n + 1 ≤ R) :
    Fld (fieldBall R) → Fld (fieldBall R) :=
  Classical.choose (exists_markovMap.{0} (fieldBall_mono hR) (fieldBall_admissible R))

theorem measurable_interiorProjection (n R : ℕ) (hR : n + 1 ≤ R) :
    Measurable (interiorProjection n R hR) :=
  (Classical.choose_spec
    (exists_markovMap.{0} (fieldBall_mono hR) (fieldBall_admissible R))).1

theorem interiorProjection_markov {n R : ℕ} (hR : n + 1 ≤ R)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → Fld (fieldBall R)} (hh : LQGMetric.IsZeroBoundaryGFF (fieldBall R) h P) :
    IsMarkovDecomposition (fieldBall (n + 1)) (fieldBall R) h
      (fun ω => interiorProjection n R hR (h ω)) P :=
  (Classical.choose_spec
    (exists_markovMap.{0} (fieldBall_mono hR) (fieldBall_admissible R))).2 hh

/-- Keep the harmonic complement and the original boundary constant. -/
def erasedField (c : ℝ) (n R : ℕ) (hR : n + 1 ≤ R)
    (h : Fld (fieldBall R)) : Fld (fieldBall R) :=
  h - interiorProjection n R hR (h - regular (fieldBall R) (fun _ => c))

theorem measurable_erasedField (c : ℝ) (n R : ℕ) (hR : n + 1 ≤ R) :
    Measurable (erasedField c n R hR) := by
  apply LQGMetric.measurable_distOn_iff.2
  intro φ
  exact (LQGMetric.measurable_distOn_apply φ).sub
    ((LQGMetric.measurable_distOn_apply φ).comp
      ((measurable_interiorProjection n R hR).comp (measurable_sub_fld _)))

/-- A fresh common zero-boundary component, in an ambient disk containing
both original disks. -/
def freshNoise (n M : ℕ) (hM : n + 1 ≤ M) : Measure (Fld (fieldBall M)) :=
  (gffLaw (fieldBall M) (fun _ => 0)).map (interiorProjection n M hM)

theorem freshNoise_probability (n M : ℕ) (hM : n + 1 ≤ M) :
    IsProbabilityMeasure (freshNoise n M hM) := by
  let := isProbabilityMeasure_gffLaw (fieldBall_admissible M) locallyIntegrableOn_zero
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_interiorProjection n M hM).aemeasurable).2 inferInstance

theorem freshNoise_isZBGFFExtOn (n M : ℕ) (hM : n + 1 ≤ M) :
    IsZBGFFExtOn (fieldBall (n + 1)) (fieldBall M) id (freshNoise n M hM) := by
  let := isProbabilityMeasure_gffLaw (fieldBall_admissible M) locallyIntegrableOn_zero
  have hd := interiorProjection_markov hM
    (isZeroBoundaryGFF_gffLaw_zero (fieldBall_admissible M))
  exact IsZBGFFExtOn.of_map_eq (measurable_interiorProjection n M hM)
    measurable_id (by rw [Measure.map_id]; rfl) measurable_id hd.isZBGFFExtOn

abbrev ResampleSpace (R T : ℕ) := DiskPair R T × Fld (fieldBall (max R T))

/-- Add the same fresh extended field to both erased fields. -/
def resampleReadout (p e f : Bool) (n R T : ℕ)
    (hR : n + 1 ≤ R) (hT : n + 1 ≤ T) (x : ResampleSpace R T) : DiskPair R T :=
  (erasedField (diskBoundary p e) n R hR x.1.1 + restrictField (fieldBall R) x.2,
   erasedField (diskBoundary p f) n T hT x.1.2 + restrictField (fieldBall T) x.2)

theorem measurable_resampleReadout (p e f : Bool) (n R T : ℕ)
    (hR : n + 1 ≤ R) (hT : n + 1 ≤ T) :
    Measurable (resampleReadout p e f n R T hR hT) := by
  have hleft : Measurable fun x : ResampleSpace R T =>
      erasedField (diskBoundary p e) n R hR x.1.1 :=
    (measurable_erasedField _ _ _ _).comp (measurable_fst.comp measurable_fst)
  have hright : Measurable fun x : ResampleSpace R T =>
      erasedField (diskBoundary p f) n T hT x.1.2 :=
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

def resampledLaw (p e f : Bool) (n R T : ℕ)
    (hR : n + 1 ≤ R) (hT : n + 1 ≤ T) (P : Measure (DiskPair R T)) :
    Measure (DiskPair R T) :=
  (P.prod (freshNoise n (max R T) (hR.trans (le_max_left R T)))).map
    (resampleReadout p e f n R T hR hT)

theorem resampledLaw_probability (p e f : Bool) (n R T : ℕ)
    (hR : n + 1 ≤ R) (hT : n + 1 ≤ T) (P : Measure (DiskPair R T))
    [IsProbabilityMeasure P] :
    IsProbabilityMeasure (resampledLaw p e f n R T hR hT P) := by
  let := freshNoise_probability n (max R T) (hR.trans (le_max_left R T))
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_resampleReadout p e f n R T hR hT).aemeasurable).2 inferInstance

/-- The only additional record is the output agreement flag on the
specified disk. This is an actual sub-sigma-algebra of the field pair. -/
def agreementFlags (n R T : ℕ) : MeasurableSpace (DiskPair R T) :=
  MeasurableSpace.generateFrom {FieldAgreement n R T}

theorem agreementFlags_le {n R T : ℕ} (hR : n ≤ R) (hT : n ≤ T) :
    agreementFlags n R T ≤ (Prod.instMeasurableSpace : MeasurableSpace (DiskPair R T)) := by
  apply MeasurableSpace.generateFrom_le
  intro A hA
  rcases Set.mem_singleton_iff.mp hA with rfl
  exact measurable_fieldAgreement hR hT

theorem agreementFlags_success (n R T : ℕ) :
    MeasurableSet[agreementFlags n R T] (FieldAgreement n R T) :=
  MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)

#print axioms interiorProjection_markov
#print axioms freshNoise_isZBGFFExtOn
#print axioms resampledLaw_probability
end CriticalFK.P1092
