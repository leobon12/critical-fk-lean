import CriticalFK.P31PowerIntegrals

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

def positiveAtoms (ν : Measure JumpSpace) : Measure JumpSpace :=
  ν.restrict (univ ×ˢ Ioi 0)

def negativeAtoms (ν : Measure JumpSpace) : Measure JumpSpace :=
  (ν.restrict (univ ×ˢ Iio 0)).map (fun z => (z.1, -z.2))

lemma measurable_restrict_measure {S : Type*} [MeasurableSpace S]
    {A : Set S} (hA : MeasurableSet A) : Measurable fun ν : Measure S => ν.restrict A := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp only [Measure.restrict_apply hB]
  exact Measure.measurable_coe (hB.inter hA)

lemma measurable_positiveAtoms : Measurable positiveAtoms :=
  measurable_restrict_measure (MeasurableSet.univ.prod measurableSet_Ioi)

lemma measurable_negativeAtoms : Measurable negativeAtoms := by
  have h : Measurable fun z : JumpSpace => (z.1, -z.2) := by fun_prop
  exact (Measure.measurable_map _ h).comp
    (measurable_restrict_measure (MeasurableSet.univ.prod measurableSet_Iio))

lemma map_density_neg (μ : Measure ℝ) (f : ℝ → ℝ≥0∞) :
    (μ.withDensity f).map (fun x => -x) =
      (μ.map (fun x => -x)).withDensity (fun x => f (-x)) := by
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.neg ℝ
  refine Measure.ext fun B hB => ?_
  change (μ.withDensity f).map e B = (μ.map e).withDensity (fun x => f (-x)) B
  rw [e.map_apply, withDensity_apply _ (e.measurable hB), withDensity_apply _ hB,
    ← lintegral_indicator (e.measurable hB), ← lintegral_indicator hB,
    lintegral_map_equiv]
  apply lintegral_congr
  intro x
  by_cases hx : -x ∈ B <;> simp [e, hx]

lemma levyMeasure_reflect_negative (c r : ℝ) (skew : Bool) :
    ((levyMeasure c r skew).restrict (Iio 0)).map (fun x => -x) = halfMeasure c r := by
  rw [levyMeasure, restrict_withDensity measurableSet_Iio, map_density_neg]
  have he : ((volume : Measure ℝ).restrict (Iio 0)).map (fun x => -x) =
      volume.restrict (Ioi 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    rw [measurableEmbedding_neg.restrict_map]
    simp only [neg_preimage, neg_Iio, neg_zero, Measure.map_map measurable_neg measurable_neg]
    simp
  rw [he]
  unfold halfMeasure
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 0 < x := hx
  simp [levyDensity, not_lt.mpr (neg_nonpos.mpr hx'.le), abs_neg, abs_of_pos hx']

lemma positiveAtoms_poisson {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {c r : ℝ} {skew : Bool}
    (hN : MoT.Lev.IsPoisson N (intensity c r skew) P) :
    MoT.Lev.IsPoisson (fun ω => positiveAtoms (N ω))
      (MoT.Lev.leb.prod (halfMeasure (c * positiveWeight skew r) r)) P := by
  have h := MoT.POIA.isPoisson_restrict hN (MeasurableSet.univ.prod measurableSet_Ioi :
    MeasurableSet (univ ×ˢ Ioi (0 : ℝ) : Set JumpSpace))
  simpa only [positiveAtoms, intensity, ← Measure.prod_restrict, Measure.restrict_univ,
    levyMeasure_restrict_positive] using h

lemma negativeAtoms_poisson {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {c r : ℝ} {skew : Bool}
    (hN : MoT.Lev.IsPoisson N (intensity c r skew) P) :
    MoT.Lev.IsPoisson (fun ω => negativeAtoms (N ω))
      (MoT.Lev.leb.prod (halfMeasure c r)) P := by
  have h := MoT.POIA.isPoisson_map (MoT.POIA.isPoisson_restrict hN
    (MeasurableSet.univ.prod measurableSet_Iio :
      MeasurableSet (univ ×ˢ Iio (0 : ℝ) : Set JumpSpace)))
    (show Measurable fun z : JumpSpace => (z.1, -z.2) by fun_prop)
  have he : ((intensity c r skew).restrict (univ ×ˢ Iio 0)).map
      (fun z => (z.1, -z.2)) = MoT.Lev.leb.prod (halfMeasure c r) := by
    rw [intensity, ← Measure.prod_restrict, Measure.restrict_univ]
    change (MoT.Lev.leb.prod ((levyMeasure c r skew).restrict (Iio 0))).map
      (Prod.map id (fun x => -x)) = _
    exact (Measure.map_prod_map _ _ measurable_id measurable_neg).symm.trans
      (by rw [Measure.map_id, levyMeasure_reflect_negative])
  rwa [he] at h

end CriticalFK.P31
