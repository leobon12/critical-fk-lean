import CriticalFK.P484Lift
import CriticalFK.P158Law
import CriticalFK.P81
import CriticalFK.P82Scaling
import CriticalFK.P182Pinch
import CriticalFK.P77
import CriticalFK.P75SpectralIdentification
import CriticalFK.P76ResolventFromRecursion
import CriticalFK.P73Proofs
import CriticalFK.S48DefsLimit
import CriticalFK.S48DefsFinite

/-! P484: a finite disk of large perimeter and the critical disk of length 1 are coupled with nearly equal areas. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P484
open S48

theorem disk_bounds : S03.U3_criticalDisk := P75.U3_criticalDisk_of P73.E3_3_of
theorem endpoint : S03.U3_endpoint := P77.U3_endpoint_of
  (P76.U3_hilbertSetup_of (P76.U3_resolvent_of disk_bounds P73.E3_3_of)) disk_bounds
/-- Lemma 3.5 is a theorem. -/
theorem volume_limit : S03.E3_7 := P81.E3_7_of (P81.U3_densityLimit_of disk_bounds endpoint) disk_bounds
/-- The first part of Lemma 5.12 is a theorem. -/
theorem no_pinch : S09.L5_12_fresh := P182.L5_12_fresh_of disk_bounds

instance tape_prob : IsProbabilityMeasure tapeLaw := by unfold tapeLaw; infer_instance

theorem measurable_mk (k : ℕ) : Measurable (Sigma.mk k : S03.Disk k → S08.Filling) := .of_discrete

instance filling_prob (k : ℕ) : IsProbabilityMeasure ((S03.criticalDisk k).map (Sigma.mk k : S03.Disk k → S08.Filling)) :=
  have := volume_limit.1 k
  (Measure.isProbabilityMeasure_map_iff (measurable_mk k).aemeasurable).2 inferInstance

instance finiteLaw_prob (k : ℕ) : IsProbabilityMeasure (finiteLaw k) := by unfold finiteLaw; infer_instance

theorem finiteLaw_fst (k : ℕ) : (finiteLaw k).map Prod.fst = (S03.criticalDisk k).map (Sigma.mk k : S03.Disk k → S08.Filling) := by
  change Measure.fst _ = _
  rw [finiteLaw, Measure.fst_prod]

def fillingArea (D : S08.Filling) : ℝ := S03.diskVolume D.2 * areaUnit D.1

theorem measurable_finiteArea : Measurable finiteArea :=
  (Measurable.of_discrete (f := fillingArea)).comp measurable_fst

theorem finite_area_law (k : ℕ) : (finiteLaw k).map finiteArea = S03.scaledVolumeLaw k (areaUnit k) := by
  have e : finiteArea = fillingArea ∘ Prod.fst := rfl
  rw [e, ← Measure.map_map .of_discrete measurable_fst, finiteLaw_fst, Measure.map_map .of_discrete (measurable_mk k),
    S03.scaledVolumeLaw]
  congr 1; funext D
  exact mul_comm _ _

theorem limit_area_law : unitLaw.map LoopDisk.totalArea = S03.inverseExponentialLaw 1 := by
  have h1 := (P158.l44 1 one_pos).2.2.1
  have hm : Measurable fun d : S04.DiskState => (d.2.1 : Measure ℂ).real univ :=
    ((Measure.measurable_coe MeasurableSet.univ).comp (measurable_subtype_coe.comp measurable_snd.fst)).ennreal_toReal
  have e : LoopDisk.totalArea = (fun d : S04.DiskState => (d.2.1 : Measure ℂ).real univ) ∘ Prod.fst ∘ Prod.fst := rfl
  rw [e, ← Measure.map_map hm (measurable_fst.comp measurable_fst), ← Measure.map_map measurable_fst measurable_fst, unitLaw]
  change Measure.map _ (Measure.map _ (Measure.fst _)) = _
  rw [Measure.fst_prod, P158.K_fst one_pos, h1, S04.diskAreaLaw_one]

/-- The laws of the areas converge. -/
theorem area_tendsto (φ : BoundedContinuousFunction ℝ ℝ) : Tendsto (fun k => ∫ x, φ x ∂(finiteLaw k).map finiteArea) atTop
    (𝓝 (∫ x, φ x ∂unitLaw.map LoopDisk.totalArea)) := by
  have h := volume_limit
  let c : ℝ := 8 * 1 ^ 2 / Real.pi ^ 2
  have hc : Measurable fun y : ℝ => y * c := by fun_prop
  have h1 : ∀ k, (finiteLaw k).map finiteArea = (S03.scaledVolumeLaw k (S03.v k)).map fun y => y * c := fun k => by
    rw [finite_area_law, S03.scaledVolumeLaw, S03.scaledVolumeLaw, Measure.map_map hc .of_discrete]
    congr 1; funext D
    simp only [Function.comp_apply, areaUnit, c]; ring
  have h2 := h.2.2.2.2.2 (φ.compContinuous ⟨fun y => y * c, by fun_prop⟩)
  rw [limit_area_law, ← P82.limit_law h one_pos, integral_map hc.aemeasurable φ.continuous.aestronglyMeasurable]
  refine h2.congr fun k => ?_
  rw [h1, integral_map hc.aemeasurable φ.continuous.aestronglyMeasurable]
  rfl

theorem measurable_area : Measurable LoopDisk.totalArea :=
  ((Measure.measurable_coe MeasurableSet.univ).comp
    (measurable_subtype_coe.comp measurable_fst.fst.snd.fst)).ennreal_toReal

instance filling_countable : Countable S08.Filling := inferInstanceAs (Countable (Σ p : ℕ, S03.Disk p))

theorem couple_area {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {T : TreeSpace Ω} (hT : IsDiskTree T) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) : ∀ᶠ k in atTop, ∃ Q : Measure (FDisk × Ω), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = finiteLaw k ∧ Q.map Prod.snd = T.law ∧
      Q {z | ε ≤ |finiteArea z.1 - (T.disk z.2).totalArea|} ≤ ENNReal.ofReal δ := by
  have := hT.1
  refine couple_readouts measurable_finiteArea (measurable_area.comp hT.2.1) (fun φ => ?_) hε hδ
  rw [← Measure.map_map measurable_area hT.2.1, hT.2.2.2.2.2.1]
  exact area_tendsto φ

/-- Large pinches are rare. -/
theorem pinch_small {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) : ∀ᶠ k in atTop,
    finiteLaw k {x | ¬ (x.1.1 = k ∧ x.1.2 ∉ S09.pinchEvent x.1.1 η)} ≤ ENNReal.ofReal δ := by
  filter_upwards [(no_pinch.1 η hη).eventually_le_const (ENNReal.ofReal_pos.2 hδ)] with k hk
  have e : {x : FDisk | ¬ (x.1.1 = k ∧ x.1.2 ∉ S09.pinchEvent x.1.1 η)} =
      Prod.fst ⁻¹' {D : S08.Filling | ¬ (D.1 = k ∧ D.2 ∉ S09.pinchEvent D.1 η)} := rfl
  rw [e, ← Measure.map_apply measurable_fst .of_discrete, finiteLaw_fst, Measure.map_apply (measurable_mk k) .of_discrete]
  refine (measure_mono fun D hD => ?_).trans hk
  by_contra h
  exact hD ⟨rfl, h⟩

end CriticalFK.P484
