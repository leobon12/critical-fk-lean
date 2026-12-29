import CriticalFK.P701Defs
import CriticalFK.I01DefsMixedPair
import CriticalFK.P513Sphere
import CriticalFK.P704Reduce
import CriticalFK.P189Length

/-! P701: the law of the two fields of a surface in the chart `marks`, up to density. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P701
open I01

/-! `Target`: `I01DefsMixedPair`. -/

theorem normalized_eq : gaugeTarget .marks = P513.normalized := by
  funext s; simp [gaugeTarget, P513.normalized]

theorem loops_nonempty (h : S02.CLE4SphereLaw) :
    ∀ᵐ y ∂S09.sphereSamplingLaw, Nonempty (ST3.Occurrence y.1.2) := by
  have hcle : ∀ᵐ Γ ∂(ST3.cle4Law : Measure ST3.LoopCollection), Γ ≠ ST3.emptyCollection :=
    measure_eq_zero_iff_ae_notMem.1 h.2.2.2.2
  have := P513.resampling.joint_probability
  have hm : Measurable (fun q : (ST2.State × (Fin 3 → ST2.Sphere)) × ST3.LoopCollection =>
      ((q.1.1, q.2), q.1.2)) :=
    (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  have hs : MeasurableSet {Γ : ST3.LoopCollection | Γ ≠ ST3.emptyCollection} :=
    (measurableSet_singleton _).compl
  have h1 : ∀ᵐ y ∂S09.sphereSamplingLaw, y.1.2 ≠ ST3.emptyCollection := by
    rw [P513.sampling_eq]
    have hy : Measurable fun y : S09.SphereSample => y.1.2 := measurable_fst.snd
    refine (ae_map_iff hm.aemeasurable (hy hs)).2 ?_
    exact Measure.quasiMeasurePreserving_snd.ae hcle
  filter_upwards [h1] with y b
  by_contra hc
  apply b
  generalize y.1.2 = Γ at hc
  have hz : ∀ l, Γ.multiplicity l = 0 := by
    intro l
    by_contra hl
    exact hc ⟨⟨(l, 0), Nat.pos_of_ne_zero hl⟩⟩
  obtain ⟨m, hm⟩ := Γ
  have : m = fun _ => 0 := funext hz
  subst this
  rfl

def markedClass : Measure S09.SphereMarked := S09.sphereMarkedLaw.restrict {z | z.2.2 = false}

theorem bit_measurable : MeasurableSet {z : S09.SphereMarked | z.2.2 = false} :=
  (measurable_snd.snd : Measurable fun z : S09.SphereMarked => z.2.2) (measurableSet_singleton false)

theorem markedClass_apply {A : Set S09.SphereSample} (hA : MeasurableSet A) :
    markedClass.map Prod.fst A = ∫⁻ y in A, S08.loopCounting y.1.2 univ * (1 / 2) ∂S09.sphereSamplingLaw := by
  have hA' : MeasurableSet (Prod.fst ⁻¹' A ∩ {z : S09.SphereMarked | z.2.2 = false}) :=
    (measurable_fst hA).inter bit_measurable
  rw [Measure.map_apply measurable_fst hA, markedClass, Measure.restrict_apply (measurable_fst hA),
    S09.sphereMarkedLaw, Measure.bind_apply hA' P189.marking_measurable.aemeasurable, ← lintegral_indicator hA]
  refine lintegral_congr fun y => ?_
  rw [Measure.map_apply measurable_prodMk_left hA']
  by_cases hy : y ∈ A
  · have e : Prod.mk y ⁻¹' (Prod.fst ⁻¹' A ∩ {z : S09.SphereMarked | z.2.2 = false}) =
        (univ : Set ST3.Loop) ×ˢ ({false} : Set Bool) := by
      ext p; simp [hy]
    have : SFinite S08.fairSide := by unfold S08.fairSide; infer_instance
    rw [e, Measure.prod_prod, indicator_of_mem hy]
    simp [S08.fairSide]
  · have e : Prod.mk y ⁻¹' (Prod.fst ⁻¹' A ∩ {z : S09.SphereMarked | z.2.2 = false}) = ∅ := by
      ext p; simp [hy]
    rw [e, indicator_of_notMem hy]; simp

theorem markedClass_ac : markedClass.map Prod.fst ≪ S09.sphereSamplingLaw :=
  Measure.AbsolutelyContinuous.mk fun A hA h => by
    rw [markedClass_apply hA, Measure.restrict_eq_zero.2 h, lintegral_zero_measure]

theorem ac_markedClass (h : S02.CLE4SphereLaw) : S09.sphereSamplingLaw ≪ markedClass.map Prod.fst :=
  Measure.AbsolutelyContinuous.mk fun A hA h0 => by
    rw [markedClass_apply hA] at h0
    by_contra hne
    have hpos : ∀ᵐ y ∂S09.sphereSamplingLaw.restrict A, S08.loopCounting y.1.2 univ * (1 / 2) ≠ 0 := by
      filter_upwards [ae_restrict_of_ae (loops_nonempty h)] with y ⟨i⟩
      have : (1 : ℝ≥0∞) ≤ S08.loopCounting y.1.2 univ := by
        rw [S08.loopCounting, Measure.sum_apply _ MeasurableSet.univ]
        refine le_trans ?_ (ENNReal.le_tsum i)
        simp
      exact mul_ne_zero (one_pos.trans_le this).ne' (by simp)
    -- a positive function with vanishing integral lives on a null set
    have hm : Measurable fun y : S09.SphereSample => S08.loopCounting y.1.2 univ * (1 / 2) := by
      have h1 := (Measure.measurable_coe (MeasurableSet.univ : MeasurableSet
        (univ : Set S09.SphereMarked))).comp P189.marking_measurable
      have h2 : (fun y : S09.SphereSample => S08.loopCounting y.1.2 univ * (1 / 2)) = fun y =>
          (((S08.loopCounting y.1.2).prod S08.fairSide).map (fun p => (y, p)) :
            Measure S09.SphereMarked) univ * (1 / 2) := by
        funext y
        have : SFinite S08.fairSide := by unfold S08.fairSide; infer_instance
        rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ, preimage_univ, ← univ_prod_univ,
          Measure.prod_prod]
        simp [S08.fairSide, ENNReal.inv_two_add_inv_two]
      rw [h2]
      exact h1.mul_const _
    have h1 := (lintegral_eq_zero_iff hm).1 h0
    have h2 : ∀ᵐ _y ∂S09.sphereSamplingLaw.restrict A, False := by
      filter_upwards [h1, hpos] with y a b using b a
    have h3 : S09.sphereSamplingLaw.restrict A = 0 := by
      have := ae_iff.1 h2
      simpa using this
    exact hne (Measure.restrict_eq_zero.1 h3)

end CriticalFK.P701
