import CriticalFK.P705Parity
import CriticalFK.P705Target
import CriticalFK.P38Period
import CriticalFK.P193Laws

/-! P705: the colours do not change the null sets of the fields. Below: a set which is null for the coloured fields of the
admissible central loops is null for the plain field of almost every sphere, since both colourings occur
(`BothColours`). Above: a coloured field is the plain one or its shift by half a period. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P705
open I01 ST3

/-- What holds for the marked sphere on the event of opposite ends holds for all admissible loops at once. -/
theorem loops_of_ends {p : S09.SphereMarked → Prop} (h : ∀ᵐ z ∂S09.sphereMarkedLaw, OrdinaryEnds z → p z) :
    ∀ᵐ s ∂S09.sphereSamplingLaw, ∀ i : Occurrence s.1.2, OrdinaryEnds (s,occurrenceLoop i,false) →
      p (s,occurrenceLoop i,false) := by
  rw [P192.sphereMarkedLaw_eq] at h
  filter_upwards [Measure.ae_ae_of_ae_bind P192.measurable_limMark.aemeasurable h] with s hs i hi
  have h2 := Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_prodMk_left.aemeasurable hs)
  have h3 := (P189.ae_counting (p := fun η => ∀ᵐ b ∂S08.fairSide, OrdinaryEnds (s,η,b) → p (s,η,b))).1 h2 i
  by_contra hp
  have h4 : S08.fairSide {false} = 0 := by
    refine measure_mono_null (fun b hb => ?_) (ae_iff.1 h3)
    rw [mem_singleton_iff.1 hb]
    exact fun h => hp (h hi)
  simp [S08.fairSide] at h4

/-- Real field and auxiliary field, read from sample, height and walls. -/
def plainRead (q : (S09.SphereSample × ℝ) × S10.WallSample) : PlaneField × S10.AuxiliaryField :=
  (shift (ST2.localField 2 (gaugeTarget .marks q.1.1).1.1) q.1.2,q.2.1)

theorem plainRead_measurable : Measurable plainRead := by
  have h1 : Measurable fun q : (S09.SphereSample × ℝ) × S10.WallSample => (gaugeTarget .marks q.1.1).1.1 :=
    continuous_fst.measurable.comp ((P589.gaugeTarget_measurable .marks).comp measurable_fst.fst).fst
  exact (Lib.N25_2.measurable_shiftMap.comp (((P11.measurable_localField 2).comp h1).prodMk
    measurable_fst.snd)).prodMk measurable_snd.fst

/-- The plain field given the sample. -/
def sampleKernel : Kernel (S09.SphereSample × ℝ) S10.WallSample :=
  fieldCompanionKernel.comap (fun q => gaugeTarget .marks q.1) ((P589.gaugeTarget_measurable .marks).comp measurable_fst)

instance [IsMarkovKernel fieldCompanionKernel] : IsMarkovKernel sampleKernel := by unfold sampleKernel; infer_instance

/-- The coloured fields of a law of marked spheres and heights. -/
def paintedFields (M : Measure (S09.SphereMarked × ℝ)) : Measure (PlaneField × S10.AuxiliaryField) :=
  (M ⊗ₘ (paintedKernel .marks).comap Prod.fst measurable_fst).map fun q => plainRead ((q.1.1.1,q.1.2),q.2)

theorem paintedRead_measurable :
    Measurable fun q : (S09.SphereMarked × ℝ) × S10.WallSample => plainRead ((q.1.1.1,q.1.2),q.2) :=
  plainRead_measurable.comp (by fun_prop)

/-- Below: the plain fields of the spheres are absolutely continuous with respect to the coloured ones. -/
theorem plain_ac_painted [IsMarkovKernel fieldCompanionKernel] (hB : BothColours) {M : Measure (S09.SphereMarked × ℝ)}
    [SFinite M] {ρ : Measure ℝ} [SFinite ρ] (hM : (S09.sphereMarkedLaw.restrict {z | OrdinaryEnds z}).prod ρ ≪ M) :
    (S09.sphereSamplingLaw.prod ρ ⊗ₘ sampleKernel).map plainRead ≪ paintedFields M := by
  have := P192.marked_sfinite
  have := P193.sphereSamplingLaw_probability
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  rw [paintedFields, Measure.map_apply paintedRead_measurable hN] at h0
  have h1 := Measure.ae_ae_of_ae_compProd (measure_eq_zero_iff_ae_notMem.1 h0)
  have h2 := loops_of_ends (ae_imp_of_ae_restrict (Measure.ae_ae_of_ae_prod (hM.ae_le h1)))
  have h3 : ∀ᵐ y ∂S09.sphereSamplingLaw, ∀ᵐ r ∂ρ, ∀ᵐ w ∂fieldCompanionKernel (gaugeTarget .marks y),
      plainRead ((y,r),w) ∉ N := by
    filter_upwards [h2, hB] with y a b
    have := occurrence_countable y.1.2
    have a' : ∀ᵐ r ∂ρ, ∀ i : Occurrence y.1.2, OrdinaryEnds (y,occurrenceLoop i,false) →
        ∀ᵐ w ∂paintedKernel .marks (y,occurrenceLoop i,false), plainRead ((y,r),w) ∉ N :=
      ae_all_iff.2 fun i => by
        by_cases hi : OrdinaryEnds (y,occurrenceLoop i,false)
        · exact (a i hi).mono fun r hr _ => hr
        · exact ae_of_all _ fun r h => absurd h hi
    filter_upwards [a'] with r c
    have c' : ∀ᵐ w ∂fieldCompanionKernel (gaugeTarget .marks y), ∀ i : Occurrence y.1.2,
        OrdinaryEnds (y,occurrenceLoop i,false) →
          plainRead ((y,r),paintSample (gaugeMap .marks y) (y,occurrenceLoop i,false) w) ∉ N :=
      ae_all_iff.2 fun i => by
        by_cases hi : OrdinaryEnds (y,occurrenceLoop i,false)
        · have h := c i hi
          rw [paintedKernel_apply] at h
          exact (ae_of_ae_map ((P589.Colours.paintSample_measurable .marks).comp measurable_prodMk_left).aemeasurable h).mono
            fun w hw _ => hw
        · exact ae_of_all _ fun w h => absurd h hi
    filter_upwards [b, c'] with w d e
    obtain ⟨i, hi, hc⟩ := d True
    have := e i hi
    rwa [paintSample, ite_eq_left (hc.2 trivial)] at this
  rw [Measure.map_apply plainRead_measurable hN]
  have hN' := plainRead_measurable hN
  rw [Measure.compProd_apply hN', lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hN')]
  have hm : MeasurableSet {q : S09.SphereSample × ℝ | sampleKernel q (Prod.mk q ⁻¹' (plainRead ⁻¹' N)) = 0}ᶜ :=
    ((Kernel.measurable_kernel_prodMk_left hN') (measurableSet_singleton 0)).compl
  refine (Measure.measure_prod_null hm).2 ?_
  filter_upwards [h3] with y hy
  refine measure_mono_null ?_ (ae_iff.1 hy)
  exact fun r hr hc => hr (measure_eq_zero_iff_ae_notMem.2 hc)

theorem auxiliary_raise : S10.auxiliaryLaw.map (fun J => J.raise (2 * S10.heightGap)) = S10.auxiliaryLaw :=
  P38.wpField_raise S10.commonPeriod_pos _

/-- Above: coloured fields have no other null sets than a law which does not change with J → J + half a period. -/
theorem painted_ac {Ω : Type*} [MeasurableSpace Ω] {μ : Measure (Ω × S10.WallSample)}
    {f : Ω × S10.WallSample → S10.WallSample} (hf : ∀ s, f s = s.2 ∨ f s = flipSample s.2)
    {h : Ω → PlaneField} {m : Measure PlaneField} [SFinite m]
    (hF : AEMeasurable (fun s => (h s.1,s.2.1)) μ) (hF' : AEMeasurable (fun s => (h s.1,(f s).1)) μ)
    (hp : μ.map (fun s => (h s.1,s.2.1)) ≪ m.prod S10.auxiliaryLaw) :
    μ.map (fun s => (h s.1,(f s).1)) ≪ m.prod S10.auxiliaryLaw := by
  have : IsProbabilityMeasure S10.auxiliaryLaw := S10.auxiliaryLaw_spec.1
  have hr : Measurable fun J : S10.AuxiliaryField => J.raise (2 * S10.heightGap) :=
    Lib.N29_1.measurable_modField_raise S10.commonPeriod_pos _
  have hT : Measurable fun F : PlaneField × S10.AuxiliaryField => (F.1,F.2.raise (2 * S10.heightGap)) :=
    measurable_fst.prodMk (hr.comp measurable_snd)
  have hinv : (m.prod S10.auxiliaryLaw).map (fun F => (F.1,F.2.raise (2 * S10.heightGap))) = m.prod S10.auxiliaryLaw := by
    have := Measure.map_prod_map m S10.auxiliaryLaw measurable_id hr
    rw [Measure.map_id, auxiliary_raise] at this
    exact this.symm
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  have h1 := hp h0
  have h2 : (m.prod S10.auxiliaryLaw) ((fun F => (F.1,F.2.raise (2 * S10.heightGap))) ⁻¹' N) = 0 := by
    rw [← Measure.map_apply hT hN, hinv, h0]
  have h3 := hp h2
  rw [Measure.map_apply_of_aemeasurable hF hN] at h1
  rw [Measure.map_apply_of_aemeasurable hF (hT hN)] at h3
  rw [Measure.map_apply_of_aemeasurable hF' hN]
  refine measure_mono_null (fun s hs => ?_) (measure_union_null h1 h3)
  rcases hf s with e | e
  · left; change (h s.1,s.2.1) ∈ N; rw [← e]; exact hs
  · right
    change (h s.1,(flipSample s.2).1) ∈ N
    rw [← e]; exact hs

theorem paintSample_cases (f : ST1.Sphere ≃ₜ ST1.Sphere) (s : S09.SphereMarked) (w : S10.WallSample) :
    paintSample f s w = w ∨ paintSample f s w = flipSample w := by
  unfold paintSample; split_ifs <;> simp

end CriticalFK.P705
