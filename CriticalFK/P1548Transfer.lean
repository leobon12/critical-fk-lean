import CriticalFK.P1548Shared
import CriticalFK.P2068Density

/-! P1548: small measure theory for the assembly: facts about (input, marks) depend on the law of the input only (`slice_ae`), null sets of `P598.chartWeight` chart by chart (`weight_null`), and the kernel of the block data (`below_iff`, `kernel_ne_zero`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1548
open I01
open P598 (Marked BlockData chartKernel fieldChartKernel chartWeight below)

theorem slice_ae {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} [IsFiniteMeasure x.primary.law] (hm : AEMeasurable (surfaceInput x) x.primary.law) {P : Set (I01.SurfaceInput × MosaicMarks)} (hP : MeasurableSet P) :
    (∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw, (surfaceInput x z.1,z.2) ∈ P) ↔ ∀ᵐ v ∂inputLaw x, ∀ᵐ u ∂mosaicMarkLaw, (v,u) ∈ P := by
  have sf := P599.marks_sfinite
  have hS : MeasurableSet {v | ∀ᵐ u ∂mosaicMarkLaw, (v,u) ∈ P} := by
    have e : {v | ∀ᵐ u ∂mosaicMarkLaw, (v,u) ∈ P} = {v | mosaicMarkLaw (Prod.mk v ⁻¹' Pᶜ) = 0} := rfl
    rw [e]; exact measurable_measure_prodMk_left hP.compl (measurableSet_singleton 0)
  have e : (∀ᵐ v ∂inputLaw x, ∀ᵐ u ∂mosaicMarkLaw, (v,u) ∈ P) ↔ ∀ᵐ ω ∂x.primary.law, ∀ᵐ u ∂mosaicMarkLaw, (surfaceInput x ω,u) ∈ P := ae_map_iff hm hS
  rw [e]
  refine ⟨fun h => Measure.ae_ae_of_ae_prod h,fun h => ?_⟩
  have h1 : ∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw, (hm.mk _ z.1,z.2) ∈ P := by
    have mS : MeasurableSet {z : Ω × MosaicMarks | (hm.mk _ z.1,z.2) ∈ P}ᶜ := (((hm.measurable_mk.comp measurable_fst).prodMk measurable_snd) hP).compl
    refine (Measure.measure_prod_null mS).2 ?_
    filter_upwards [h,hm.ae_eq_mk] with ω h1 h2
    rw [h2] at h1; exact h1
  have h2 : ∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw, surfaceInput x z.1 = hm.mk _ z.1 := Measure.quasiMeasurePreserving_fst.ae hm.ae_eq_mk
  filter_upwards [h1,h2] with z h1 h2
  rwa [h2]

theorem weight_null {T : Set (LocalChartType × MosaicMarks)} (hT : MeasurableSet T) : chartWeight T = 0 ↔ ∀ e, ∀ᵐ u ∂mosaicMarkLaw, (e,u) ∉ T := by
  have sf := P599.marks_sfinite
  have h : chartWeight T = 0 ↔ ((Measure.count : Measure LocalChartType).prod mosaicMarkLaw) T = 0 :=
    ⟨fun h => absolutelyContinuous_toFinite _ h,fun h => P598.weight_ac h⟩
  rw [h, Measure.measure_prod_null hT]
  constructor
  · intro h e
    have h1 := ae_iff.1 h
    have h2 : e ∉ {a | ¬ mosaicMarkLaw (Prod.mk a ⁻¹' T) = (0 : LocalChartType → ℝ≥0∞) a} := fun he => by
      have := measure_mono_null (singleton_subset_iff.2 he) h1
      simp at this
    exact measure_eq_zero_iff_ae_notMem.1 (not_not.1 h2)
  · exact fun h => .of_forall fun e => measure_eq_zero_iff_ae_notMem.2 (h e)

variable {G : Set Marked} {f : Marked → BlockData}

theorem kernel_null (hG : MeasurableSet G) (hf : Measurable f) (v : I01.SurfaceInput) {M : Set BlockData} (hM : MeasurableSet M) :
    (chartKernel G f).fst v M = 0 ↔ ∀ e, ∀ᵐ u ∂mosaicMarkLaw, (v,(e,u)) ∈ G → f (v,(e,u)) ∉ M := by
  rw [Kernel.fst_apply' _ _ hM]
  refine (Eq.congr_left (P598.chartKernel_apply hG hf v (measurable_fst hM))).trans ?_
  have hv : Measurable fun e : LocalChartType × MosaicMarks => ((v,e) : Marked) := measurable_prodMk_left
  refine (weight_null (T := {e | (v,e) ∈ G ∧ f (v,e) ∈ M}) ((hv hG).inter ((hf.comp hv) hM))).trans ?_
  exact forall_congr' fun e => eventually_congr (.of_forall fun u => not_and)

theorem below_iff (hG : MeasurableSet G) (hf : Measurable f) {v v' : FieldInput}
    (h : ∀ M : Set BlockData, (∀ e, ∀ᵐ u ∂mosaicMarkLaw, (v'.1,(e,u)) ∈ G → f (v'.1,(e,u)) ∉ M) → ∀ e, ∀ᵐ u ∂mosaicMarkLaw, (v.1,(e,u)) ∈ G → f (v.1,(e,u)) ∉ M) :
    (v,v') ∈ below (fieldChartKernel G f).fst := by
  have e : ∀ w : FieldInput, (fieldChartKernel G f).fst w = (chartKernel G f).fst w.1 := fun w => by rw [Kernel.fst_apply, Kernel.fst_apply]; rfl
  change (fieldChartKernel G f).fst v ≪ (fieldChartKernel G f).fst v'
  rw [e, e]
  exact Measure.AbsolutelyContinuous.mk fun M hM h0 => (kernel_null hG hf _ hM).2 (h M ((kernel_null hG hf _ hM).1 h0))

theorem kernel_ne_zero (hG : MeasurableSet G) (hf : Measurable f) {v : FieldInput} (h : ∃ e, mosaicMarkLaw {u | (v.1,(e,u)) ∈ G} ≠ 0) : fieldChartKernel G f v ≠ 0 := by
  intro h0
  obtain ⟨e,he⟩ := h
  have h1 : (chartKernel G f).fst v.1 univ = 0 := by
    have : fieldChartKernel G f v = chartKernel G f v.1 := rfl
    rw [Kernel.fst_apply, ← this, h0]; simp
  have h2 := (kernel_null hG hf v.1 .univ).1 h1 e
  exact he (measure_eq_zero_iff_ae_notMem.2 (h2.mono fun u hu hg => hu hg (mem_univ _)))

end CriticalFK.P1548
