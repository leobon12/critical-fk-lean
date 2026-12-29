import CriticalFK.K13Tests
import CriticalFK.P1599Glue

/-! K13, test (A): **one law of the tree given the marked sphere, for all surfaces of all kinds** (`OneTreeLaw`), from the comparison of two surfaces
(`SameKernel`). Random sizes and exact sizes are glued by the height, which is 0 for exact sizes only. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.K13
open I01

/-- Marked sphere and height. -/
def sphered (v : Input) : S09.SphereMarked × ℝ := v.2.1
theorem sphered_measurable : Measurable sphered := measurable_snd.fst

/-- What `seen` reads: marked sphere and height only. -/
def seenOf (s : S09.SphereMarked × ℝ) : MarkedTarget := seen ((fun _ => .inl ()),(s,fun _ _ => false))
theorem seen_eq (v : Input) : seen v = seenOf (sphered v) := rfl
theorem seenOf_measurable : Measurable seenOf :=
  seen_measurable.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))

/-- The class of marked sphere and height. -/
def classOf : Bool → Measure (S09.SphereMarked × ℝ)
  | true => pairContinuumClass
  | false => (S09.sphereMarkedLaw.restrict {z | z.2.2 = false}).map fun s => (s,(0 : ℝ))

/-- Random size: true. Exact size: false. -/
def isFree : SurfaceKind → Bool
  | .free => true
  | .unit _ => false

section Surface
variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω}

theorem surface_input (h : IsSurface κ x) : IsProbabilityMeasure x.primary.law ∧ AEMeasurable (surfaceInput x) x.primary.law :=
  P589.SurfaceInputMeasurable_of κ Ω x h

theorem sphered_law (h : IsSurface κ x) : (inputLaw x).map sphered = x.primary.law.map fun ω => (x.sphere ω,x.height ω) :=
  AEMeasurable.map_map_of_aemeasurable sphered_measurable.aemeasurable (surface_input h).2

/-- The class of marked sphere and height is the same for all surfaces of random size, and for all of exact size. -/
theorem surface_class (h : IsSurface κ x) :
    (inputLaw x).map sphered ≪ classOf (isFree κ) ∧ classOf (isFree κ) ≪ (inputLaw x).map sphered := by
  rw [sphered_law h]
  cases κ with
  | free => exact ⟨h.1.2.2.2.1,h.1.2.2.2.2.1⟩
  | unit n =>
    obtain ⟨-,-,hs,hh,h0,h1,h2,-⟩ := h
    have hm : Measurable fun s : S09.SphereMarked => (s,(0 : ℝ)) := measurable_id.prodMk measurable_const
    have e : x.primary.law.map (fun ω => (x.sphere ω,x.height ω)) = (x.primary.law.map x.sphere).map fun s => (s,(0 : ℝ)) := by
      rw [Measure.map_map hm hs]
      exact Measure.map_congr (h0.mono fun ω hω => by simp [hω])
    rw [e]
    exact ⟨h1.map hm,h2.map hm⟩

theorem surface_onSphere (h : IsSurface κ x) : OnSphere (inputLaw x) := by
  have h1 := (surface_class h).1.map (measurable_fst (α := S09.SphereMarked) (β := ℝ))
  rw [Measure.map_map measurable_fst sphered_measurable] at h1
  refine h1.trans ?_
  cases κ with
  | free => exact Measure.quasiMeasurePreserving_fst.absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous
  | unit n =>
    change ((S09.sphereMarkedLaw.restrict {z | z.2.2 = false}).map fun s => (s,(0 : ℝ))).map Prod.fst ≪ _
    have hm : Measurable fun s : S09.SphereMarked => (s,(0 : ℝ)) := measurable_id.prodMk measurable_const
    rw [Measure.map_map measurable_fst hm]
    change (S09.sphereMarkedLaw.restrict {z | z.2.2 = false}).map id ≪ _
    rw [Measure.map_id]
    exact Measure.restrict_le_self.absolutelyContinuous

theorem surface_finite (h : IsSurface κ x) : IsProbabilityMeasure (inputLaw x) :=
  have := (surface_input h).1
  (Measure.isProbabilityMeasure_map_iff (surface_input h).2).2 inferInstance

/-- The height is 0 exactly for exact sizes. -/
theorem surface_height (h : IsSurface κ x) : ∀ᵐ w ∂(inputLaw x).map seen, (w.2.2 = 0 ↔ isFree κ = false) := by
  have e : (inputLaw x).map seen = ((inputLaw x).map sphered).map seenOf := by
    rw [Measure.map_map seenOf_measurable sphered_measurable]; rfl
  rw [e]
  refine ((surface_class h).1.map seenOf_measurable).ae_le ?_
  have hm : MeasurableSet {w : MarkedTarget | w.2.2 = 0 ↔ isFree κ = false} := by
    have h0 : MeasurableSet {w : MarkedTarget | w.2.2 = 0} := measurable_snd.snd (measurableSet_singleton 0)
    by_cases hk : isFree κ = false
    · have e1 : {w : MarkedTarget | w.2.2 = 0 ↔ isFree κ = false} = {w | w.2.2 = 0} := by ext w; simp [hk]
      rw [e1]; exact h0
    · have e1 : {w : MarkedTarget | w.2.2 = 0 ↔ isFree κ = false} = {w | w.2.2 = 0}ᶜ := by ext w; simp [hk]
      rw [e1]; exact h0.compl
  refine (ae_map_iff seenOf_measurable.aemeasurable hm).2 ?_
  cases κ with
  | free =>
    have : NullSingletonClass (gaussianReal (0 : ℝ) 1) := nullSingletonClass_gaussianReal one_ne_zero
    have h2 : ∀ᵐ r ∂gaussianReal (0 : ℝ) 1, r ≠ 0 := measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : ℝ))
    exact (Measure.quasiMeasurePreserving_snd.ae h2).mono fun s hs => ⟨fun h => absurd h hs,fun h => by cases h⟩
  | unit n =>
    have hm' : Measurable fun s : S09.SphereMarked => (s,(0 : ℝ)) := measurable_id.prodMk measurable_const
    change ∀ᵐ s ∂(S09.sphereMarkedLaw.restrict {z | z.2.2 = false}).map fun s => (s,(0 : ℝ)), _
    refine (ae_map_iff hm'.aemeasurable (seenOf_measurable hm)).2 (ae_of_all _ fun s => ⟨fun _ => rfl,fun _ => rfl⟩)

end Surface

/-- One kernel for all surfaces with the clause of one class. -/
theorem class_kernel (hS : SameKernel) (b : Bool) : ∃ Θ : Kernel MarkedTarget (S12.PrimaryInput × Placements), IsMarkovKernel Θ ∧
    ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), isFree κ = b → IsSurface κ x → HasExploration (inputLaw x) →
      (inputLaw x).map (viewOf .marks) = (inputLaw x).map seen ⊗ₘ Θ := by
  by_cases hex : ∃ (κ : SurfaceKind) (Ω : Type) (_ : MeasurableSpace Ω) (x : RawSurfaceData Ω), isFree κ = b ∧ IsSurface κ x ∧ HasExploration (inputLaw x)
  swap
  · refine ⟨Kernel.const _ (Measure.dirac ((fun _ => .inl ()),fun _ _ => false)),inferInstance,fun κ Ω _ x h1 h2 h3 => ?_⟩
    exact absurd ⟨κ,Ω,_,x,h1,h2,h3⟩ hex
  obtain ⟨κ₀,Ω₀,_,y,hb,hy,hE⟩ := hex
  have i0 := surface_finite hy
  have hs : AEMeasurable seen (inputLaw y) := seen_measurable.aemeasurable
  have ht : AEMeasurable treePart (inputLaw y) := treePart_measurable.aemeasurable
  refine ⟨condDistrib treePart seen (inputLaw y),inferInstance,fun κ Ω _ x h1 h2 h3 => ?_⟩
  have i1 := surface_finite h2
  refine hS (inputLaw x) (inputLaw y) inferInstance inferInstance (surface_onSphere h2) (surface_onSphere hy) h3 hE ?_ _ inferInstance
    (compProd_map_condDistrib hs ht).symm
  have h4 := (surface_class h2).1.trans ((h1.trans hb.symm) ▸ (surface_class hy).2)
  have h5 := h4.map seenOf_measurable
  rwa [Measure.map_map seenOf_measurable sphered_measurable, Measure.map_map seenOf_measurable sphered_measurable] at h5

/-- **One law of the tree for all surfaces**, from the comparison of two surfaces. -/
theorem oneTreeLaw_of (hS : SameKernel) : OneTreeLaw := by
  obtain ⟨Θ₁,i1,h1⟩ := class_kernel hS true
  obtain ⟨Θ₀,i0,h0⟩ := class_kernel hS false
  have hm : MeasurableSet {w : MarkedTarget | w.2.2 = 0} := measurable_snd.snd (measurableSet_singleton 0)
  refine ⟨Kernel.piecewise hm Θ₀ Θ₁,inferInstance,fun κ Ω _ x hx hE => ?_⟩
  have i2 := surface_finite hx
  have hh := surface_height hx
  by_cases hb : isFree κ = true
  · rw [h1 κ Ω x hb hx hE]
    refine Measure.compProd_congr (hh.mono fun w hw => ?_)
    rw [Kernel.piecewise_apply]
    refine (ite_eq_right fun h => ?_).symm
    have := hw.1 h; rw [hb] at this; cases this
  · have hb' : isFree κ = false := by simpa using hb
    rw [h0 κ Ω x hb' hx hE]
    refine Measure.compProd_congr (hh.mono fun w hw => ?_)
    rw [Kernel.piecewise_apply]
    exact (ite_eq_left (show w ∈ {w : MarkedTarget | w.2.2 = 0} from hw.2 hb')).symm

end CriticalFK.K13
#print axioms CriticalFK.K13.oneTreeLaw_of
