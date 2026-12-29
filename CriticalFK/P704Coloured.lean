import CriticalFK.P704Colours
import CriticalFK.P704Products

/-! P704. The corrected statements (`P704Repair`) from `FieldsDecide'`: the law of the profiles given X is a function of the
two fields; this is where the whole content of p.152 stands. It is not a gap; `P704Plan` cuts it. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P704
open I01

/-- Given the embedded input the law of the profiles in K is a function of the two fields; the field J knows the colours. -/
def FieldsDecide' : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits),
    IsSurface κ x → κ.Shared x → T.Positive → HasSurfaceLimits x T → ∀ g, g ≠ ReadChart.finite → ∀ [IsFiniteMeasure x.primary.law]
    (K : Set ℂ), IsCompact K → ∃ k : Kernel (PlaneField × S10.AuxiliaryField) SurfaceProfiles, IsMarkovKernel k ∧
      ∀ᵐ s ∂surfaceLaw' g x, condDistrib (fun ω => restrictProfiles K (surfaceProfiles g x T ω)) (surfaceInput x)
        x.primary.law (surfaceInput x s.1) = k (inputFields g (fieldInput x s))

theorem given_between' (hf : FieldInputMeasurable) {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind}
    {x : RawSurfaceData Ω} (hx : IsSurface κ x) {g : ReadChart} (hg : g ≠ .finite) [IsFiniteMeasure x.primary.law]
    [IsFiniteMeasure (surfaceLaw' g x)] {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] {z : Ω → Z}
    (hz : Measurable z) (k : Kernel (PlaneField × S10.AuxiliaryField) Z) [IsMarkovKernel k]
    (e : ∀ᵐ s ∂surfaceLaw' g x, condDistrib z (surfaceInput x) x.primary.law (surfaceInput x s.1) =
      k (inputFields g (fieldInput x s)))
    {C : Type*} [MeasurableSpace C] {c : FieldInput → C} (hc : Measurable c)
    {h : C → PlaneField × S10.AuxiliaryField} (hh : Measurable h) (hr : ∀ v, h (c v) = inputFields g v) :
    ∀ᵐ s ∂surfaceLaw' g x, condDistrib (fun s : Ω × S10.WallSample => z s.1) (fun s => c (fieldInput x s))
      (surfaceLaw' g x) (c (fieldInput x s)) = k (inputFields g (fieldInput x s)) := by
  have e' : ∀ᵐ s ∂surfaceLaw' g x, condDistrib (fun s : Ω × S10.WallSample => z s.1) (fieldInput x) (surfaceLaw' g x)
      (fieldInput x s) = k (h (c (fieldInput x s))) := by
    filter_upwards [noNews hf hx hg hz, e] with s a b
    rw [a, b, hr]
  filter_upwards [condDistrib_of_factor (surfaceLaw' g x) (hz.comp measurable_fst).aemeasurable (fieldInput_aemeasurable' hf hx hg)
    hc hh k e'] with s a
  exact a.trans (by rw [hr])

section Targets
variable (hf : FieldInputMeasurable) (h : FieldsDecide')
include hf h

theorem U8_7c_from' : U8_7c_actual' := by
  intro κ Ω _ x T hx hsh hT hl g hg _ K hK
  have := (P589.surface_core κ x hx).1
  obtain ⟨k, hk, e⟩ := h κ Ω x T hx hsh hT hl g hg K hK
  have hz : Measurable fun ω => restrictProfiles K (surfaceProfiles g x T ω) :=
    (restrictProfiles_measurable K).comp (hl g).2.1
  have hF := P589.inputFields_measurable P589.gaugeTarget_measurable g
  have hL : Measurable fun v : FieldInput => gaugeLoop g v.1.2.1.1 := (gaugeLoop_measurable g).comp (by fun_prop)
  filter_upwards [given_between' hf hx hg hz k e hF measurable_id fun _ => rfl,
    given_between' hf hx hg hz k e (hF.prodMk hL) measurable_fst fun _ => rfl] with s a b
  exact b.trans a.symm

theorem U8_7e_from' : U8_7e_actual' := by
  intro κ Ω _ x T hx hsh hT hl g hg _ K hK
  have := (P589.surface_core κ x hx).1
  obtain ⟨k, hk, e⟩ := h κ Ω x T hx hsh hT hl g hg K hK
  have hz : Measurable fun ω => restrictProfiles K (surfaceProfiles g x T ω) :=
    (restrictProfiles_measurable K).comp (hl g).2.1
  have hF := P589.inputFields_measurable P589.gaugeTarget_measurable g
  have hL : Measurable fun v : FieldInput => gaugeLoop g v.1.2.1.1 := (gaugeLoop_measurable g).comp (by fun_prop)
  filter_upwards [given_between' hf hx hg hz k e measurable_id hF fun _ => rfl,
    given_between' hf hx hg hz k e (hF.prodMk hL) measurable_fst fun _ => rfl] with s a b
  exact a.trans b.symm

end Targets

/-- P8.7 from its two halves and the product over disjoint balls given the embedded input. -/
theorem P8_7_of' (hf : FieldInputMeasurable) (hc : U8_7c_actual') (he : U8_7e_actual') (hp : L7_20_product_actual) :
    P8_7_actual' := by
  intro κ Ω _ x T hx hsh hT hl g hg _
  have := (P589.surface_core κ x hx).1
  have one (K : Set ℂ) (hK : IsCompact K) :
      let Z := fun s : Ω × S10.WallSample => restrictProfiles K (surfaceProfiles g x T s.1)
      ∀ᵐ s ∂surfaceLaw' g x, condDistrib Z (fieldInput x) (surfaceLaw' g x) (fieldInput x s) =
        condDistrib Z (fun s => inputFields g (fieldInput x s)) (surfaceLaw' g x) (inputFields g (fieldInput x s)) := by
    filter_upwards [he κ Ω x T hx hsh hT hl g hg K hK, hc κ Ω x T hx hsh hT hl g hg K hK] with s a b
    exact a.trans b
  refine ⟨one, ?_⟩
  have h1 := fst_surfaceLaw' hf hx hg
  have h2 := fieldInput_aemeasurable' hf hx hg
  have hF := P589.inputFields_measurable P589.gaugeTarget_measurable g
  have hX := (P589.SurfaceInputMeasurable_of κ Ω x hx).2
  have hFs : AEMeasurable (fun s => inputFields g (fieldInput x s)) (surfaceLaw' g x) := hF.comp_aemeasurable h2
  have q : Measure.QuasiMeasurePreserving Prod.fst (surfaceLaw' g x) x.primary.law :=
    ⟨measurable_fst, h1.le.absolutelyContinuous⟩
  let Z : Ω → ℕ → SurfaceProfiles := fun ω i => restrictProfiles (protectedBall i) (surfaceProfiles g x T ω)
  have hZ : Measurable Z := Measurable.of_eval fun i => (restrictProfiles_measurable _).comp (hl g).2.1
  -- for each finite s the two conditional laws agree after `keep s`
  have key : ∀ s : Finset ℕ, ∀ᵐ v ∂surfaceLaw' g x,
      (condDistrib (fun s : Ω × S10.WallSample => Z s.1) (fun s => inputFields g (fieldInput x s)) (surfaceLaw' g x)
        (inputFields g (fieldInput x v))).map (keep s) =
      (condDistrib Z (surfaceInput x) x.primary.law (surfaceInput x v.1)).map (keep s) := by
    intro s
    let K : Set ℂ := ⋃ i ∈ s, protectedBall i
    have hK : IsCompact K := s.isCompact_biUnion fun i _ => protectedBall_compact i
    let r : SurfaceProfiles → ℕ → SurfaceProfiles := fun v => keep s fun i => restrictProfiles (protectedBall i) v
    have hrm : Measurable r := (keep_measurable s).comp (Measurable.of_eval fun i => restrictProfiles_measurable _)
    have hzK : Measurable fun ω => restrictProfiles K (surfaceProfiles g x T ω) :=
      (restrictProfiles_measurable K).comp (hl g).2.1
    have er : (r ∘ fun ω => restrictProfiles K (surfaceProfiles g x T ω)) = keep s ∘ Z := by
      funext ω i
      by_cases hi : i ∈ s
      · simp only [r, Function.comp_apply, keep, hi, ite_true, Z]
        exact restrictProfiles_comp (subset_biUnion_of_mem (u := fun i => protectedBall i) hi) _
      · simp only [r, Function.comp_apply, keep, hi, ite_false]
    have e1 := ae_of_ae_map hX (condDistrib_comp hX hzK.aemeasurable hrm)
    have e2 := ae_of_ae_map hX (condDistrib_comp hX hZ.aemeasurable (keep_measurable s))
    have e3 := ae_of_ae_map hFs (condDistrib_comp hFs (hzK.comp measurable_fst).aemeasurable hrm)
    have e4 := ae_of_ae_map hFs (condDistrib_comp hFs (hZ.comp measurable_fst).aemeasurable (keep_measurable s))
    have er' : (r ∘ (fun ω => restrictProfiles K (surfaceProfiles g x T ω)) ∘ Prod.fst (β := S10.WallSample)) =
        keep s ∘ Z ∘ Prod.fst := by rw [← Function.comp_assoc, er, Function.comp_assoc]
    rw [er] at e1
    rw [er'] at e3
    filter_upwards [q.ae e1, q.ae e2, e3, e4, one K hK, noNews hf hx hg hzK] with v a b c d e n
    rw [Kernel.map_apply _ hrm] at a c
    rw [Kernel.map_apply _ (keep_measurable s)] at b d
    exact d.symm.trans (c.trans ((congrArg (Measure.map r) (e.symm.trans n)).trans (a.symm.trans b)))
  have hprod := ae_of_ae_map hX (hp κ Ω x T hx hT hl g hg)
  refine products_of_map (surfaceLaw' g x) hFs _ _ ?_
  filter_upwards [ae_all_iff.2 key, q.ae hprod] with v hv hq s hs A hA
  have hm : ∀ t : Finset ℕ, MeasurableSet {z : ℕ → SurfaceProfiles | ∀ i ∈ t, z i ∈ A i} := fun t => by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurable_pi_apply i (hA i)
  have move : ∀ t ⊆ s, condDistrib (fun s : Ω × S10.WallSample => Z s.1) (fun s => inputFields g (fieldInput x s))
        (surfaceLaw' g x) (inputFields g (fieldInput x v)) {z | ∀ i ∈ t, z i ∈ A i} =
      condDistrib Z (surfaceInput x) x.primary.law (surfaceInput x v.1) {z | ∀ i ∈ t, z i ∈ A i} := fun t ht => by
    have := congrArg (fun m : Measure (ℕ → SurfaceProfiles) => m {z | ∀ i ∈ t, z i ∈ A i}) (hv s)
    simp only [Measure.map_apply (keep_measurable s) (hm t), keep_event s A t ht] at this
    exact this
  have each : ∀ i ∈ s, _ := fun i hi => move {i} (Finset.singleton_subset_iff.2 hi)
  simp only [Finset.mem_singleton, forall_eq] at each
  exact (move s subset_rfl).trans ((hq s hs A hA).trans (Finset.prod_congr rfl fun i hi => (each i hi).symm))

/-- P8.7 itself. -/
theorem P8_7_of (hf : FieldInputMeasurable) (hc : I01.U8_7c_actual) (he : I01.U8_7e_actual) (hp : L7_20_product_actual) :
    I01.P8_7_actual := P8_7_of' hf hc he hp

end CriticalFK.P704
