import CriticalFK.P1826Unique
import CriticalFK.P1826Colour
import CriticalFK.P704Plan

/-! P1826: `P704.Gap1`. First half: `marks_unique` and Lusin--Souslin (`recover`). Second half: given state and loops the marks are
drawn from the area, and the colour number has only countably many values (`mainLimit_mem`); a countable union of null sets is null. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1826
open I01 ST3 P704

section Transfer
variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω}

/-- What holds for almost every sampled sphere holds for the sphere of almost every surface, of both kinds. -/
theorem surface_ae (hx : IsSurface κ x) {P : S09.SphereSample → Prop} (h : ∀ᵐ y ∂S09.sphereSamplingLaw, P y) :
    ∀ᵐ ω ∂x.primary.law, P (x.sphere ω).1 := by
  have h1 := P192.marked_of_sample h
  cases κ with
  | free => exact P705.free_ae hx (h1.mono fun z hz _ => hz)
  | unit n => exact ae_of_ae_map hx.2.2.1.aemeasurable (hx.2.2.2.2.2.1.ae_le (ae_restrict_of_ae h1))

theorem spatial_ae (hx : IsSurface κ x) : ∀ᵐ ω ∂x.primary.law, x.SpatialComparison ω := by
  cases κ with
  | free => exact hx.1.2.2.2.2.2
  | unit n => exact hx.2.2.2.2.2.2.2.1

/-- A Borel set which is null for the marks given every state is null for the sampled sphere. -/
theorem sample_off {E : Set S09.SphereSample} (hE : MeasurableSet E)
    (h : ∀ a : ST2.State × LoopCollection, ST2.threeAreaMarks (a.1.2 : Measure ST2.Sphere) {q | (a,q) ∈ E} = 0) :
    ∀ᵐ y ∂S09.sphereSamplingLaw, y ∉ E := by
  refine P189.ae_bind P189.sampling_measurable.aemeasurable hE (fun _ => id) (ae_of_all _ fun a => ?_)
  rw [Measure.map_apply measurable_prodMk_left hE]
  exact h a

/-- The same with the height. -/
theorem core_off (hx : IsSurface κ x) {E : Set (P704.Core × P704.Marks)} (hE : MeasurableSet E)
    (h : ∀ c : P704.Core, ST2.threeAreaMarks (c.1.1.2 : Measure ST2.Sphere) {q | (c,q) ∈ E} = 0) :
    ∀ᵐ ω ∂x.primary.law, (((x.sphere ω).1.1,x.height ω),(x.sphere ω).1.2) ∉ E := by
  cases κ with
  | free =>
    let g : S09.SphereSample × ℝ → P704.Core × P704.Marks := fun p => ((p.1.1,p.2),p.1.2)
    have hg : Measurable g := by fun_prop
    let N : Set S09.SphereSample := {y | gaussianReal 0 1 (Prod.mk y ⁻¹' (g ⁻¹' E)) = 0}ᶜ
    have hN : MeasurableSet N := ((measurable_measure_prodMk_left (hg hE)) (measurableSet_singleton 0)).compl
    have h1 : ∀ᵐ y ∂S09.sphereSamplingLaw, y ∉ N := by
      refine sample_off hN fun a => measure_eq_zero_iff_ae_notMem.2 ?_
      have := P705.marks_probability a.1
      have hm : MeasurableSet {p : ℝ × P704.Marks | ((a,p.1),p.2) ∉ E} :=
        ((by fun_prop : Measurable fun p : ℝ × P704.Marks => (((a,p.1),p.2) : P704.Core × P704.Marks)) hE).compl
      have h2 : ∀ᵐ t ∂gaussianReal 0 1, ∀ᵐ q ∂ST2.threeAreaMarks (a.1.2 : Measure ST2.Sphere), ((a,t),q) ∉ E :=
        ae_of_all _ fun t => measure_eq_zero_iff_ae_notMem.1 (h (a,t))
      filter_upwards [(Measure.ae_ae_comm (p := fun t q => ((a,t),q) ∉ E) hm).1 h2] with q hq
      exact not_not.2 (measure_eq_zero_iff_ae_notMem.2 hq)
    have h3 : ∀ᵐ v ∂pairContinuumClass, (v.1.1,v.2) ∉ g ⁻¹' E := by
      have hm : MeasurableSet ((fun v : S09.SphereMarked × ℝ => (v.1.1,v.2)) ⁻¹' (g ⁻¹' E)) :=
        (by fun_prop : Measurable fun v : S09.SphereMarked × ℝ => (v.1.1,v.2)) (hg hE)
      refine measure_eq_zero_iff_ae_notMem.1 ((Measure.measure_prod_null hm).2 ?_)
      exact ae_restrict_of_ae ((P192.marked_of_sample h1).mono fun z hz => not_not.1 hz)
    exact ae_of_ae_map (hx.1.2.1.prodMk hx.1.2.2.1).aemeasurable (hx.1.2.2.2.1.ae_le h3)
  | unit n =>
    have h1 := surface_ae (κ := .unit n) hx (sample_off (E := {y | ((y.1,(0 : ℝ)),y.2) ∈ E})
      ((by fun_prop : Measurable fun y : S09.SphereSample => (((y.1,(0 : ℝ)),y.2) : P704.Core × P704.Marks)) hE) fun a => h (a,0))
    filter_upwards [h1, hx.2.2.2.2.1] with ω h2 h3
    rw [h3]
    exact h2

end Transfer

/-- The labels in the two charts tell the marks. -/
theorem marks_from_labels (h9 : S08.P5_9) (hW : S43.WholePlane) (hM : S43.WholePlaneMobius) {Ω : Type} [MeasurableSpace Ω]
    {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) : MarksFromLabels x := by
  have : StandardBorelSpace ST2.State := P189.state_standard
  have : PolishSpace LoopCollection := collection_polish
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (good_ae h9 hW hM))
  have hgood : ∀ y ∉ N, Good y := fun y hy => by by_contra hc; exact hy (hN hc)
  let s : Label × P704.Marks → S09.SphereSample := fun p => (p.1.1.1,p.2)
  have hs : Measurable s := by fun_prop
  have hi : InjOn (fun p : Label × P704.Marks => (p.1,gaugeLabel p)) (s ⁻¹' N)ᶜ := by
    rintro ⟨v, p⟩ hp ⟨w, q⟩ hq h
    obtain ⟨rfl, h2⟩ := Prod.mk.inj h
    have h3 : gaugeTarget .marks (v.1.1,p) = gaugeTarget .marks (v.1.1,q) := congrArg (fun u : Label => u.1.1) h2
    exact Prod.ext rfl (marks_unique (hgood _ hp) (hgood _ hq) h3)
  obtain ⟨ρ, h1, h2⟩ := recover (measurable_fst.prodMk gaugeLabel_measurable) (hs hNm).compl hi
    (measurable_snd (α := Label) (β := P704.Marks))
  refine ⟨ρ, h1, ?_⟩
  filter_upwards [surface_ae hx (measure_eq_zero_iff_ae_notMem.1 hN0)] with ω hω
  have h3 := h2 (label .sphere x ω,(x.sphere ω).1.2) (by simpa [s, label, coreData, gaugeTarget] using hω)
  rw [label_marks]
  exact h3

/-- Pairs (core, marks) for which some side value r makes ((core, r), marks) fall into A. -/
def shadow (A : Set (Label × P704.Marks)) : Set (P704.Core × P704.Marks) :=
  {p | ∃ r ∈ sideValues p.1.1, ((p.1,r),p.2) ∈ A}

theorem shadow_measurable {A : Set (Label × P704.Marks)} (hA : MeasurableSet A) : MeasurableSet (shadow A) := by
  let κ : Kernel (P704.Core × P704.Marks) Loop := P170.countingKernel.comap (fun p => p.1.1.2) (by fun_prop)
  let B (b : Bool) : Set ((P704.Core × P704.Marks) × Loop) := {q | ((q.1.1,S08.sideArea (q.1.1.1.1,q.2,b)),q.1.2) ∈ A}
  have hB (b : Bool) : MeasurableSet (B b) := by
    have h1 : Measurable fun q : (P704.Core × P704.Marks) × Loop => S08.sideArea (q.1.1.1.1,q.2,b) :=
      P170.measurable_sideArea.comp (measurable_fst.fst.fst.fst.prodMk (measurable_snd.prodMk measurable_const))
    exact ((measurable_fst.fst.prodMk h1).prodMk measurable_fst.snd) hA
  have hc (b : Bool) : MeasurableSet {p | κ p (Prod.mk p ⁻¹' B b) = 0}ᶜ :=
    ((Kernel.measurable_kernel_prodMk_left (hB b)) (measurableSet_singleton 0)).compl
  have hr (r : ℝ) : MeasurableSet {p : P704.Core × P704.Marks | ((p.1,r),p.2) ∈ A} :=
    (by fun_prop : Measurable fun p : P704.Core × P704.Marks => (((p.1,r),p.2) : Label × P704.Marks)) hA
  have hiff (b : Bool) (p : P704.Core × P704.Marks) : p ∈ {p | κ p (Prod.mk p ⁻¹' B b) = 0}ᶜ ↔
      ∃ i : Occurrence p.1.1.2, ((p.1,S08.sideArea (p.1.1.1,occurrenceLoop i,b)),p.2) ∈ A := by
    have h1 : κ p (Prod.mk p ⁻¹' B b) = 0 ↔ ∀ i : Occurrence p.1.1.2, occurrenceLoop i ∉ Prod.mk p ⁻¹' B b :=
      measure_eq_zero_iff_ae_notMem.trans (P189.ae_counting (p := fun L => L ∉ Prod.mk p ⁻¹' B b))
    rw [mem_compl_iff, mem_ofPred_eq, h1]
    push Not
    rfl
  convert ((hr 0).union (hr 1)).union (MeasurableSet.iUnion hc) using 1
  ext p
  rw [mem_union, mem_union, mem_iUnion]
  simp only [hiff]
  constructor
  · rintro ⟨r, (rfl | rfl) | ⟨i, b, rfl⟩, h⟩
    exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr ⟨b, i, h⟩]
  · rintro ((h | h) | ⟨b, i, h⟩)
    exacts [⟨0, Or.inl (Or.inl rfl), h⟩, ⟨1, Or.inl (Or.inr rfl), h⟩, ⟨_, Or.inr ⟨i, b, rfl⟩, h⟩]

/-- The marks are spread like area, also given the colour number. -/
theorem marks_spread (h9 : S08.P5_9) (hW : S43.WholePlane) (hM : S43.WholePlaneMobius) {Ω : Type} [MeasurableSpace Ω]
    {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) : MarksSpread x := by
  have : IsProbabilityMeasure x.primary.law := (P589.surface_core κ x hx).1
  have hl : Measurable (label .sphere x) := label_measurable hx .sphere
  have hm : Measurable fun ω => (x.sphere ω).1.2 := (P589.surface_core κ x hx).2.2.1.fst.snd
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  rw [Measure.map_apply (hl.prodMk hm) hA]
  have hk : Measurable fun v => marksKernel v (Prod.mk v ⁻¹' A) := Kernel.measurable_kernel_prodMk_left hA
  have h1 : ∀ᵐ ω ∂x.primary.law, marksKernel (label .sphere x ω) (Prod.mk (label .sphere x ω) ⁻¹' A) = 0 := by
    rw [Measure.compProd_apply hA, lintegral_eq_zero_iff hk] at h0
    exact ae_of_ae_map hl.aemeasurable h0
  let A' : Set (Label × P704.Marks) := {p | marksKernel p.1 (Prod.mk p.1 ⁻¹' A) = 0} ∩ A
  have hA' : MeasurableSet A' := (measurable_fst (hk (measurableSet_singleton 0))).inter hA
  have h2 := core_off hx (shadow_measurable hA') fun c => by
    have e : {q : P704.Marks | (c,q) ∈ shadow A'} = ⋃ r ∈ sideValues c.1, {q | ((c,r),q) ∈ A'} := by
      ext q; simp [shadow]
    rw [e, measure_biUnion_null_iff (sideValues_countable _)]
    intro r _
    by_cases hr : marksKernel (c,r) (Prod.mk (c,r) ⁻¹' A) = 0
    · exact measure_mono_null (fun q hq => hq.2) hr
    · convert measure_empty (μ := ST2.threeAreaMarks (c.1.1.2 : Measure ST2.Sphere))
      ext q
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun hq => hr hq.1
  have h3 : ∀ᵐ y ∂S09.sphereSamplingLaw, (∀ z, (y.1.1.2 : Measure ST3.Sphere) {z} = 0) ∧
      ∀ i : Occurrence y.1.2, (occurrenceLoop i).IsSimple ∧ (OnePoint.infty : ST3.Sphere) ∉ (occurrenceLoop i).trace ∧
        (y.1.1.2 : Measure ST3.Sphere) (occurrenceLoop i).trace = 0 := by
    filter_upwards [P705.good_sample (P1577.CLE4SphereLaw_of hW hM) h9, P192.loops_two_sided h9,
      P705.sample_of_base (p := fun a => ∀ z, (a.1.2 : Measure ST3.Sphere) {z} = 0)
        (Measure.quasiMeasurePreserving_fst.ae (P54.no_atoms_of_resampling P513.resampling))] with y a b c
    exact ⟨c, fun i => ⟨(a.2 i).1, (a.2 i).2.1, (P192.two_sided_facts (b i)).2.1⟩⟩
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [h1, h2, surface_ae hx h3, spatial_ae hx] with ω k1 k2 k3 k4 hω
  have k5 := mainLimit_mem k4 k3.1 k3.2
  have e : label .sphere x ω = (((x.sphere ω).1.1,x.height ω),mainLimit x ω) := by simp [label, coreData, gaugeTarget]
  refine k2 ⟨mainLimit x ω, k5, ?_⟩
  rw [e] at k1
  refine ⟨k1, ?_⟩
  change (label .sphere x ω,(x.sphere ω).1.2) ∈ A at hω
  rwa [e] at hω

theorem Gap1_of (h9 : CriticalFK.S08.P5_9) (hW : CriticalFK.S43.WholePlane) (hM : CriticalFK.S43.WholePlaneMobius) :
    CriticalFK.P704.Gap1 := fun _ _ _ _ hx => ⟨marks_from_labels h9 hW hM hx, marks_spread h9 hW hM hx⟩

end CriticalFK.P1826
#print axioms CriticalFK.P1826.Gap1_of
