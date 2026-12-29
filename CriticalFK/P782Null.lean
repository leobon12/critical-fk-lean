import CriticalFK.P623Plan
import CriticalFK.P614Whole
import CriticalFK.P618Pole
import CriticalFK.P495CountingSelection

/-! P782, part 3: under the based counting measure the loop is simple, three area marks are
distinct, and the area does not charge the loop. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P782
open ST3 S08

local instance : PolishSpace LoopCollection := collection_polish
local instance : PolishSpace Loop := loop_polish

/-- A fixed point of the sphere is on no loop. -/
theorem fixed_point (hW : S43.WholePlane) (hM : S43.WholePlaneMobius) (hN : S49.LoopNames)
    (z : Sphere) : ∀ᵐ Γ ∂S49.whole, ∀ i : Occurrence Γ, z ∉ (occurrenceLoop i).trace := by
  induction z using OnePoint.rec with
  | infty => exact P618.no_pole hW hM hN
  | coe w =>
    let f := Lib.SphereTopology.toPole w
    have he : S49.whole.map (mapCollection f) = S49.whole :=
      congrArg (fun μ : ProbabilityMeasure LoopCollection => (μ : Measure LoopCollection))
        (P614.toPole_law_invariant hM hN.2.1 w)
    have h := ae_of_ae_map (mapCollection_continuous f).measurable.aemeasurable
      (he.symm ▸ P618.no_pole hW hM hN)
    filter_upwards [h] with Γ hΓ i hi
    obtain ⟨b, hb⟩ := mapCollection_spec f Γ
    refine hΓ (b i) ?_
    rw [hb, P38.loop_map_trace]
    exact ⟨_, hi, Lib.SphereTopology.toPole_self w⟩

def onLoop : Set ((ST2.State × LoopCollection) × Sphere) :=
  {a | ∃ i : Occurrence a.1.2, a.2 ∈ (occurrenceLoop i).trace}

theorem measurableSet_onLoop : MeasurableSet onLoop :=
  P495.measurableSet_exists_occurrence
    (A := (ST2.State × LoopCollection) × Sphere) (Γ := fun a => a.1.2) measurable_fst.snd
    (R := {x | x.1.2 ∈ x.2.trace})
    ((measurable_snd.prodMk measurable_fst.snd) P170.measurableSet_trace)

def areaKernel : Kernel (ST2.State × LoopCollection) Sphere :=
  ⟨fun y => (y.1.2 : Measure Sphere), P49.state_area_measurable.comp measurable_fst⟩

instance : IsMarkovKernel areaKernel :=
  ⟨fun y => inferInstanceAs (IsProbabilityMeasure (y.1.2 : Measure Sphere))⟩

/-- The area of a state charges no loop of the independent collection. -/
theorem area_null (hW : S43.WholePlane) (hM : S43.WholePlaneMobius) (hN : S49.LoopNames)
    (P : Measure ST2.State) [SFinite P] : ∀ᵐ y ∂P.prod S49.whole, ∀ i : Occurrence y.2,
      (y.1.2 : Measure Sphere) (occurrenceLoop i).trace = 0 := by
  have : IsProbabilityMeasure S49.whole :=
    inferInstanceAs (IsProbabilityMeasure (S49.wholeP : Measure LoopCollection))
  have hm : MeasurableSet {y : ST2.State × LoopCollection |
      areaKernel y {z | (y, z) ∈ onLoop} = 0} :=
    (Kernel.measurable_kernel_prodMk_left (κ := areaKernel) measurableSet_onLoop)
      (measurableSet_singleton 0)
  have key : ∀ᵐ y ∂P.prod S49.whole, areaKernel y {z | (y, z) ∈ onLoop} = 0 := by
    refine (Measure.ae_prod_iff_ae_ae hm).2 (ae_of_all _ fun s => ?_)
    have hs : MeasurableSet {a : Sphere × LoopCollection | ((s, a.2), a.1) ∉ onLoop} :=
      (((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
        measurableSet_onLoop).compl
    have h1 : ∀ᵐ z ∂(s.2 : Measure Sphere), ∀ᵐ Γ ∂S49.whole, ((s, Γ), z) ∉ onLoop :=
      ae_of_all _ fun z => (fixed_point hW hM hN z).mono fun Γ hΓ hz => by
        obtain ⟨i, hi⟩ := hz
        exact hΓ i hi
    have h2 := (Measure.ae_ae_comm hs).1 h1
    exact h2.mono fun Γ hΓ => measure_eq_zero_iff_ae_notMem.2 hΓ
  refine key.mono fun y hy i => ?_
  have hsub : (occurrenceLoop i).trace ⊆ {z | (y, z) ∈ onLoop} := fun z hz => ⟨i, hz⟩
  exact measure_mono_null hsub hy

/-! ## The based counting measure -/

theorem based_kernel_measurable : Measurable (fun x : ST2.State × LoopCollection =>
    ((loopCounting x.2).restrict {L | surroundsZero L}).map
      fun L => ((x.1, x.2, L, false) : DecoratedPalmPoint)) := by
  let κ : Kernel (ST2.State × LoopCollection) Loop :=
    (P170.countingKernel.restrict P170.measurableSet_surrounds).comap Prod.snd measurable_snd
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have hj : Measurable (fun a : (ST2.State × LoopCollection) × Loop =>
      ((a.1.1, a.1.2, a.2, false) : DecoratedPalmPoint)) := by fun_prop
  have h := Kernel.measurable_kernel_prodMk_left (κ := κ) (hj hA)
  convert h using 1
  funext x
  have hx : Measurable (fun L : Loop => ((x.1, x.2, L, false) : DecoratedPalmPoint)) := by
    fun_prop
  rw [Measure.map_apply hx hA, Kernel.comap_apply, Kernel.restrict_apply]
  rfl

/-- Almost sure properties of the sphere with its collection pass to the based measure, and
the marked loop is a loop of the collection. No measurability of the property is needed. -/
theorem based_ae {Q : ST2.State × LoopCollection → Prop}
    (h : ∀ᵐ y ∂(ST2.Pcrit : Measure ST2.State).prod (cle4Law : Measure LoopCollection), Q y) :
    ∀ᵐ x ∂P623.basedPalm, Q (x.1, x.2.1) ∧
      ∃ i : Occurrence x.2.1, occurrenceLoop i = x.2.2.1 := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hf : Measurable (fun x : DecoratedPalmPoint => (x.1, x.2.1)) := by fun_prop
  have hR : MeasurableSet {x : DecoratedPalmPoint |
      (x.1, x.2.1) ∉ N ∧ ∃ i : Occurrence x.2.1, occurrenceLoop i = x.2.2.1} := by
    refine (hf hNm).compl.inter (P495.measurableSet_exists_occurrence
      (A := DecoratedPalmPoint) (Γ := fun x => x.2.1) measurable_snd.fst
      (R := {a | a.2 = a.1.2.2.1}) ?_)
    exact measurableSet_eq_fun measurable_snd measurable_fst.snd.snd.fst
  refine (P49.ae_bind_of_measurable based_kernel_measurable.aemeasurable hR ?_).mono
    fun x hx => ⟨not_not.1 fun hq => hx.1 (hN hq), hx.2⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with y hy
  have hj : Measurable (fun L : Loop => ((y.1, y.2, L, false) : DecoratedPalmPoint)) := by
    fun_prop
  refine (ae_map_iff hj.aemeasurable hR).2 (ae_restrict_of_ae ?_)
  exact P189.ae_counting.2 fun i => ⟨hy, i, rfl⟩

theorem marks_distinct (hr : S01.U2_4_Resampling) :
    ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State),
      ∀ᵐ p ∂ST2.threeAreaMarks (s.2 : Measure Sphere), ST2.DistinctMarks p := by
  let κ : Kernel ST2.State (ST2.State × (Fin 3 → ST2.Sphere)) :=
    ⟨_, P49.threeMarkKernel_measurable⟩
  have h : ∀ᵐ sp ∂(κ ∘ₘ (ST2.Pcrit : Measure ST2.State)), ST2.DistinctMarks sp.2 := hr.distinct
  filter_upwards [Measure.ae_ae_of_ae_comp h] with s hs
  exact ae_of_ae_map measurable_prodMk_left.aemeasurable hs

/-- **What the change of marks needs**, for almost every point of the based measure. -/
theorem based_good (hW : S43.WholePlane) (hr : S01.U2_4_Resampling) (hN : S49.LoopNames)
    (hM : S43.WholePlaneMobius) : ∀ᵐ x ∂P623.basedPalm, x.2.2.1.IsSimple ∧
      ∀ᵐ p ∂ST2.threeAreaMarks (x.1.2 : Measure Sphere),
        ST2.DistinctMarks p ∧ p 2 ∉ x.2.2.1.trace := by
  have hw : S49.whole = (cle4Law : Measure LoopCollection) :=
    congrArg (fun μ : ProbabilityMeasure LoopCollection => (μ : Measure LoopCollection)) hN.2.2.2
  have h1 : ∀ᵐ y ∂(ST2.Pcrit : Measure ST2.State).prod (cle4Law : Measure LoopCollection),
      y.2.IsSimpleDisjoint :=
    Measure.quasiMeasurePreserving_snd.ae (hw ▸ P618.whole_simple hW hM hN)
  have h2 := hw ▸ area_null hW hM hN (ST2.Pcrit : Measure ST2.State)
  have h3 : ∀ᵐ y ∂(ST2.Pcrit : Measure ST2.State).prod (cle4Law : Measure LoopCollection),
      ∀ᵐ p ∂ST2.threeAreaMarks (y.1.2 : Measure Sphere), ST2.DistinctMarks p :=
    Measure.quasiMeasurePreserving_fst.ae (marks_distinct hr)
  filter_upwards [based_ae (h1.and (h2.and h3))] with x hx
  obtain ⟨⟨hs, ha, hd⟩, i, hi⟩ := hx
  refine ⟨hi ▸ hs.1 i, hd.and ?_⟩
  have h0 : (x.1.2 : Measure Sphere) x.2.2.1.trace = 0 := hi ▸ ha i
  rw [P49.threeAreaMarks_eq_pi]
  exact (measurePreserving_eval (fun _ : Fin 3 => (x.1.2 : Measure Sphere)) 2).quasiMeasurePreserving.ae
    (measure_eq_zero_iff_ae_notMem.1 h0)

end CriticalFK.P782
