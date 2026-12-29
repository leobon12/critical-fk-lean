import CriticalFK.P495Plan

/-! P743, the second piece of the plan of P495: drawing three new area marks on a cut record
gives the marked sphere, also after the restriction to a window of the perimeter and for
both values of the fair side. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P743
open S48 S09 S08 ST3 P495

/-- The fair bit, or its opposite for the side `true`. -/
def turn (side b : Bool) : Bool := if side then !b else b

theorem fairSide_turn (side : Bool) : fairSide.map (turn side) = fairSide := by
  have hm (s : Bool) : Measurable (turn s) := measurable_of_countable _
  cases side
  · have e : turn false = id := by funext b; simp [turn]
    rw [e, Measure.map_id]
  · rw [fairSide, Measure.map_add _ _ (hm _), Measure.map_smul _ (hm _).aemeasurable,
      Measure.map_smul _ (hm _).aemeasurable, Measure.map_dirac' (hm _),
      Measure.map_dirac' (hm _), add_comm]
    simp [turn]

/-- Three new area marks on a decorated sphere with a marked loop. -/
def markKernel (side : Bool) (d : DecoratedPalmPoint) : Measure SphereMarked :=
  (ST2.threeAreaMarks (d.1.2 : Measure Sphere)).map
    (fun p => (((d.1, d.2.1), p), d.2.2.1, turn side d.2.2.2))

theorem sphereResampling_eq (r : CutRecord) (side : Bool) :
    sphereResampling r side = markKernel side r.1 := rfl

theorem measurable_turn (side : Bool) : Measurable (turn side) := measurable_of_countable _

theorem markKernel_measurable (side : Bool) : Measurable (markKernel side) := by
  let κ : Kernel DecoratedPalmPoint Sphere :=
    ⟨fun d => d.1.2, P49.state_area_measurable.comp measurable_fst⟩
  have : IsMarkovKernel κ :=
    ⟨fun d => inferInstanceAs (IsProbabilityMeasure (d.1.2 : Measure Sphere))⟩
  let τ := (κ ×ₖ (κ ×ₖ κ)).map (fun p => ![p.1, p.2.1, p.2.2])
  let g : DecoratedPalmPoint × (Fin 3 → Sphere) → SphereMarked :=
    fun q => (((q.1.1, q.1.2.1), q.2), q.1.2.2.1, turn side q.1.2.2.2)
  have hg : Measurable g :=
    ((measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk measurable_snd).prodMk
      (measurable_fst.snd.snd.fst.prodMk
        ((measurable_turn side).comp measurable_fst.snd.snd.snd))
  have hm := (((Kernel.deterministic (id : DecoratedPalmPoint → _) measurable_id) ×ₖ τ).map
    g).measurable
  convert hm using 1
  funext d
  rw [Kernel.map_apply _ hg, Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod,
    Measure.map_map hg measurable_prodMk_left, Kernel.map_apply _ P11.measurable_triple,
    Kernel.prod_apply, Kernel.prod_apply]
  rfl

theorem sphereResampling_measurable (side : Bool) :
    Measurable (fun r => sphereResampling r side) :=
  (markKernel_measurable side).comp measurable_fst

/-- Marks first or loop first: the same law over one sphere. -/
theorem marks_swap (x : ST2.State × LoopCollection) (side : Bool) :
    (((loopCounting x.2).prod fairSide).map
        (fun y => ((x.1, x.2, y.1, y.2) : DecoratedPalmPoint))).bind (markKernel side) =
      ((ST2.threeAreaMarks (x.1.2 : Measure Sphere)).map (fun p => (x, p))).bind
        (fun y : SphereSample => ((loopCounting y.1.2).prod fairSide).map (fun p => (y, p))) := by
  have := P49.threeAreaMarks_probability (x.1.2 : Measure Sphere)
  have hturn : ((loopCounting x.2).prod fairSide).map (Prod.map id (turn side)) =
      (loopCounting x.2).prod fairSide := by
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_turn side), Measure.map_id,
      fairSide_turn]
  have hp : Measurable (Prod.map (id : Loop → Loop) (turn side)) :=
    measurable_id.prodMap (measurable_turn side)
  ext A hA
  have hy : Measurable (fun y : Loop × Bool => ((x.1, x.2, y.1, y.2) : DecoratedPalmPoint)) := by
    fun_prop
  let I : (Loop × Bool) × (Fin 3 → Sphere) → ℝ≥0∞ :=
    fun q => A.indicator 1 (((x, q.2), q.1) : SphereMarked)
  have hI : Measurable I :=
    (measurable_one.indicator hA).comp
      ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
  rw [Measure.bind_apply hA (markKernel_measurable side).aemeasurable,
    Measure.bind_apply hA P189.marking_measurable.aemeasurable,
    lintegral_map (f := fun d => markKernel side d A)
      ((Measure.measurable_coe hA).comp (markKernel_measurable side)) hy,
    lintegral_map (f := fun y : SphereSample =>
        (((loopCounting y.1.2).prod fairSide).map (fun p => ((y, p) : SphereMarked))) A)
      ((Measure.measurable_coe hA).comp P189.marking_measurable) measurable_prodMk_left]
  have e1 (y : Loop × Bool) : markKernel side (x.1, x.2, y.1, y.2) A =
      ∫⁻ p, I (Prod.map id (turn side) y, p) ∂ST2.threeAreaMarks (x.1.2 : Measure Sphere) := by
    have hf : Measurable (fun p : Fin 3 → Sphere =>
        (((x, p), y.1, turn side y.2) : SphereMarked)) :=
      measurable_prodMk_left.prodMk measurable_const
    change ((ST2.threeAreaMarks (x.1.2 : Measure Sphere)).map
      (fun p => (((x, p), y.1, turn side y.2) : SphereMarked))) A = _
    rw [← lintegral_indicator_one hA, lintegral_map (measurable_one.indicator hA) hf]
    rfl
  have e2 (p : Fin 3 → Sphere) : (((loopCounting x.2).prod fairSide).map
      (fun q => (((x, p), q) : SphereMarked))) A =
      ∫⁻ y, I (y, p) ∂(loopCounting x.2).prod fairSide := by
    rw [← lintegral_indicator_one hA,
      lintegral_map (measurable_one.indicator hA) measurable_prodMk_left]
  simp_rw [e1]
  refine Eq.trans ?_ (lintegral_congr e2).symm
  rw [← lintegral_map (f := fun y => ∫⁻ p, I (y, p) ∂ST2.threeAreaMarks (x.1.2 : Measure Sphere))
    hI.lintegral_prod_right' hp, hturn]
  exact lintegral_lintegral_swap hI.aemeasurable

/-- New marks on the Palm measure give the marked sphere, for both sides. -/
theorem palm_bind (side : Bool) :
    criticalDecoratedPalm.bind (markKernel side) = sphereMarkedLaw := by
  rw [criticalDecoratedPalm, decoratedLoopPalm, sphereMarkedLaw, sphereSamplingLaw,
    Measure.bind_bind P170.decorated_measurable.aemeasurable
      (markKernel_measurable side).aemeasurable,
    Measure.bind_bind P189.sampling_measurable.aemeasurable
      P189.marking_measurable.aemeasurable]
  congr 1
  funext x
  exact marks_swap x side

theorem record_bind {J : Measure CutRecord} (hJ : J.map Prod.fst = criticalDecoratedPalm)
    (side : Bool) : J.bind (fun r => sphereResampling r side) = sphereMarkedLaw := by
  rw [← palm_bind side, ← hJ]
  ext A hA
  rw [Measure.bind_apply hA (sphereResampling_measurable side).aemeasurable,
    Measure.bind_apply hA (markKernel_measurable side).aemeasurable,
    lintegral_map (f := fun d => markKernel side d A)
      ((Measure.measurable_coe hA).comp (markKernel_measurable side)) measurable_fst]
  rfl

/-- Restriction before and after a kernel whose fibers do not cross the window. -/
theorem restrict_bind {E F : Type} [MeasurableSpace E] [MeasurableSpace F] {μ : Measure E}
    {κ : E → Measure F} (hκ : Measurable κ) {S : Set E} {T : Set F}
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (h : ∀ᵐ r ∂μ, ∀ᵐ y ∂κ r, y ∈ T ↔ r ∈ S) :
    (μ.restrict S).bind κ = (μ.bind κ).restrict T := by
  ext A hA
  rw [Measure.restrict_apply hA, Measure.bind_apply hA hκ.aemeasurable,
    Measure.bind_apply (hA.inter hT) hκ.aemeasurable, ← lintegral_indicator hS]
  refine lintegral_congr_ae ?_
  filter_upwards [h] with r hr
  by_cases hrS : r ∈ S
  · rw [indicator_of_mem hrS]
    refine measure_congr ?_
    filter_upwards [hr] with y hy
    exact propext ⟨fun hA => ⟨hA, hy.2 hrS⟩, fun hA => hA.1⟩
  · rw [indicator_of_notMem hrS]
    refine (measure_eq_zero_iff_ae_notMem.2 ?_).symm
    filter_upwards [hr] with y hy hyA
    exact hrS (hy.1 hyA.2)

/-- The window of the records becomes the window of the marked spheres. -/
theorem window_bind {J : Measure CutRecord} (hJ : PlanRecordLaw J) (a b : ℝ) (side : Bool) :
    (recordWindow J a b).bind (fun r => sphereResampling r side) = sphereWindowLaw a b := by
  have := record_sigmaFinite hJ.pair
  obtain ⟨L, mL, hL⟩ := record_central_borel_length (J := J) (by
    filter_upwards [hJ.good] with r hr
    exact ⟨hr.length, hr.valid.1.1⟩)
  have mg : Measurable (fun r : CutRecord => P189.forget r.1) :=
    P189.measurable_forget.comp measurable_fst
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hL)
  have good : ∀ x ∉ N, intrinsicLength x.1 x.2 = L x := fun x hx => by
    by_contra hc
    exact hx (hN fun h => hc h.1)
  have hJN : ∀ᵐ r ∂J, P189.forget r.1 ∉ N :=
    ae_of_ae_map mg.aemeasurable (measure_eq_zero_iff_ae_notMem.1 hN0)
  have mf : Measurable (fun y : SphereMarked => (y.1.1.1, y.2.1)) := by fun_prop
  have mrec (r : CutRecord) : Measurable (fun p => recordSphere r p side) :=
    measurable_prodMk_left.prodMk measurable_const
  -- a property of state and loop is constant on the fibers of the kernel
  have fiber (r : CutRecord) {B : Set (ST2.State × Loop)} (hB : MeasurableSet B)
      (h : P189.forget r.1 ∈ B) :
      ∀ᵐ y ∂sphereResampling r side, (y.1.1.1, y.2.1) ∈ B :=
    (ae_map_iff (mrec r).aemeasurable (mf hB)).2 (ae_of_all _ fun _ => h)
  let T : Set (ST2.State × Loop) := {x | a ≤ L x ∧ L x ≤ b}
  have mT : MeasurableSet T :=
    (measurableSet_le measurable_const mL).inter (measurableSet_le mL measurable_const)
  have hlen : ∀ᵐ y ∂sphereMarkedLaw, intrinsicLength y.1.1.1 y.2.1 = L (y.1.1.1, y.2.1) := by
    rw [← record_bind hJ.palm side]
    refine P189.ae_bind (sphereResampling_measurable side).aemeasurable
      (N := (fun y : SphereMarked => (y.1.1.1, y.2.1)) ⁻¹' N) (mf hNm)
      (fun y hy => good _ hy) ?_
    filter_upwards [hJN] with r hr
    exact measure_eq_zero_iff_ae_notMem.2 (fiber r hNm.compl hr)
  have hW : sphereWindowLaw a b =
      sphereMarkedLaw.restrict ((fun y : SphereMarked => (y.1.1.1, y.2.1)) ⁻¹' T) := by
    refine Measure.restrict_congr_set ?_
    filter_upwards [hlen] with y hy
    apply propext
    change (a ≤ intrinsicLength y.1.1.1 y.2.1 ∧ intrinsicLength y.1.1.1 y.2.1 ≤ b) ↔
      (a ≤ L (y.1.1.1, y.2.1) ∧ L (y.1.1.1, y.2.1) ≤ b)
    rw [hy]
  have mV : MeasurableSet {r : CutRecord | a ≤ r.2.1.1.1 ∧ r.2.1.1.1 ≤ b} := by
    have m : Measurable (fun r : CutRecord => r.2.1.1.1) := by fun_prop
    exact (measurableSet_le measurable_const m).inter (measurableSet_le m measurable_const)
  rw [hW, ← record_bind hJ.palm side, recordWindow]
  refine restrict_bind (sphereResampling_measurable side) mV (mf mT) ?_
  filter_upwards [hJN, hJ.good] with r hr hg
  have e : L (P189.forget r.1) = r.2.1.1.1 := (good _ hr).symm.trans hg.length
  have hiff : P189.forget r.1 ∈ T ↔ r ∈ {r : CutRecord | a ≤ r.2.1.1.1 ∧ r.2.1.1.1 ≤ b} := by
    change (a ≤ L (P189.forget r.1) ∧ L (P189.forget r.1) ≤ b) ↔ _
    rw [e]
    rfl
  by_cases h : P189.forget r.1 ∈ T
  · filter_upwards [fiber r mT h] with y hy
    exact ⟨fun _ => hiff.1 h, fun _ => hy⟩
  · filter_upwards [fiber r mT.compl h] with y hy
    exact ⟨fun h' => absurd h' hy, fun h' => absurd (hiff.2 h') h⟩

theorem bind_mass {E F : Type} [MeasurableSpace E] [MeasurableSpace F] (μ : Measure E)
    {κ : E → Measure F} (hκ : Measurable κ) (h : ∀ r, IsProbabilityMeasure (κ r)) :
    μ.bind κ univ = μ univ := by
  rw [Measure.bind_apply MeasurableSet.univ hκ.aemeasurable]
  simp

theorem sphereResampling_probability (r : CutRecord) (side : Bool) :
    IsProbabilityMeasure (sphereResampling r side) := by
  have := P49.threeAreaMarks_probability (r.1.1.2 : Measure Sphere)
  have m : Measurable (fun p => recordSphere r p side) :=
    measurable_prodMk_left.prodMk measurable_const
  exact (Measure.isProbabilityMeasure_map_iff m.aemeasurable).2 inferInstance

/-- **The second piece of the plan of P495.** -/
theorem Gap2_of : CriticalFK.P495.Gap2 := by
  refine ⟨sphereResampling_measurable, fun J hJ a b _ _ side => ?_⟩
  have hw := window_bind hJ a b side
  have hm := bind_mass (recordWindow J a b) (sphereResampling_measurable side)
    (fun r => sphereResampling_probability r side)
  rw [hw] at hm
  rw [normalizedFinite, normalizedFinite, Measure.bind_smul _ _ (sphereResampling_measurable side).aemeasurable,
    hw, hm]

#print axioms Gap2_of
end CriticalFK.P743
