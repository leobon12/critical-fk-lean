import CriticalFK.P615ChartMeas
import CriticalFK.P615MapSets
import CriticalFK.P170Nest
import CriticalFK.P209Sides
import CriticalFK.S49DefsCut
import Mathlib.Analysis.Complex.Tietze

/-! P938, 2: the loops inside a loop, read through a chart, are a Borel function of the loops, the loop and the chart. The graph is an equality of two
counting measures, so it is a Borel set. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology Metric IGBlueprint
open scoped ENNReal
namespace CriticalFK.P938.Lp
open S49 ST3 P615

abbrev Kc : Set ℂ := closedBall (0 : ℂ) 1
abbrev Cmap := C(Kc, ℂ)

local instance : PolishSpace Loop := loop_polish
local instance : PolishSpace LoopCollection := collection_polish

/-! ## Loops under a continuous map -/

def ptC : C(ℂ, Sph) := ⟨pt, OnePoint.continuous_coe⟩

/-- A continuous injective map of the disk into the sphere has a continuous left inverse. -/
theorem exists_left (g : C(Kc, Sph)) (hg : Function.Injective g) : ∃ c : C(Sph, Kc), ∀ z, c (g z) = z := by
  obtain ⟨c, hc⟩ := ContinuousMap.exists_extension' (g.continuous.isClosedEmbedding hg) (ContinuousMap.id Kc)
  exact ⟨c, fun z => congrFun hc z⟩

theorem exists_fold : ∃ c : C(Sph, Kc), ∀ z : Kc, c (pt z) = z :=
  exists_left (ptC.comp ⟨Subtype.val, continuous_subtype_val⟩) (OnePoint.coe_injective.comp Subtype.val_injective)

def fold : C(Sph, Kc) := exists_fold.choose
theorem fold_pt (z : Kc) : fold (pt z) = z := exists_fold.choose_spec z

/-- The chart as a map of the sphere. -/
def lift (b : Cmap) : C(Sph, Sph) := ptC.comp (b.comp fold)
theorem lift_pt (b : Cmap) {z : ℂ} (hz : z ∈ Kc) : lift b (pt z) = pt (ext b z) := by
  show pt (b (fold (pt z))) = _
  rw [show fold (pt z) = ⟨z, hz⟩ from fold_pt ⟨z, hz⟩, ext_of b hz]

theorem continuous_lift : Continuous lift :=
  (ContinuousMap.continuous_postcomp ptC).comp (ContinuousMap.continuous_precomp fold)

def loopMap (F : C(Sph, Sph)) (M : Loop) : Loop := loopOf (F.comp (Quot.out M))

theorem loopMap_of (F : C(Sph, Sph)) (f : ParametrizedLoop) : loopMap F (loopOf f) = loopOf (F.comp f) :=
  Quot.sound (P12.frechet_comp_zero F (CompactSpace.uniformContinuous_of_continuous F.continuous) (P12.frechet_out f))

theorem loopMap_trace (F : C(Sph, Sph)) (M : Loop) : (loopMap F M).trace = F '' M.trace := by
  rw [loopMap, trace_loopOf]
  exact range_comp F _

theorem loopMap_simple {F : C(Sph, Sph)} {M : Loop} (hM : M.IsSimple) (hF : InjOn F M.trace) : (loopMap F M).IsSimple := by
  obtain ⟨η, rfl, hη⟩ := hM
  rw [trace_loopOf] at hF
  exact ⟨F.comp η, (loopMap_of F η).symm, fun x y e => hη (hF (mem_range_self x) (mem_range_self y) e)⟩

theorem continuous_loopMap : Continuous fun q : C(Sph, Sph) × Loop => loopMap q.1 q.2 := by
  rw [Metric.continuous_iff]
  rintro ⟨F₀, M₀⟩ ε hε
  obtain ⟨δ, hδ, hd⟩ := P12.frechet_comp_modulus (X := LoopCircle) F₀ (CompactSpace.uniformContinuous_of_continuous F₀.continuous) (ε / 2) (by positivity)
  refine ⟨min δ (ε / 2), by positivity, ?_⟩
  rintro ⟨F, M⟩ h
  rw [Prod.dist_eq, max_lt_iff] at h
  have h1 : dist F F₀ < ε / 2 := h.1.trans_le (min_le_right _ _)
  have h2 : dLoop M M₀ < δ := h.2.trans_le (min_le_left _ _)
  have e1 : dist (loopMap F M) (loopMap F₀ M) ≤ dist F F₀ := by
    change dLoop (loopOf _) (loopOf _) ≤ _
    rw [dLoop_loopOf]
    refine (P12.frechet_le_dist _ _).trans ((ContinuousMap.dist_le dist_nonneg).2 fun x => ?_)
    exact ContinuousMap.dist_apply_le_dist (f := F) (g := F₀) ((Quot.out M : ParametrizedLoop) x)
  have e2 : dist (loopMap F₀ M) (loopMap F₀ M₀) < ε / 2 := by
    change dLoop (loopOf _) (loopOf _) < _
    rw [dLoop_loopOf]
    exact hd _ _ h2
  linarith [dist_triangle (loopMap F M) (loopMap F₀ M) (loopMap F₀ M₀)]

theorem measurable_push : Measurable fun q : Cmap × Loop => loopMap (lift q.1) q.2 :=
  (continuous_loopMap.comp ((continuous_lift.comp continuous_fst).prodMk continuous_snd)).measurable

theorem measurable_push_right (b : Cmap) : Measurable (loopMap (lift b)) := measurable_push.comp measurable_prodMk_left

/-- The chart is undone on loops in the closed disk. -/
theorem push_left {b : Cmap} (hb : Function.Injective b) :
    ∃ G : Loop → Loop, Measurable G ∧ ∀ M : Loop, M.trace ⊆ pt '' Kc → G (loopMap (lift b) M) = M := by
  obtain ⟨c, hc⟩ := exists_left (ptC.comp b) (OnePoint.coe_injective.comp hb)
  let g : C(Sph, Sph) := ptC.comp ((⟨Subtype.val, continuous_subtype_val⟩ : C(Kc, ℂ)).comp c)
  refine ⟨loopMap g, (continuous_loopMap.comp (continuous_const.prodMk continuous_id)).measurable, fun M hM => ?_⟩
  obtain ⟨f, rfl⟩ := Quot.exists_rep M
  change loopMap g (loopMap (lift b) (loopOf f)) = loopOf f
  rw [loopMap_of, loopMap_of]
  congr 1
  ext x
  have hx : f x ∈ pt '' Kc := hM (by change f x ∈ (loopOf f).trace; rw [trace_loopOf]; exact mem_range_self x)
  obtain ⟨z, hz, e⟩ := hx
  change pt (c (pt (b (fold (f x)))) : ℂ) = f x
  rw [← e, show fold (pt z) = ⟨z, hz⟩ from fold_pt ⟨z, hz⟩]
  exact congrArg (fun w : Kc => pt w) (hc ⟨z, hz⟩)

/-! ## Equality of counting measures -/

/-- Large loops, and the constant ones. -/
def big : ℕ → Set Loop
  | 0 => (⋃ n, P13.largeLoops n)ᶜ
  | n + 1 => P13.largeLoops n

theorem big_meas (n : ℕ) : MeasurableSet (big n) := by
  cases n with
  | zero => exact (MeasurableSet.iUnion P13.largeLoops_measurable).compl
  | succ n => exact P13.largeLoops_measurable n

theorem big_cover : ⋃ n, big n = univ := by
  refine eq_univ_of_forall fun M => ?_
  by_cases h : M ∈ ⋃ n, P13.largeLoops n
  · obtain ⟨n, hn⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨n + 1, hn⟩
  · exact mem_iUnion.2 ⟨0, h⟩

theorem counting_big (Γ : LoopCollection) (n : ℕ) : P13.counting Γ (big n) < ⊤ := by
  cases n with
  | succ n => exact P13.counting_large_finite Γ n
  | zero =>
    have : P13.counting Γ (big 0) = 0 := by
      rw [P13.counting, Measure.sum_apply _ (big_meas 0), ENNReal.tsum_eq_zero]
      intro i
      rw [Measure.dirac_apply' _ (big_meas 0), indicator_of_notMem]
      obtain ⟨n, hn⟩ := P13.exists_largeLoops i.val.1
      exact fun h => h (mem_iUnion.2 ⟨n, hn⟩)
    rw [this]; exact ENNReal.zero_lt_top

theorem measurableSet_eq_measure {X : Type*} [MeasurableSpace X] {μ ν : X → Measure Loop} (hμ : Measurable μ) (hν : Measurable ν)
    (hf : ∀ x n, ν x (big n) < ⊤) : MeasurableSet {x | μ x = ν x} := by
  have e : {x | μ x = ν x} = ⋂ n, ⋂ F, {x | μ x (P13.generating F ∩ big n) = ν x (P13.generating F ∩ big n)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h n F => by rw [h], fun h => ?_⟩
    rw [Measure.ext_iff_of_iUnion_eq_univ big_cover]
    intro n
    have hu : μ x (big n) = ν x (big n) := by simpa [P13.generating] using h n ∅
    have : IsFiniteMeasure ((μ x).restrict (big n)) := ⟨by rw [Measure.restrict_apply_univ, hu]; exact hf x n⟩
    apply ext_of_generate_finite (range P13.generating) P13.generating_sigma P13.generating_pi
    · rintro _ ⟨F, rfl⟩
      rw [Measure.restrict_apply (P13.generating_measurable F), Measure.restrict_apply (P13.generating_measurable F), h n F]
    · rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ, hu]
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun F => ?_
  have m := (P13.generating_measurable F).inter (big_meas n)
  exact measurableSet_eq_fun ((Measure.measurable_coe m).comp hμ) ((Measure.measurable_coe m).comp hν)

/-! ## The graph -/

abbrev Src := (LoopCollection × Loop × Cmap) × LoopCollection

/-- Loops inside `L` which avoid 0. -/
def within0 (L : Loop) : Set Loop := {M | M.trace ⊆ loopInterior L ∧ pt 0 ∉ M.trace}
def inRing : Set Loop := {M | M.trace ⊆ pt '' ring 0}

theorem pole_interior (L : Loop) : pole ∉ loopInterior L := by
  intro h
  by_cases hp : pole ∈ L.trace
  · exact h (Or.inl hp)
  · exact h (Or.inr (mem_connectedComponentIn hp))

theorem within0_iff {L M : Loop} : M ∈ within0 L ↔ M.trace ⊆ pt '' inside L := by
  constructor
  · rintro ⟨h1, h2⟩ z hz
    induction z using OnePoint.rec with
    | infty => exact absurd (h1 hz) (pole_interior L)
    | coe z => exact ⟨z, ⟨h1 hz, fun h0 => h2 (by rw [mem_singleton_iff] at h0; subst h0; exact hz)⟩, rfl⟩
  · intro h
    refine ⟨fun z hz => ?_, fun h0 => ?_⟩
    · obtain ⟨w, hw, rfl⟩ := h hz; exact hw.1
    · obtain ⟨w, hw, e⟩ := h h0
      exact hw.2 (OnePoint.coe_injective e)

theorem measurableSet_within0 : MeasurableSet {q : Loop × Loop | q.2 ∈ within0 q.1} := by
  have h2 : MeasurableSet {q : Loop × Loop | pt 0 ∈ q.2.trace} :=
    P170.measurableSet_trace.preimage (measurable_snd.prodMk (measurable_const (a := (pt 0 : Sph))))
  exact P170.measurableSet_insidePairs.inter h2.compl

theorem measurableSet_inRing : MeasurableSet inRing := by
  have ho : IsOpen (pt '' ring 0) := OnePoint.isOpenMap_coe _ (isOpen_ring 0)
  have e : inRing = {M : Loop | Disjoint M.trace (pt '' ring 0)ᶜ} := by
    ext M; exact (disjoint_compl_right_iff_subset).symm
  rw [e]
  exact (P170.isOpen_miss ho.isClosed_compl.isCompact).measurableSet

def pushed (x : Src) : Measure Loop := (P13.counting x.2).map (loopMap (lift x.1.2.2))
def seen (x : Src) : Measure Loop := (P13.counting x.1.1).restrict (within0 x.1.2.1)

theorem measurable_pushed : Measurable pushed := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have m : Measurable fun q : Src × Loop => loopMap (lift q.1.1.2.2) q.2 :=
    measurable_push.comp (measurable_fst.fst.snd.snd.prodMk measurable_snd)
  have h := Kernel.measurable_kernel_prodMk_left (κ := P170.countingKernel.comap (Prod.snd : Src → LoopCollection) measurable_snd) (m hA)
  convert h using 1
  funext x
  rw [pushed, Measure.map_apply (measurable_push_right _) hA]
  rfl

theorem measurable_seen : Measurable seen := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have m : Measurable fun q : Src × Loop => (q.1.1.2.1, q.2) := measurable_fst.fst.snd.fst.prodMk measurable_snd
  have h := Kernel.measurable_kernel_prodMk_left
    (κ := P170.countingKernel.comap (fun x : Src => x.1.1) measurable_fst.fst) ((measurable_snd hA).inter (m measurableSet_within0))
  convert h using 1
  funext x
  rw [seen, Measure.restrict_apply hA]
  rfl

def rel : Set Src := {x | Function.Injective x.1.2.2 ∧ P13.counting x.2 inRingᶜ = 0 ∧ pushed x = seen x}

theorem measurableSet_rel : MeasurableSet rel :=
  (measurableSet_inj.preimage measurable_fst.snd.snd).inter <|
    (measurableSet_eq_fun (((Measure.measurable_coe measurableSet_inRing.compl).comp P13.counting_measurable).comp measurable_snd)
      measurable_const).inter
    (measurableSet_eq_measure measurable_pushed measurable_seen fun _ n => (Measure.restrict_apply_le _ _).trans_lt (counting_big _ n))

theorem rel_unique (y : LoopCollection × Loop × Cmap) (Δ Δ' : LoopCollection) (h : (y, Δ) ∈ rel) (h' : (y, Δ') ∈ rel) : Δ = Δ' := by
  obtain ⟨G, mG, hG⟩ := push_left h.1
  have key : ∀ Δ, (y, Δ) ∈ rel → P13.counting Δ = (seen (y, Δ)).map G := by
    intro Δ h
    rw [← h.2.2, pushed, Measure.map_map mG (measurable_push_right _)]
    have : ∀ᵐ M ∂P13.counting Δ, (G ∘ loopMap (lift y.2.2)) M = id M := by
      have h0 : ∀ᵐ M ∂P13.counting Δ, M ∈ inRing := h.2.1
      filter_upwards [h0] with M hM
      refine hG M (hM.trans (image_mono fun z hz => ?_))
      rw [mem_closedBall_zero_iff]; exact hz.2.le
    rw [Measure.map_congr this, Measure.map_id]
  have e : P13.counting Δ = P13.counting Δ' := (key Δ h).trans (key Δ' h').symm
  rw [← P13.recoverCollection_counting Δ, e, P13.recoverCollection_counting]

theorem exists_loops : ∃ f : LoopCollection × Loop × Cmap → LoopCollection, Measurable f ∧ ∀ y Δ, (y, Δ) ∈ rel → f y = Δ :=
  (graph_measurable measurableSet_rel rel_unique Prod.snd measurable_snd).2

/-- **The loops inside `L`, read through the chart.** -/
def loopsOf : LoopCollection × Loop × Cmap → LoopCollection := exists_loops.choose
theorem measurable_loopsOf : Measurable loopsOf := exists_loops.choose_spec.1

theorem loopsOf_eq {Γ Δ : LoopCollection} {L : Loop} {b : Cmap} (hb : Function.Injective b) (hΓ : ∀ i : Occurrence Γ, (occurrenceLoop i).IsSimple)
    (h : LoopsThrough (ext b) (ring 0) (pt '' inside L) Γ Δ) : loopsOf (Γ, L, b) = Δ := by
  refine exists_loops.choose_spec.2 _ _ ⟨hb, ?_, ?_⟩
  · obtain ⟨e, he⟩ := h
    show P13.counting Δ inRingᶜ = 0
    rw [P13.counting, Measure.sum_apply _ measurableSet_inRing.compl, ENNReal.tsum_eq_zero]
    intro i
    rw [Measure.dirac_apply' _ measurableSet_inRing.compl, indicator_of_notMem]
    exact fun hh => hh (he i).2.1
  · obtain ⟨e, he⟩ := h
    have hsub : pt '' ring 0 ⊆ pt '' Kc := image_mono fun z hz => by rw [mem_closedBall_zero_iff]; exact hz.2.le
    have hE : EqOn (lift b) (atInfinity (ext b)) (pt '' Kc) := by
      rintro _ ⟨z, hz, rfl⟩; exact lift_pt b hz
    have hI : InjOn (lift b) (pt '' Kc) := by
      rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ hzw
      rw [lift_pt b hz, lift_pt b hw, ext_of b hz, ext_of b hw] at hzw
      exact congrArg (fun u : Kc => pt u) (hb (OnePoint.coe_injective hzw))
    have hl : ∀ j, occurrenceLoop (e j).1 = loopMap (lift b) (occurrenceLoop j) := fun j => by
      have hj := (he j).2.1.trans hsub
      refine P209.loop_eq_of_trace_eq (hΓ _) (loopMap_simple (he j).1 (hI.mono hj)) ?_
      rw [loopMap_trace, (he j).2.2]
      exact ((hE.mono hj).image_eq).symm
    ext A hA
    have mw : MeasurableSet (within0 L) := measurableSet_within0.preimage (measurable_const.prodMk measurable_id)
    have mA := measurable_push_right b hA
    show (P13.counting Δ).map (loopMap (lift b)) A = (P13.counting Γ).restrict (within0 L) A
    rw [Measure.map_apply (measurable_push_right b) hA, Measure.restrict_apply hA, P13.counting, P13.counting, Measure.sum_apply _ mA,
      Measure.sum_apply _ (hA.inter mw)]
    have e1 : ∀ i : Occurrence Γ, Measure.dirac (occurrenceLoop i) (A ∩ within0 L) =
        {i : Occurrence Γ | (occurrenceLoop i).trace ⊆ pt '' inside L}.indicator (fun i => A.indicator (1 : Loop → ℝ≥0∞) (occurrenceLoop i)) i := by
      intro i
      rw [Measure.dirac_apply' _ (hA.inter mw)]
      by_cases h1 : (occurrenceLoop i).trace ⊆ pt '' inside L <;> by_cases h2 : occurrenceLoop i ∈ A <;>
        simp [indicator, within0_iff, h1, h2]
    rw [tsum_congr e1, ← tsum_subtype]
    refine Eq.trans (tsum_congr fun j => ?_)
      (e.tsum_eq fun i : {i : Occurrence Γ // (occurrenceLoop i).trace ⊆ pt '' inside L} => A.indicator (1 : Loop → ℝ≥0∞) (occurrenceLoop i.1))
    rw [Measure.dirac_apply' _ mA, hl j]
    rfl

end CriticalFK.P938.Lp
