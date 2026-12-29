import CriticalFK.P705Defs
import CriticalFK.P192Limit
import CriticalFK.P495SidesTopology
import CriticalFK.P706Walls
import CriticalFK.P38CollectionAction
import CriticalFK.S08StatementsPalm

/-! P705: almost every triple of area marks avoids all loops; so "the marks 0 and 2 lie on different sides" is read in the
chart of the marks, and some loop separates them (`EndsSplit`, `SeparatingLoop`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P705
open I01 ST3

local instance : PolishSpace ST3.Loop := ST3.loop_polish
local instance : PolishSpace ST3.LoopCollection := ST3.collection_polish

theorem splits_measurable : MeasurableSet {L : ST3.Loop | Splits L} := by
  have h : Measurable fun L : ST3.Loop => (((L,false),(pt 0 : ST3.Sphere)) : (ST3.Loop × Bool) × ST3.Sphere) :=
    (measurable_id.prodMk measurable_const).prodMk measurable_const
  exact h P170.measurableSet_side

/-- State and loops of the sample. -/
abbrev baseLaw : Measure (ST2.State × LoopCollection) :=
  (ST2.Pcrit : Measure ST2.State).prod (cle4Law : Measure LoopCollection)

theorem sample_of_base {p : ST2.State × LoopCollection → Prop} (h : ∀ᵐ a ∂baseLaw, p a) :
    ∀ᵐ y ∂S09.sphereSamplingLaw, p y.1 := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  refine P189.ae_bind P189.sampling_measurable.aemeasurable (N := Prod.fst ⁻¹' N) (measurable_fst hNm)
    (fun y hy => by by_contra hc; exact hy (hN hc)) ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with a ha
  rw [Measure.map_apply measurable_prodMk_left (measurable_fst hNm)]
  convert measure_empty (μ := ST2.threeAreaMarks (a.1.2 : Measure ST3.Sphere))
  ext q
  simpa using ha

theorem marks_probability (a : ST2.State) : IsProbabilityMeasure (ST2.threeAreaMarks (a.2 : Measure ST2.Sphere)) := by
  unfold ST2.threeAreaMarks
  refine (Measure.isProbabilityMeasure_map_iff ?_).2 inferInstance
  exact (measurable_pi_iff.2 fun i => by fin_cases i <;> simp <;> fun_prop).aemeasurable

theorem base_of_sample {p : ST2.State × LoopCollection → Prop} (h : ∀ᵐ y ∂S09.sphereSamplingLaw, p y.1) :
    ∀ᵐ a ∂baseLaw, p a := by
  filter_upwards [Measure.ae_ae_of_ae_bind P189.sampling_measurable.aemeasurable h] with a ha
  have := marks_probability a.1
  obtain ⟨q, hq⟩ := (ae_of_ae_map measurable_prodMk_left.aemeasurable ha).exists
  exact hq

/-- The marks avoid sets of area zero. -/
theorem marks_avoid {a : ST2.State} {A : Set ST2.Sphere} (hA : (a.2 : Measure ST2.Sphere) A = 0) :
    ∀ᵐ q ∂ST2.threeAreaMarks (a.2 : Measure ST2.Sphere), q 0 ∉ A ∧ q 2 ∉ A := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null hA
  have h0 : ∀ᵐ x ∂(a.2 : Measure ST2.Sphere), x ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  have hm : Measurable fun q : ST2.Sphere × ST2.Sphere × ST2.Sphere => (![q.1, q.2.1, q.2.2] : Fin 3 → ST2.Sphere) :=
    measurable_pi_iff.2 fun i => by fin_cases i <;> simp <;> fun_prop
  have hs : MeasurableSet {q : Fin 3 → ST2.Sphere | q 0 ∉ N ∧ q 2 ∉ N} := by
    have hj (j : Fin 3) : MeasurableSet {q : Fin 3 → ST2.Sphere | q j ∉ N} :=
      (measurable_pi_apply (X := fun _ : Fin 3 => ST2.Sphere) j) hNm.compl
    exact (hj 0).inter (hj 2)
  have h1 : ∀ᵐ q ∂ST2.threeAreaMarks (a.2 : Measure ST2.Sphere), q 0 ∉ N ∧ q 2 ∉ N := by
    refine (ae_map_iff hm.aemeasurable hs).2 ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h0,
      Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae h0)] with q h2 h3
    exact ⟨h2, h3⟩
  exact h1.mono fun q hq => ⟨fun h => hq.1 (hN h), fun h => hq.2 (hN h)⟩

/-- Marks 0 and 2 avoid all loops, all loops are simple and avoid ∞, and the marks are distinct. -/
def GoodSample (y : S09.SphereSample) : Prop :=
  ST2.DistinctMarks y.2 ∧ ∀ i : Occurrence y.1.2, (occurrenceLoop i).IsSimple ∧
    (OnePoint.infty : ST3.Sphere) ∉ (occurrenceLoop i).trace ∧ y.2 0 ∉ (occurrenceLoop i).trace ∧
      y.2 2 ∉ (occurrenceLoop i).trace

theorem good_sample (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) : ∀ᵐ y ∂S09.sphereSamplingLaw, GoodSample y := by
  have h1 : ∀ᵐ y ∂S09.sphereSamplingLaw, ∀ i : Occurrence y.1.2, (OnePoint.infty : ST3.Sphere) ∉ (occurrenceLoop i).trace ∧
      (y.1.1.2 : Measure ST3.Sphere) (occurrenceLoop i).trace = 0 :=
    (P192.loops_two_sided h9).mono fun y hy i => ⟨(P192.two_sided_facts (hy i)).1, (P192.two_sided_facts (hy i)).2.1⟩
  have h2 : ∀ᵐ y ∂S09.sphereSamplingLaw, y.1.2.IsSimpleDisjoint :=
    sample_of_base (p := fun a => a.2.IsSimpleDisjoint) (Measure.quasiMeasurePreserving_snd.ae hC.2.2.2.1)
  have h3 : ∀ᵐ y ∂S09.sphereSamplingLaw, ST2.DistinctMarks y.2 := by
    have := P513.resampling.joint_probability
    rw [P513.sampling_eq]
    refine (ae_map_iff ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd).aemeasurable
      (measurable_snd P49.isOpen_distinctMarks.measurableSet)).2 ?_
    exact Measure.quasiMeasurePreserving_fst.ae P513.resampling.distinct
  have h4 : ∀ᵐ y ∂S09.sphereSamplingLaw, ∀ i : Occurrence y.1.2,
      y.2 0 ∉ (occurrenceLoop i).trace ∧ y.2 2 ∉ (occurrenceLoop i).trace := by
    let κ : Kernel S09.SphereSample Loop := P170.countingKernel.comap (fun y => y.1.2) measurable_fst.snd
    let B : Set (S09.SphereSample × Loop) := {q | q.1.2 0 ∈ q.2.trace ∨ q.1.2 2 ∈ q.2.trace}
    have hj (j : Fin 3) : Measurable fun q : S09.SphereSample × Loop => (q.2,q.1.2 j) :=
      measurable_snd.prodMk ((measurable_pi_apply j).comp measurable_fst.snd)
    have hB : MeasurableSet B := (hj 0 P170.measurableSet_trace).union (hj 2 P170.measurableSet_trace)
    have hN : MeasurableSet {y | κ y (Prod.mk y ⁻¹' B) = 0}ᶜ :=
      ((Kernel.measurable_kernel_prodMk_left hB) (measurableSet_singleton 0)).compl
    have hiff (y : S09.SphereSample) : κ y (Prod.mk y ⁻¹' B) = 0 ↔ ∀ i : Occurrence y.1.2,
        y.2 0 ∉ (occurrenceLoop i).trace ∧ y.2 2 ∉ (occurrenceLoop i).trace := by
      refine measure_eq_zero_iff_ae_notMem.trans ((P189.ae_counting (p := fun L => L ∉ Prod.mk y ⁻¹' B)).trans ?_)
      exact forall_congr' fun i => not_or
    refine P189.ae_bind P189.sampling_measurable.aemeasurable hN (fun y hy => (hiff y).1 (not_not.1 hy)) ?_
    filter_upwards [base_of_sample (p := fun a => ∀ i : Occurrence a.2,
      (a.1.2 : Measure ST3.Sphere) (occurrenceLoop i).trace = 0) (h1.mono fun y hy i => (hy i).2)] with a ha
    rw [Measure.map_apply measurable_prodMk_left hN, measure_eq_zero_iff_ae_notMem]
    have := occurrence_countable a.2
    filter_upwards [ae_all_iff.2 fun i => marks_avoid (ha i)] with q hq h
    exact h ((hiff (a,q)).2 hq)
  filter_upwards [h1, h2, h3, h4] with y a b c d
  exact ⟨c, fun i => ⟨b.1 i, (a i).1, d i⟩⟩

/-- Two points on different sides of a Jordan loop, moved to 0 and ∞. -/
theorem splits_map {L : Loop} (hs : L.IsSimple) (hi : (OnePoint.infty : ST3.Sphere) ∉ L.trace) {p q : ST3.Sphere}
    (hp : p ∉ L.trace) (hq : q ∉ L.trace) {f : ST3.Sphere ≃ₜ ST3.Sphere} (h0 : f p = pt 0) (h2 : f q = OnePoint.infty) :
    ((p ∈ S08.sideDomain L false ∧ q ∈ S08.sideDomain L true) ∨ (p ∈ S08.sideDomain L true ∧ q ∈ S08.sideDomain L false)) ↔
      Splits (L.map f) := by
  have hT := P495.sideDomains_twoSides hs hi
  have h3 : Splits (L.map f) ↔ p ∉ connectedComponentIn L.traceᶜ q := by
    change pt 0 ∈ ((L.map f).trace ∪ connectedComponentIn (L.map f).traceᶜ (OnePoint.infty : ST3.Sphere))ᶜ ↔ _
    rw [P38.loop_map_trace, ← h0, ← h2, ← image_compl_eq f.bijective, ← f.image_connectedComponentIn hq,
      ← image_union, mem_compl_iff, f.injective.mem_set_image, mem_union]
    tauto
  have hpu : p ∈ S08.sideDomain L false ∨ p ∈ S08.sideDomain L true := hT.union.ge hp
  have hqu : q ∈ S08.sideDomain L false ∨ q ∈ S08.sideDomain L true := hT.union.ge hq
  have hd (x : ST3.Sphere) : x ∈ S08.sideDomain L false → x ∉ S08.sideDomain L true := fun a b => hT.disj.le_bot ⟨a, b⟩
  rw [h3]
  rcases hqu with h | h
  · rw [hT.compA h]
    have := hd p; have := hd q h; tauto
  · rw [hT.symm.compA h]
    have := hd p; have := fun a => hd q a h; tauto

theorem ends_iff {y : S09.SphereSample} (hy : GoodSample y) (i : Occurrence y.1.2) :
    OrdinaryEnds (y,occurrenceLoop i,false) ↔ Splits ((occurrenceLoop i).map (S16.prescribedNormalization y.2)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hy.2 i
  have hn := (ST2.normalizingMap_spec hy.1).2
  have h5 (j : Fin 3) : S16.prescribedNormalization y.2 (y.2 j) = S16.prescribedNormalization y.2
      (ST2.normalizingMap y.2 (ST2.standardMarks j)) := by rw [hn j]
  refine Iff.trans ?_ (splits_map h1 h2 h3 h4 ((h5 0).trans ?_) ((h5 2).trans ?_))
  · exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  · exact (ST2.normalizingMap y.2).symm_apply_apply _
  · exact (ST2.normalizingMap y.2).symm_apply_apply _

theorem EndsSplit_of (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) : EndsSplit := by
  filter_upwards [P192.marked_of_sample (good_sample hC h9), P192.marked_is_loop] with z h1 ⟨i, h2⟩ h3
  obtain ⟨y, L, b⟩ := z
  change b = false at h3
  change occurrenceLoop i = L at h2
  rw [h3, ← h2]
  exact ends_iff h1 i

/-- A whole wall around 0 splits 0 from ∞. -/
theorem splits_of_wall {F : PlaneField × S10.AuxiliaryField} {U : Window} {W : S10.Wall} {side : Bool}
    (h : S16.WholeWallAround F {0} U W side) : Splits W.loop := by
  obtain ⟨-, hv, hp, -, δ, hδ, h0⟩ := h
  generalize (if side = true then Side.left else Side.right) = s at hp h0
  have h1 : pt 0 ∈ W.side s := h0 0 rfl ⟨0, Metric.mem_closedBall_self hδ.le, rfl⟩
  have h2 : (OnePoint.infty : ST3.Sphere) ∉ W.loop.trace := fun h => hp (P706.side_trace_closure hv s h)
  have h3 : (OnePoint.infty : ST3.Sphere) ∉ W.side s := fun h => hp (subset_closure h)
  have hl : W.side .left = connectedComponentIn W.loop.traceᶜ W.leftPoint := rfl
  have hr : W.side .right = W.loop.traceᶜ \ connectedComponentIn W.loop.traceᶜ W.leftPoint := rfl
  change pt 0 ∈ (W.loop.trace ∪ connectedComponentIn W.loop.traceᶜ (OnePoint.infty : ST3.Sphere))ᶜ
  rw [mem_compl_iff, mem_union, not_or]
  cases s with
  | left =>
    rw [hl] at h1 h3
    refine ⟨connectedComponentIn_subset _ _ h1, fun h => h3 ?_⟩
    rw [connectedComponentIn_eq h1, ← connectedComponentIn_eq h]
    exact mem_connectedComponentIn h2
  | right =>
    rw [hr] at h1 h3
    refine ⟨h1.1, fun h => h1.2 ?_⟩
    have h4 : (OnePoint.infty : ST3.Sphere) ∈ connectedComponentIn W.loop.traceᶜ W.leftPoint := by
      by_contra hc
      exact h3 ⟨h2, hc⟩
    rwa [connectedComponentIn_eq h4]

/-- Almost every sphere CLE has a loop which splits 0 from ∞. -/
theorem cle_splits (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hX : I01.WholeWallExhaustion) :
    ∀ᵐ Γ ∂(cle4Law : Measure LoopCollection), ∃ i : Occurrence Γ, Splits (occurrenceLoop i) := by
  obtain ⟨-, haux, hen, hm, ⟨ν, hν, hlaw⟩, -⟩ := (h6.1 false).1
  rw [hC.2.1 ν hν] at hlaw
  have h1 : ∀ᵐ J ∂S10.auxiliaryLaw, ∃ W, S10.Occurs (S10.walls false J) W ∧ Splits W.loop ∧ W.Valid := by
    have h2 := hX 0 {0} Bornology.isBounded_singleton
    rw [ae_iff]
    refine le_antisymm (ge_of_tendsto' h2 fun R => measure_mono fun J hJ ⟨W, side, hW⟩ => ?_) bot_le
    exact hJ ⟨W, hW.1, splits_of_wall hW, hW.2.1⟩
  have h3 : ∀ᵐ x ∂S10.preliminaryLaw false, ∃ i : Occurrence (S10.unmarked x.2), Splits (occurrenceLoop i) := by
    rw [← haux] at h1
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1, (h6.2.1 false).1.2.1, hen] with x ⟨W, hW, hs, hv⟩ h4 h5
    obtain ⟨V, ⟨n, hn⟩, hV⟩ := h4.2 W hW
    have hL : V.loop = W.loop := hV.1
    have hd : 0 < W.loop.diameter := 
      Metric.diam_pos (P209.simple_trace_nontrivial hv.1) (P170.trace_isClosed _).isCompact.isBounded
    let L : NonconstantLoop := ⟨W.loop, hd⟩
    have h6 : 0 < (S10.unmarked x.2).multiplicity L := by
      have h7 := h5.2 L
      have h8 : 0 < ({n | ∃ W', x.2 n = some W' ∧ W'.loop = L.val} : Set ℕ).encard :=
        encard_pos.2 ⟨n, V, hn, hL⟩
      rw [← h7] at h8
      exact_mod_cast h8
    exact ⟨⟨(L, 0), h6⟩, hs⟩
  have h4 : MeasurableSet {Γ : LoopCollection | ∃ i : Occurrence Γ, Splits (occurrenceLoop i)} := by
    have h5 : MeasurableSet {Γ | P170.countingKernel Γ {L | Splits L} = 0}ᶜ :=
      ((Kernel.measurable_coe _ splits_measurable) (measurableSet_singleton 0)).compl
    convert h5 using 1
    ext Γ
    rw [mem_compl_iff, mem_ofPred_eq, mem_ofPred_eq]
    have h6 : P170.countingKernel Γ {L | Splits L} = 0 ↔ ∀ i : Occurrence Γ, ¬ Splits (occurrenceLoop i) :=
      measure_eq_zero_iff_ae_notMem.trans (P189.ae_counting (p := fun L => ¬ Splits L))
    rw [h6]
    push Not
    rfl
  rw [← hlaw]
  exact (ae_map_iff hm.aemeasurable h4).2 h3

theorem SeparatingLoop_of (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (h6 : S10.P6_1) (hX : I01.WholeWallExhaustion) :
    SeparatingLoop := by
  have h1 : ∀ᵐ v ∂baseLaw, ∃ i : Occurrence v.2, Splits (occurrenceLoop i) :=
    Measure.quasiMeasurePreserving_snd.ae (cle_splits hC h6 hX)
  rw [baseLaw, ← P513.normalized_law hC] at h1
  filter_upwards [ae_of_ae_map P513.measurable_normalized.aemeasurable h1, good_sample hC h9] with y ⟨j', hj'⟩ hy
  obtain ⟨j, hj⟩ : ∃ j : Occurrence (mapCollection (S16.prescribedNormalization y.2) y.1.2),
      Splits (occurrenceLoop j) := ⟨j', hj'⟩
  obtain ⟨e, he⟩ := mapCollection_spec (S16.prescribedNormalization y.2) y.1.2
  refine ⟨e.symm j, (ends_iff hy _).2 ?_⟩
  rw [← he (e.symm j), e.apply_symm_apply]
  exact hj

end CriticalFK.P705
