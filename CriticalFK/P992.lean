import CriticalFK.P891Plan
import CriticalFK.P39Trace
import CriticalFK.P170Maps

/-! Borel image tests for conformal chart codes, without assumptions on loop simplicity. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT Metric TopologicalSpace
open scoped Classical

namespace CriticalFK.P992
open S49 ST3 P891

/-- Assembly: the interior and boundary equalities are the only obligations. -/
theorem Gap2_outline
    (hi : ∀ B : Set ChartCode, MeasurableSet B → B ⊆ chartGood →
      MeasurableSet {p : Loop × ChartCode |
        p.2 ∈ B ∧ chart p.2 '' ring 0 = inside p.1})
    (he : MeasurableSet {p : Loop × ChartCode |
      chart p.2 '' S04.boundaryCircle = flat p.1.trace}) : P891.Gap2 := by
  intro B hB hgood
  convert (hi B hB hgood).inter he using 1
  ext p
  simp only [mem_inter_iff, mem_ofPred_eq, imageMatch, and_assoc]

instance boundary_compact : CompactSpace S04.boundaryCircle := by
  apply isCompact_iff_compactSpace.mp
  simpa only [S04.boundaryCircle, Metric.sphere, dist_zero_right] using
    isCompact_sphere (0 : ℂ) 1

def edgeEval (f : ChartCode) (z : S04.boundaryCircle) : ℂ :=
  f ⟨z.val, Or.inr z.property⟩

theorem continuous_edgeEval : Continuous (fun p : ChartCode × S04.boundaryCircle =>
    edgeEval p.1 p.2) := by
  exact continuous_eval.comp (continuous_fst.prodMk
    (continuous_snd.subtype_val.subtype_mk _))

theorem edge_image (f : ChartCode) : chart f '' S04.boundaryCircle = range (edgeEval f) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w, hw⟩, (chart_coe f ⟨w, Or.inr hw⟩).symm⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w.val, w.property, chart_coe f ⟨w.val, Or.inr w.property⟩⟩

/-- Compactly quantified equality is closed, including when the other parameter varies. -/
theorem closed_exists_eq {X A Y : Type*} [TopologicalSpace X] [TopologicalSpace A]
    [CompactSpace A] [TopologicalSpace Y] [T2Space Y]
    {F : A × X → Y} {G : X → Y} (hF : Continuous F) (hG : Continuous G) :
    IsClosed {x | ∃ a, F (a, x) = G x} := by
  simpa only [mem_univ, true_and, mem_ofPred_eq, Function.comp_apply] using
    Pf.S23_T1.isClosed_exists_mem (L := (univ : Set A)) isCompact_univ
      (isClosed_eq hF (hG.comp continuous_snd))

/-- Equality of flat boundary images is Borel even for traces containing infinity. -/
theorem measurable_boundary : MeasurableSet {p : Loop × ChartCode |
    chart p.2 '' S04.boundaryCircle = flat p.1.trace} := by
  let : PolishSpace Loop := loop_polish
  let q : ParametrizedLoop × ChartCode → Loop × ChartCode :=
    fun p => (loopOf p.1, p.2)
  have mq : Measurable q :=
    (loopOf_continuous.comp continuous_fst).measurable.prodMk measurable_snd
  have sq : Function.Surjective q := by
    rintro ⟨L, f⟩
    obtain ⟨η, rfl⟩ := (Quot.mk_surjective : Function.Surjective loopOf) L
    exact ⟨(η, f), rfl⟩
  apply (mq.measurableSet_preimage_iff_of_surjective sq).mp
  have hleft (z : S04.boundaryCircle) : IsClosed {p : ParametrizedLoop × ChartCode |
      ∃ t, p.1 t = pt (edgeEval p.2 z)} := by
    apply closed_exists_eq (F := fun p : LoopCircle × (ParametrizedLoop × ChartCode) => p.2.1 p.1)
      (G := fun p => pt (edgeEval p.2 z))
    · exact continuous_eval.comp (continuous_snd.fst.prodMk continuous_fst)
    · exact OnePoint.continuous_coe.comp
        (continuous_edgeEval.comp (continuous_snd.prodMk continuous_const))
  have hright (t : LoopCircle) : IsClosed {p : ParametrizedLoop × ChartCode |
      p.1 t = OnePoint.infty ∨ ∃ z, pt (edgeEval p.2 z) = p.1 t} := by
    apply IsClosed.union
    · exact isClosed_eq ((continuous_eval_const t).comp continuous_fst) continuous_const
    · apply closed_exists_eq
        (F := fun p : S04.boundaryCircle × (ParametrizedLoop × ChartCode) => pt (edgeEval p.2.2 p.1))
        (G := fun p => p.1 t)
      · exact OnePoint.continuous_coe.comp
          (continuous_edgeEval.comp (continuous_snd.snd.prodMk continuous_fst))
      · exact (continuous_eval_const t).comp continuous_fst
  have he : q ⁻¹' {p : Loop × ChartCode |
      chart p.2 '' S04.boundaryCircle = flat p.1.trace} =
      (⋂ z : S04.boundaryCircle, {p | ∃ t, p.1 t = pt (edgeEval p.2 z)}) ∩
      (⋂ t : LoopCircle, {p | p.1 t = OnePoint.infty ∨
        ∃ z, pt (edgeEval p.2 z) = p.1 t}) := by
    ext ⟨η, f⟩
    simp only [mem_preimage, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    simp only [q, trace_loopOf]
    change chart f '' S04.boundaryCircle = flat (range η) ↔ _
    rw [edge_image]
    constructor
    · intro h
      constructor
      · intro z
        have hz : edgeEval f z ∈ flat (range η) := h ▸ mem_range_self z
        exact hz
      · intro t
        cases hη : η t using OnePoint.rec with
        | infty => exact Or.inl rfl
        | coe w =>
          right
          have hw : w ∈ flat (range η) := ⟨t, hη⟩
          obtain ⟨z, hz⟩ := h.symm ▸ hw
          exact ⟨z, congrArg pt hz⟩
    · rintro ⟨hleft, hright⟩
      apply Subset.antisymm
      · rintro _ ⟨z, rfl⟩
        exact hleft z
      · rintro w ⟨t, ht⟩
        rcases hright t with hinf | ⟨z, hz⟩
        · exact (OnePoint.coe_ne_infty w (ht.symm.trans hinf)).elim
        · exact ⟨z, OnePoint.coe_injective (hz.trans ht)⟩
  rw [he]
  exact ((isClosed_iInter hleft).inter (isClosed_iInter hright)).measurableSet

/-- Compact tests of the punctured loop interior are Borel. -/
theorem measurable_compact_inside {K : Set ℂ} (hK : IsCompact K) :
    MeasurableSet {L : Loop | K ⊆ inside L} := by
  have ho : IsClosed {L : Loop | ∀ z ∈ K,
      pt z ∉ P170.outer L} := by
    have he : {L : Loop | ∀ z ∈ K, pt z ∉ P170.outer L} =
        ⋂ z ∈ K, {L : Loop | pt z ∉ P170.outer L} := by
      ext L
      simp only [mem_iInter, mem_ofPred_eq]
    rw [he]
    refine isClosed_biInter fun z _ => ?_
    exact (P170.isOpen_outer.preimage (continuous_id.prodMk continuous_const)).isClosed_compl
  have hn : MeasurableSet {L : Loop | (0 : ℂ) ∉ K} := MeasurableSet.const _
  have he : {L : Loop | K ⊆ inside L} =
      {L | Disjoint L.trace (pt '' K)} ∩
      {L | ∀ z ∈ K, pt z ∉ P170.outer L} ∩ {L | (0 : ℂ) ∉ K} := by
    ext L
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨⟨Set.disjoint_right.mpr ?_, ?_⟩, ?_⟩
      · rintro _ ⟨z, hz, rfl⟩ ht
        exact (h hz).1 (Or.inl ht)
      · intro z hz ho
        exact (h hz).1 (Or.inr ho)
      · intro hz
        exact (h hz).2 rfl
    · rintro ⟨⟨ht, ho⟩, hn⟩ z hz
      refine ⟨?_, ?_⟩
      · rintro (htr | hout)
        · exact Set.disjoint_right.mp ht (mem_image_of_mem pt hz) htr
        · exact ho z hz hout
      · intro heq
        exact hn (heq ▸ hz)
  rw [he]
  exact ((P170.isOpen_miss (hK.image OnePoint.continuous_coe)).measurableSet.inter
    ho.measurableSet).inter hn

theorem open_inside (L : Loop) : IsOpen (inside L) :=
  ((P170.isOpen_inner L).preimage OnePoint.continuous_coe).sdiff isClosed_singleton

/-- Open subsets of the plane are determined by the rational compact balls they contain. -/
theorem open_eq_iff_balls {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V) :
    U = V ↔ ∀ (n : ℕ) (r : ℚ),
      closedBall (denseSeq ℂ n) (r : ℝ) ⊆ U ↔
        closedBall (denseSeq ℂ n) (r : ℝ) ⊆ V := by
  have hsub : ∀ {A C : Set ℂ}, IsOpen A →
      (∀ (n : ℕ) (r : ℚ), closedBall (denseSeq ℂ n) (r : ℝ) ⊆ A →
        closedBall (denseSeq ℂ n) (r : ℝ) ⊆ C) → A ⊆ C := by
    intro A C hA h z hz
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hA z hz
    obtain ⟨r, hr, hrε⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 3 by positivity)
    obtain ⟨n, hn⟩ := (denseRange_denseSeq ℂ).exists_dist_lt z hr
    apply h n r _ (ball_subset_closedBall hn)
    refine Subset.trans ?_ hb
    intro w hw
    rw [mem_ball]
    rw [mem_closedBall] at hw
    calc dist w z ≤ dist w (denseSeq ℂ n) + dist (denseSeq ℂ n) z := dist_triangle _ _ _
      _ < ε := by rw [dist_comm (denseSeq ℂ n)]; linarith
  refine ⟨fun h n r => by rw [h], fun h => ?_⟩
  exact Subset.antisymm (hsub hU fun n r => (h n r).mp)
    (hsub hV fun n r => (h n r).mpr)

instance ring_locallyCompact : LocallyCompactSpace (ring 0) :=
  (P615.isOpen_ring 0).locallyCompactSpace

/-- Restriction to the open punctured disk, preserving the compact-open topology. -/
def ringRead (f : ChartCode) : C(ring 0, ℂ) :=
  f.comp ⟨fun z => ⟨z.val, Or.inl z.property⟩,
    continuous_subtype_val.subtype_mk _⟩

theorem continuous_ringRead : Continuous ringRead := ContinuousMap.continuous_precomp _

theorem ringRead_apply (f : ChartCode) (z : ring 0) : ringRead f z = chart f z :=
  (chart_coe f ⟨z.val, Or.inl z.property⟩).symm

theorem ring_image (f : ChartCode) : chart f '' ring 0 = range (ringRead f) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w, hw⟩, ringRead_apply f ⟨w, hw⟩⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w.val, w.property, (ringRead_apply f w).symm⟩

theorem ringRead_open {f : ChartCode} (hf : f ∈ chartGood) :
    IsOpenMap (ringRead f) := by
  apply Pf.S23_T1.isOpenMap_of_differentiable (P615.isOpen_ring 0)
  · apply hf.1.congr
    intro z hz
    exact (Pf.S23_T1.ext_coe (ringRead f) ⟨z, hz⟩).trans (ringRead_apply f ⟨z, hz⟩)
  · intro z w h
    exact Subtype.ext (congrArg (Subtype.val : chartDomain → ℂ) (hf.2.1 h))

/-- Good open chart images admit countable compact-image containment tests. -/
theorem measurable_compact_image (B : Set ChartCode) (hB : MeasurableSet B)
    (hg : B ⊆ chartGood) {K : Set ℂ} (hK : IsCompact K) :
    MeasurableSet {f : ChartCode | f ∈ B ∧ K ⊆ chart f '' ring 0} := by
  let E : CompactExhaustion (ring 0) := CompactExhaustion.choice (ring 0)
  have hc (m : ℕ) : IsClosed {f : ChartCode | K ⊆ ringRead f '' E m} := by
    have he : {f : ChartCode | K ⊆ ringRead f '' E m} =
        ⋂ z ∈ K, {f : ChartCode | ∃ w ∈ E m, ringRead f w = z} := by
      ext f
      simp only [mem_iInter, mem_ofPred_eq]
      rfl
    rw [he]
    refine isClosed_biInter fun z _ => ?_
    apply Pf.S23_T1.isClosed_exists_mem
      (S := {p : (ring 0) × ChartCode | ringRead p.2 p.1 = z}) (E.isCompact m)
    exact isClosed_eq (continuous_eval.comp
      ((continuous_ringRead.comp continuous_snd).prodMk continuous_fst)) continuous_const
  have he : {f : ChartCode | f ∈ B ∧ K ⊆ chart f '' ring 0} =
      B ∩ ⋃ m : ℕ, {f : ChartCode | K ⊆ ringRead f '' E m} := by
    ext f
    simp only [mem_inter_iff, mem_iUnion, mem_ofPred_eq]
    apply and_congr_right
    intro hf
    rw [ring_image]
    exact Pf.S23_T1.subset_range_iff E (ringRead_open (hg hf)) hK
  rw [he]
  exact hB.inter (MeasurableSet.iUnion fun m => (hc m).measurableSet)

/-- The equality of the two open interiors is Borel on every Borel family of good codes. -/
theorem measurable_interior (B : Set ChartCode) (hB : MeasurableSet B)
    (hg : B ⊆ chartGood) : MeasurableSet {p : Loop × ChartCode |
      p.2 ∈ B ∧ chart p.2 '' ring 0 = inside p.1} := by
  have he : {p : Loop × ChartCode | p.2 ∈ B ∧ chart p.2 '' ring 0 = inside p.1} =
      {p : Loop × ChartCode | p.2 ∈ B} ∩ ⋂ (n : ℕ) (r : ℚ),
      {p : Loop × ChartCode |
        (p.2 ∈ B ∧ closedBall (denseSeq ℂ n) (r : ℝ) ⊆ chart p.2 '' ring 0) ↔
          closedBall (denseSeq ℂ n) (r : ℝ) ⊆ inside p.1} := by
    ext p
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    apply and_congr_right
    intro hf
    simp only [hf, true_and]
    exact open_eq_iff_balls (by rw [ring_image]; exact (ringRead_open (hg hf)).isOpen_range)
      (open_inside p.1)
  rw [he]
  refine (hB.preimage measurable_snd).inter (MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun r => ?_)
  have hm := (measurable_compact_image B hB hg (isCompact_closedBall (denseSeq ℂ n) (r : ℝ))).preimage
    (measurable_snd : Measurable (Prod.snd : Loop × ChartCode → ChartCode))
  have hn := (measurable_compact_inside (isCompact_closedBall (denseSeq ℂ n) (r : ℝ))).preimage
    (measurable_fst : Measurable (Prod.fst : Loop × ChartCode → Loop))
  exact hm.iff hn

/-- Borel interior and boundary image tests, on an arbitrary Borel set of good codes. -/
theorem Gap2_of : CriticalFK.P891.Gap2 :=
  Gap2_outline measurable_interior measurable_boundary

end CriticalFK.P992

#print axioms CriticalFK.P992.Gap2_of
