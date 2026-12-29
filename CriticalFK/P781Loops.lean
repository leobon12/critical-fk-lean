import CriticalFK.P781Sets
import CriticalFK.P493Matching

/-! P781, part 5: `InteriorDecoration` is the projection of a Borel relation: the bijection of the
occurrences is one map of the indices of the measurable enumeration. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical
namespace CriticalFK.P781
open S08 ST3

/-- The part of the plane outside of the closed disk, on the sphere. -/
def outPart : Set Sphere := OnePoint.some '' (closedBall (0 : ℂ) 1)ᶜ

/-- The image of the trace of a loop in `InteriorDecoration`. -/
def pushTrace (e : SphereClosureMap) (L : Loop) : Set Sphere :=
  closureExtension e '' {z : ℂ | OnePoint.some z ∈ L.trace}

theorem push_eq (e : SphereClosureMap) (L : Loop) : pushTrace e L =
    e '' {z : S07.ClosedDisk | (OnePoint.some (z : ℂ) : Sphere) ∈ L.trace} ∪
      {q | q = OnePoint.infty ∧ (L.trace ∩ outPart).Nonempty} := by
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    by_cases h : z ∈ closedBall (0 : ℂ) 1
    · exact Or.inl ⟨⟨z, h⟩, hz, (ext_of e ⟨z, h⟩).symm⟩
    · exact Or.inr ⟨dite_eq_right h, _, hz, z, h, rfl⟩
  · rintro (⟨z, hz, rfl⟩ | ⟨rfl, _, hx, z, hz, rfl⟩)
    · exact ⟨z, hz, ext_of e z⟩
    · exact ⟨z, hx, dite_eq_right hz⟩

theorem push_closed (e : SphereClosureMap) (L : Loop) : IsClosed (pushTrace e L) := by
  rw [push_eq]
  refine IsClosed.union ?_ ?_
  · have h : IsClosed {z : S07.ClosedDisk | (OnePoint.some (z : ℂ) : Sphere) ∈ L.trace} :=
      (P170.trace_isClosed L).preimage (OnePoint.continuous_coe.comp continuous_subtype_val)
    exact (h.isCompact.image e.continuous).isClosed
  · exact ((Set.subsingleton_singleton (a := (OnePoint.infty : Sphere))).anti
      fun q hq => hq.1).finite.isClosed

/-- Meeting an open set is an open condition on a loop. -/
theorem isOpen_hit {O : Set Sphere} (hO : IsOpen O) : IsOpen {L : Loop | (L.trace ∩ O).Nonempty} := by
  have hC : IsClosed {L : Loop | L.trace ⊆ Oᶜ} := by
    refine isClosed_of_closure_subset fun L hL => ?_
    obtain ⟨u, hu, hl⟩ := mem_closure_iff_seq_limit.1 hL
    intro x hx
    by_contra hxO
    have hxO : x ∈ O := not_not.1 hxO
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO x hxO
    obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.1 hl ε hε)
    have h1 := (P39.trace_lipschitz.dist_le_mul (u n) L).trans_lt (by simpa using hn n le_rfl)
    have h2 : hausdorffDist L.trace (u n).trace < ε := by rw [hausdorffDist_comm]; exact h1
    obtain ⟨y, hy, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hx h2
      (hausdorffEDist_ne_top_of_nonempty_of_bounded (P170.trace_nonempty _) (P170.trace_nonempty _)
        (P170.trace_isCompact _).isBounded (P170.trace_isCompact _).isBounded)
    exact hu n hy (hb (by rwa [mem_ball, dist_comm]))
  convert hC.isOpen_compl using 1
  ext L
  simp only [mem_ofPred_eq, mem_compl_iff, not_subset, not_not, Set.Nonempty, mem_inter_iff]

theorem outPart_open : IsOpen outPart :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ isClosed_closedBall.isOpen_compl

/-- The images of two loops through a chart: a Borel relation. -/
theorem measurableSet_push :
    MeasurableSet {q : (SphereClosureMap × Loop) × Loop | q.2.trace = pushTrace q.1.1 q.1.2} := by
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis Sphere
  have hsep : ∀ {A C : Set Sphere}, IsClosed C →
      (∀ U ∈ B, (A ∩ closure U).Nonempty → (C ∩ closure U).Nonempty) → A ⊆ C := by
    intro A C hC h y hy
    by_contra hn
    obtain ⟨V, h1, h2, h3⟩ := exists_mem_nhds_isClosed_subset (hC.isOpen_compl.mem_nhds hn)
    obtain ⟨U, hU, hyU, hUV⟩ := hB.mem_nhds_iff.1 h1
    obtain ⟨x, hx, hxU⟩ := h U hU ⟨y, hy, subset_closure hyU⟩
    exact h3 (closure_minimal hUV h2 hxU) hx
  have he : {q : (SphereClosureMap × Loop) × Loop | q.2.trace = pushTrace q.1.1 q.1.2} =
      ⋂ U ∈ B, {q | (q.2.trace ∩ closure U).Nonempty ↔ (pushTrace q.1.1 q.1.2 ∩ closure U).Nonempty} := by
    ext q
    simp only [mem_iInter, mem_ofPred_eq]
    refine ⟨fun h U _ => by rw [h], fun h => Subset.antisymm ?_ ?_⟩
    · exact hsep (push_closed _ _) fun U hU => (h U hU).1
    · exact hsep (P170.trace_isClosed _) fun U hU => (h U hU).2
  rw [he]
  refine MeasurableSet.biInter hBc fun U _ => ?_
  have h1 : MeasurableSet {q : (SphereClosureMap × Loop) × Loop | (q.2.trace ∩ closure U).Nonempty} := by
    have h := (P170.isOpen_miss (isClosed_closure (s := U)).isCompact).measurableSet.compl.preimage
      (measurable_snd : Measurable (Prod.snd : (SphereClosureMap × Loop) × Loop → Loop))
    refine (congrArg MeasurableSet (Set.ext fun q => ?_)).mpr h
    exact not_disjoint_iff_nonempty_inter.symm
  have h2 : MeasurableSet {p : SphereClosureMap × Loop | (pushTrace p.1 p.2 ∩ closure U).Nonempty} := by
    have hC : IsClosed {p : SphereClosureMap × Loop | ∃ z : S07.ClosedDisk, (z, p) ∈
        {r : S07.ClosedDisk × (SphereClosureMap × Loop) |
          (OnePoint.some (r.1 : ℂ) : Sphere) ∈ r.2.2.trace ∧ r.2.1 r.1 ∈ closure U}} := by
      refine closed_proj (IsClosed.inter ?_ ?_)
      · exact isClosed_trace.preimage ((continuous_snd.comp continuous_snd).prodMk
          (OnePoint.continuous_coe.comp (continuous_subtype_val.comp continuous_fst)))
      · exact isClosed_closure.preimage (continuous_ev.comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    have hO : MeasurableSet {p : SphereClosureMap × Loop |
        (OnePoint.infty : Sphere) ∈ closure U ∧ (p.2.trace ∩ outPart).Nonempty} :=
      (MeasurableSet.const _).inter ((isOpen_hit outPart_open).measurableSet.preimage measurable_snd)
    refine (congrArg MeasurableSet (Set.ext fun p => ?_)).mpr (hC.measurableSet.union hO)
    rw [mem_ofPred_eq, push_eq]
    constructor
    · rintro ⟨q, ⟨z, hz, rfl⟩ | ⟨rfl, h⟩, hq⟩
      · exact Or.inl ⟨z, hz, hq⟩
      · exact Or.inr ⟨hq, h⟩
    · rintro (⟨z, hz, hq⟩ | ⟨hq, h⟩)
      · exact ⟨_, Or.inl ⟨z, hz, rfl⟩, hq⟩
      · exact ⟨_, Or.inr ⟨rfl, h⟩, hq⟩
  exact h1.iff (h2.preimage measurable_fst)

/-! ## The bijection -/

abbrev present (Γ : LoopCollection) (n : ℕ) : Prop := S07.loopEnumerator Γ n ≠ none

/-- One map of the indices which gives the bijection. -/
def IndexRel (Γ Δ : LoopCollection) (U : Set Sphere) (e : SphereClosureMap) (w : ℕ → ℕ) : Prop :=
  (∀ n k, w n = k → present Δ n → present Γ k ∧ (P493.enumLoop Γ k).trace ⊆ U ∧
    (P493.enumLoop Γ k).trace = pushTrace e (P493.enumLoop Δ n)) ∧
  (∀ n m, present Δ n → present Δ m → w n = w m → n = m) ∧
  ∀ k, present Γ k → (P493.enumLoop Γ k).trace ⊆ U → ∃ n, present Δ n ∧ w n = k

theorem present_index {Γ : LoopCollection} (i : Occurrence Γ) : present Γ (P493.occurrenceIndex i) := by
  rw [present, P493.occurrenceIndex_spec]
  exact Option.some_ne_none _

theorem decoration_iff {Γ Δ : LoopCollection} {U : Set Sphere} {e : SphereClosureMap} :
    InteriorDecoration Γ Δ U e ↔ ∃ w, IndexRel Γ Δ U e w := by
  constructor
  · rintro ⟨b, hb⟩
    let w : ℕ → ℕ := fun n => if h : present Δ n then
      P493.occurrenceIndex (b (P493.slotOccurrence Δ n h)).val else 0
    have hw (n : ℕ) (h : present Δ n) :
        w n = P493.occurrenceIndex (b (P493.slotOccurrence Δ n h)).val := dite_eq_left h
    refine ⟨w, ?_, ?_, ?_⟩
    · rintro n _ rfl hn
      rw [hw n hn, P493.enumLoop_occurrenceIndex, P493.enumLoop_slotOccurrence Δ n hn]
      exact ⟨present_index _, (b _).2, hb _⟩
    · intro n m hn hm h
      rw [hw n hn, hw m hm] at h
      have h1 := b.injective (Subtype.ext (P493.occurrenceIndex_injective Γ h))
      rw [← P493.index_slotOccurrence Δ n hn, h1, P493.index_slotOccurrence]
    · intro k hk hU
      rw [P493.enumLoop_slotOccurrence Γ k hk] at hU
      obtain ⟨j, hj⟩ := b.surjective ⟨P493.slotOccurrence Γ k hk, hU⟩
      refine ⟨P493.occurrenceIndex j, present_index j, ?_⟩
      have h1 : P493.slotOccurrence Δ (P493.occurrenceIndex j) (present_index j) = j :=
        P493.occurrenceIndex_injective Δ (P493.index_slotOccurrence _ _ _)
      rw [hw _ (present_index j), h1, hj, P493.index_slotOccurrence]
  · rintro ⟨w, h1, h2, h3⟩
    have hv (i : Occurrence Δ) := h1 (P493.occurrenceIndex i) _ rfl (present_index i)
    let f : Occurrence Δ → {i : Occurrence Γ | (occurrenceLoop i).trace ⊆ U} := fun i =>
      ⟨P493.slotOccurrence Γ _ (hv i).1, by
        rw [mem_ofPred_eq, ← P493.enumLoop_slotOccurrence]; exact (hv i).2.1⟩
    have hf : Function.Bijective f := by
      constructor
      · intro i j hij
        have h := congrArg (fun q => P493.occurrenceIndex q.val) hij
        simp only [f, P493.index_slotOccurrence] at h
        exact P493.occurrenceIndex_injective Δ (h2 _ _ (present_index i) (present_index j) h)
      · rintro ⟨j, hj⟩
        obtain ⟨n, hn, hnk⟩ := h3 (P493.occurrenceIndex j) (present_index j)
          (by rw [P493.enumLoop_occurrenceIndex]; exact hj)
        refine ⟨P493.slotOccurrence Δ n hn, Subtype.ext (P493.occurrenceIndex_injective Γ ?_)⟩
        simp only [f, P493.index_slotOccurrence]
        exact hnk
    refine ⟨Equiv.ofBijective f hf, fun i => ?_⟩
    change (occurrenceLoop (P493.slotOccurrence Γ _ (hv i).1)).trace = pushTrace e (occurrenceLoop i)
    rw [← P493.enumLoop_slotOccurrence, (hv i).2.2, P493.enumLoop_occurrenceIndex]

abbrev DecInput := (LoopCollection × LoopCollection) × (SphereClosureMap × (Loop × Bool))

/-- **The loops of a cut: a coded relation.** -/
theorem cod_decoration : Cod {q : DecInput |
    InteriorDecoration q.1.1 q.1.2 (sideDomain q.2.2.1 q.2.2.2) q.2.1} := by
  refine Cod.mk (W := ℕ → ℕ)
    (Q := {p | IndexRel p.1.1.1 p.1.1.2 (sideDomain p.1.2.2.1 p.1.2.2.2) p.1.2.1 p.2})
    ?_ fun q => decoration_iff
  have mΓ : Measurable fun p : DecInput × (ℕ → ℕ) => p.1.1.1 := measurable_fst.fst.fst
  have mΔ : Measurable fun p : DecInput × (ℕ → ℕ) => p.1.1.2 := measurable_fst.fst.snd
  have mw (n : ℕ) : Measurable fun p : DecInput × (ℕ → ℕ) => p.2 n :=
    (measurable_pi_apply n).comp measurable_snd
  have pΓ (n : ℕ) : MeasurableSet {p : DecInput × (ℕ → ℕ) | present p.1.1.1 n} :=
    (P493.measurableSet_enum_present n).preimage mΓ
  have pΔ (n : ℕ) : MeasurableSet {p : DecInput × (ℕ → ℕ) | present p.1.1.2 n} :=
    (P493.measurableSet_enum_present n).preimage mΔ
  have lΓ (n : ℕ) := (P493.measurable_enumLoop n).comp mΓ
  have lΔ (n : ℕ) := (P493.measurable_enumLoop n).comp mΔ
  have hU (k : ℕ) : MeasurableSet {p : DecInput × (ℕ → ℕ) |
      (P493.enumLoop p.1.1.1 k).trace ⊆ sideDomain p.1.2.2.1 p.1.2.2.2} :=
    measurableSet_within.preimage ((lΓ k).prodMk measurable_fst.snd.snd)
  have hR (n k : ℕ) : MeasurableSet {p : DecInput × (ℕ → ℕ) |
      (P493.enumLoop p.1.1.1 k).trace = pushTrace p.1.2.1 (P493.enumLoop p.1.1.2 n)} :=
    measurableSet_push.preimage ((measurable_fst.snd.fst.prodMk (lΔ n)).prodMk (lΓ k))
  have hw (n k : ℕ) : MeasurableSet {p : DecInput × (ℕ → ℕ) | p.2 n = k} :=
    measurableSet_eq_fun (mw n) measurable_const
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · exact forall_meas fun n => forall_meas fun k =>
      (hw n k).imp ((pΔ n).imp ((pΓ k).inter ((hU k).inter (hR n k))))
  · exact forall_meas fun n => forall_meas fun m => (pΔ n).imp ((pΔ m).imp
      ((measurableSet_eq_fun (mw n) (mw m)).imp (MeasurableSet.const _)))
  · refine forall_meas fun k => (pΓ k).imp ((hU k).imp ?_)
    have h : MeasurableSet (⋃ n, {p : DecInput × (ℕ → ℕ) | present p.1.1.2 n} ∩ {p | p.2 n = k}) :=
      MeasurableSet.iUnion fun n => (pΔ n).inter (hw n k)
    refine (congrArg MeasurableSet (Set.ext fun p => ?_)).mpr h
    simp only [mem_iUnion]
    exact Iff.rfl

end CriticalFK.P781
