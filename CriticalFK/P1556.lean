import CriticalFK.P736Plan

/-! P1556: the finite composition identities pass through a punctured chart.
Both identities say that a layer is the closure of a union of traces. Inside the
exterior window the chart is a homeomorphism; off the window only the frontier
is left, and the root half-layer contains it. -/
noncomputable section
open Set Topology Filter MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1556
open S10 P211 P736

/-- The ball tests of a layer against a set say that the layer is its closure. -/
theorem hit_iff_closure {A : Layer} {T : Set ℂ} :
    (∀ n, Hit A n ↔ (T ∩ points (P201.bl n)).Nonempty) ↔ A.trace = closure T := by
  constructor
  · intro h
    apply Subset.antisymm
    · exact (P221.sub_closed_iff_basis isClosed_closure).2 fun n hn =>
        (closure_hit n).2 ((h n).1 hn)
    · exact closure_minimal ((P221.sub_closed_iff_basis A.closed.isClosed).2
        fun n hn => (h n).2 hn) A.closed.isClosed
  · intro h n
    unfold Hit
    rw [h]
    exact closure_hit n

/-- Relative closure in the window is read in the chart. -/
theorem closure_chart {D U : Window} {q : ℂ} {f g : ℂ → ℂ} (P : P201.Punct D U q f g)
    {S T : Set ℂ} (h : ∀ w ∈ points U, w ∈ T ↔ g w ∈ S) {w : ℂ} (hw : w ∈ points U) :
    w ∈ closure T ↔ g w ∈ closure S := by
  have hgw : g w ∈ P201.pn D q := P.hg.2.mapsTo hw
  have hU : ∀ᶠ z in 𝓝 w, z ∈ points U := U.isOpen.mem_nhds hw
  have hV : ∀ᶠ z in 𝓝 (g w), z ∈ P201.pn D q := (P201.pn D q).isOpen.mem_nhds hgw
  have hcg : Tendsto g (𝓝 w) (𝓝 (g w)) :=
    P.hg.1.continuousOn.continuousAt (U.isOpen.mem_nhds hw)
  have hcf : Tendsto f (𝓝 (g w)) (𝓝 w) := by
    have := P.hf.1.continuousOn.continuousAt ((P201.pn D q).isOpen.mem_nhds hgw)
    unfold ContinuousAt at this
    rwa [P.fg w hw] at this
  rw [mem_closure_iff_frequently, mem_closure_iff_frequently]
  constructor
  · intro hh
    exact hcg.frequently ((hh.and_eventually hU).mono fun z hz => (h z hz.2).1 hz.1)
  · intro hh
    refine hcf.frequently ((hh.and_eventually hV).mono fun z hz => ?_)
    refine (h (f z) (P.hf.2.mapsTo hz.2)).2 ?_
    rw [P.gf z hz.2]
    exact hz.1

/-- Transport of one closure identity. No assertion is made at the pole. -/
theorem closure_transport {D U : Window} {q : ℂ} {f g : ℂ → ℂ} (P : P201.Punct D U q f g)
    {A B : Layer} {S T : Set ℂ} (hAB : LayerMatch U g A B)
    (hST : ∀ w ∈ points U, w ∈ T ↔ g w ∈ S) (hB : P221.TraceBounds U B)
    (hT : frontier (points U) ⊆ T) (hT' : T ⊆ closure (points U))
    (h : A.trace = closure S) : B.trace = closure T := by
  ext w
  by_cases hw : w ∈ points U
  · rw [hAB w hw, h, closure_chart P hST hw]
  · have hf : w ∈ closure (points U) → w ∈ frontier (points U) := fun h1 =>
      ⟨h1, fun h2 => hw (interior_subset h2)⟩
    exact ⟨fun h1 => subset_closure (hT (hf (hB.closure h1))),
      fun h1 => hB.frontier (hf (closure_minimal hT' isClosed_closure h1))⟩

/-- The traces on the right of `Comp2`. -/
def compSet (N : HalfNode) : Set ℂ :=
  {z | z ∈ (HL N).trace ∨ ∃ j, CellIndex N.domain (HL N) j ∧
    (z ∈ (HL (ch N j)).trace ∨ ∃ i, CellIndex (ch N j).domain (HL (ch N j)) i ∧
      (ch (ch N j) i).mean = N.mean ∧ z ∈ (FF (ch (ch N j) i)).trace)}

/-- The traces on the right of `Sel`. -/
def selSet (N : HalfNode) (b : Bool) : Set ℂ :=
  {z | z ∈ (HL N).trace ∨ ∃ j, CellIndex N.domain (HL N) j ∧
    (ch N j).mean = N.mean + sg b ∧ z ∈ (FF (ch N j)).trace}

theorem comp_iff (N : HalfNode) : Comp2 N ↔ (FF N).trace = closure (compSet N) := by
  rw [← hit_iff_closure]
  refine forall_congr' fun n => iff_congr Iff.rfl ?_
  constructor
  · rintro (⟨z, hz, hn⟩ | ⟨j, hj, ⟨z, hz, hn⟩ | ⟨i, hi, hm, z, hz, hn⟩⟩)
    · exact ⟨z, Or.inl hz, hn⟩
    · exact ⟨z, Or.inr ⟨j, hj, Or.inl hz⟩, hn⟩
    · exact ⟨z, Or.inr ⟨j, hj, Or.inr ⟨i, hi, hm, hz⟩⟩, hn⟩
  · rintro ⟨z, hz | ⟨j, hj, hz | ⟨i, hi, hm, hz⟩⟩, hn⟩
    · exact Or.inl ⟨z, hz, hn⟩
    · exact Or.inr ⟨j, hj, Or.inl ⟨z, hz, hn⟩⟩
    · exact Or.inr ⟨j, hj, Or.inr ⟨i, hi, hm, z, hz, hn⟩⟩

theorem sel_iff (N : HalfNode) :
    Sel N ↔ ∀ b, (AL N (sg b)).trace = closure (selSet N b) := by
  refine forall_congr' fun b => ?_
  rw [← hit_iff_closure]
  refine forall_congr' fun n => iff_congr Iff.rfl ?_
  constructor
  · rintro (⟨z, hz, hn⟩ | ⟨j, hj, hm, z, hz, hn⟩)
    · exact ⟨z, Or.inl hz, hn⟩
    · exact ⟨z, Or.inr ⟨j, hj, hm, hz⟩, hn⟩
  · rintro ⟨z, hz | ⟨j, hj, hm, hz⟩, hn⟩
    · exact Or.inl ⟨z, hz, hn⟩
    · exact Or.inr ⟨j, hj, hm, z, hz, hn⟩

theorem tree_node {U : Window} {g : ℂ → ℂ} {n : ℕ} {N M : HalfNode}
    (h : TreeMatch U g n N M) : NodeMatch U g N M := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem comp_match {U : Window} {g : ℂ → ℂ} {N M : HalfNode} (h : TreeMatch U g 2 N M) :
    ∀ w ∈ points U, w ∈ compSet M ↔ g w ∈ compSet N := by
  obtain ⟨h0, h1, h2⟩ := h
  intro w hw
  constructor
  · rintro (hz | ⟨j, hj, hz⟩)
    · exact Or.inl ((h0.half w hw).1 hz)
    · obtain ⟨j', hj', hc, -, hd⟩ := h2 j hj
      refine Or.inr ⟨j', hj', ?_⟩
      rcases hz with hz | ⟨i, hi, hm, hz⟩
      · exact Or.inl ((hc.half w hw).1 hz)
      · obtain ⟨i', hi', he⟩ := hd i hi
        have he := tree_node he
        exact Or.inr ⟨i', hi', he.mean.trans (hm.trans h0.mean.symm), (he.full w hw).1 hz⟩
  · rintro (hz | ⟨j, hj, hz⟩)
    · exact Or.inl ((h0.half w hw).2 hz)
    · obtain ⟨j', hj', hc, hd, -⟩ := h1 j hj
      refine Or.inr ⟨j', hj', ?_⟩
      rcases hz with hz | ⟨i, hi, hm, hz⟩
      · exact Or.inl ((hc.half w hw).2 hz)
      · obtain ⟨i', hi', he⟩ := hd i hi
        have he := tree_node he
        exact Or.inr ⟨i', hi', he.mean.symm.trans (hm.trans h0.mean), (he.full w hw).2 hz⟩

theorem sel_match {U : Window} {g : ℂ → ℂ} {N M : HalfNode} (h : TreeMatch U g 2 N M)
    (b : Bool) : ∀ w ∈ points U, w ∈ selSet M b ↔ g w ∈ selSet N b := by
  obtain ⟨h0, h1, h2⟩ := h
  intro w hw
  constructor
  · rintro (hz | ⟨j, hj, hm, hz⟩)
    · exact Or.inl ((h0.half w hw).1 hz)
    · obtain ⟨j', hj', hc⟩ := h2 j hj
      have hc := tree_node hc
      exact Or.inr ⟨j', hj', by rw [hc.mean, hm, h0.mean], (hc.full w hw).1 hz⟩
  · rintro (hz | ⟨j, hj, hm, hz⟩)
    · exact Or.inl ((h0.half w hw).2 hz)
    · obtain ⟨j', hj', hc⟩ := h1 j hj
      have hc := tree_node hc
      exact Or.inr ⟨j', hj', by rw [← hc.mean, hm, h0.mean], (hc.full w hw).2 hz⟩

theorem half_le {U : Window} {g : ℂ → ℂ} {N M : HalfNode} (h : NodeMatch U g N M) :
    (HL M).trace ⊆ closure (points U) := h.half_bounds.closure.trans (closure_mono h.inside)

theorem full_le {U : Window} {g : ℂ → ℂ} {N M : HalfNode} (h : NodeMatch U g N M) :
    (FF M).trace ⊆ closure (points U) := h.full_bounds.closure.trans (closure_mono h.inside)

theorem comp_le {U : Window} {g : ℂ → ℂ} {N M : HalfNode} (h : TreeMatch U g 2 N M) :
    compSet M ⊆ closure (points U) := by
  rintro z (hz | ⟨j, hj, hz⟩)
  · exact half_le h.1 hz
  · obtain ⟨j', -, hc⟩ := h.2.2 j hj
    rcases hz with hz | ⟨i, hi, -, hz⟩
    · exact half_le hc.1 hz
    · obtain ⟨i', -, he⟩ := hc.2.2 i hi
      exact full_le (tree_node he) hz

theorem sel_le {U : Window} {g : ℂ → ℂ} {N M : HalfNode} (h : TreeMatch U g 2 N M)
    (b : Bool) : selSet M b ⊆ closure (points U) := by
  rintro z (hz | ⟨j, hj, -, hz⟩)
  · exact half_le h.1 hz
  · obtain ⟨j', -, hc⟩ := h.2.2 j hj
    exact full_le hc.1 hz

/-- **The deterministic piece of the plan of P736.** -/
theorem Gap3_of : CriticalFK.P736.Gap3 := by
  intro D U q f g P m k h ht hc hs
  have h0 := ht.1
  rw [comp_iff] at hc ⊢
  rw [sel_iff] at hs ⊢
  have hfr : frontier (points U) ⊆ (HL (rootNode U m h)).trace := h0.half_bounds.frontier
  exact ⟨closure_transport P h0.full (comp_match ht) h0.full_bounds
      (hfr.trans fun _ hz => Or.inl hz) (comp_le ht) hc,
    fun b => closure_transport P (h0.asym b) (sel_match ht b) (h0.asym_bounds b)
      (hfr.trans fun _ hz => Or.inl hz) (sel_le ht b) (hs b)⟩

end CriticalFK.P1556
