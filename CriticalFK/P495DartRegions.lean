import CriticalFK.P495DartSides

/-! P495: flags and loops in the two actual fillings. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P495
open ST1 S03 P84 S48 S09

def InCodeSide {x : FiniteMarked} {c : P191.CutCode}
    (e : TutteSide (representative x.1.2.1) ≃ RingDart c.2.2.1 c.2.2.2)
    (side : Bool) (u : ST1.Flag x.1.1) : Prop := ∃ a, e (.inl u) = sideDart c side a

theorem cut_dart_regions {x : FiniteMarked} {t : ST1.Flag x.1.1} {c : P191.CutCode} {e}
    (h : CutDarts x t c e) :
    (∀ u, comp (representative x.1.2.1) u = x.2.1 ↔ ∃ y, e (.inl u) = .inr y) ∧
    ∃ bl, Sides (representative x.1.2.1) x.2.1 (InCodeSide (x := x) (c := c) e false) (InCodeSide (x := x) (c := c) e true) bl := by
  obtain ⟨hb, hp, -, ht, hf, hn, hx, i, -, hi⟩ := h
  obtain ⟨hr, hs⟩ := dart_sides (side_facts P70.U3_tutte_of x.1.2.1) hp e ⟨hf, hn, hx⟩ i hi hb
  change comp (representative x.1.2.1) t = x.2.1 at ht
  rw [ht] at hr hs
  refine ⟨hr, (fun u => ∃ a, e (.inr (triangleOf (representative x.1.2.1) u)) = .inl a ∧ a.isLeft = true), ?_⟩
  change Sides _ _ (fun u => ∃ a : DiskDart c.2.2.1, e (.inl u) = .inl (.inl a))
    (fun u => ∃ a : DiskDart c.2.2.2, e (.inl u) = .inl (.inr a)) _
  simpa using hs

theorem cap_dart_regions {D : S08.Filling} (F : Frame D) :
    (∀ u, comp (representative F.cap.sample.1) u = capLoop F.cap ↔
      ∃ y, F.cap.darts (.inl u) = .inr y) := by
  obtain ⟨hb, hf, hn, hx, i, -, hi⟩ := F.exact
  exact (dart_sides (side_facts P70.U3_tutte_of F.cap.sample.1)
    (Nat.zero_lt_of_lt i.isLt) F.cap.darts ⟨hf, hn, hx⟩ i hi hb).1

theorem flag_mem_trace_component {n : ℕ+} (M : Decorated n) {u : ST1.Flag n} {p : Triangle}
    {L : Interface M.1.val M.2} (h : flagInclusion M.1.val u p ∈ interfaceTrace M.1.val M.2 L) :
    comp M u = L := by
  obtain ⟨t, ht, s, he⟩ := h
  have h1 := glue_lift M (Q := fun q => comp M q.1 = L ∧ P191.OnSegment M q.1 q.2)
    (fun u p i hp hq => P191.segment_step M L u p i hp hq) (Quotient.exact he)
  exact (h1.mpr ⟨ht, P191.onSegment_point M t s⟩).1

theorem component_invariant {n : ℕ+} {M : Decorated n} {P : ST1.Flag n → Prop}
    (h1 : ∀ u, P u → P (across M.1.val 1 u)) (hS : ∀ u, P u → P (seam M u))
    {u v : ST1.Flag n} (h : comp M u = comp M v) : P u ↔ P v := by
  have e1 : ∀ u, P (across M.1.val 1 u) = P u := fun u => propext
    ⟨fun hp => by have := h1 _ hp; rwa [P70.across_involutive] at this, h1 u⟩
  have eS : ∀ u, P (seam M u) = P u := fun u => propext
    ⟨fun hp => by have := hS _ hp; rwa [P70.seam_involutive] at this, hS u⟩
  apply iff_of_eq
  apply P70.reachable_invariant (interfaceGraph M.1.val M.2) P _
    (SimpleGraph.ConnectedComponent.exact h)
  intro a b hab
  rcases hab.2 with (h | h) | (h | h)
  · rw [← h]; exact (e1 a).symm
  · rw [← h]; exact (eS a).symm
  · rw [← h]; exact e1 b
  · rw [← h]; exact eS b

theorem code_side_component {x : FiniteMarked} {t : ST1.Flag x.1.1} {c : P191.CutCode} {e}
    (h : CutDarts x t c e) (side : Bool) {u v : ST1.Flag x.1.1}
    (huv : comp (representative x.1.2.1) u = comp (representative x.1.2.1) v) :
    InCodeSide (x := x) (c := c) e side u ↔ InCodeSide (x := x) (c := c) e side v := by
  obtain ⟨-, bl, hs⟩ := cut_dart_regions h
  cases side
  · exact component_invariant hs.a1 hs.aS huv
  · exact component_invariant hs.b1 hs.bS huv

theorem code_side_noncentral {x : FiniteMarked} {t : ST1.Flag x.1.1} {c : P191.CutCode} {e}
    (h : CutDarts x t c e) (side : Bool) {u : ST1.Flag x.1.1} (hu : InCodeSide (x := x) (c := c) e side u) :
    comp (representative x.1.2.1) u ≠ x.2.1 := by
  obtain ⟨-, bl, hs⟩ := cut_dart_regions h
  cases side
  · exact hs.al u hu
  · exact hs.bL u hu

#print axioms cut_dart_regions
#print axioms flag_mem_trace_component
#print axioms code_side_component
end CriticalFK.P495
