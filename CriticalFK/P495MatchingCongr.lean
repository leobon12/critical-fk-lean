import CriticalFK.P495RoundLoopTest

/-! P495: replacing matching predicates on eligible loops. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace CriticalFK.P495
open ST3 S08 S09 S48

theorem FiniteLoopMatching.imp {I : Type*} {Γ : LoopCollection}
    {P P' : I → Prop} {T T' V V' : Loop → Prop} {R R' : I → Loop → Prop} {U U' : I → Prop}
    (hP : ∀ i, P i ↔ P' i) (hT : ∀ j : Occurrence Γ, T (occurrenceLoop j) ↔ T' (occurrenceLoop j))
    (hR : ∀ i (j : Occurrence Γ), P i → T (occurrenceLoop j) → R i (occurrenceLoop j) → R' i (occurrenceLoop j))
    (hU : ∀ i, P i → U i → U' i)
    (hV : ∀ j : Occurrence Γ, T (occurrenceLoop j) → V (occurrenceLoop j) → V' (occurrenceLoop j))
    (h : FiniteLoopMatching Γ P T R U V) : FiniteLoopMatching Γ P' T' R' U' V' := by
  obtain ⟨A, f, hf, hi, hu, hv⟩ := h
  refine ⟨A, f, fun i => ⟨(hP i).1 (hf i).1, (hT (f i)).1 (hf i).2.1,
    hR i (f i) (hf i).1 (hf i).2.1 (hf i).2.2⟩, hi, ?_, ?_⟩
  · intro i hp hn
    exact hU i ((hP i).2 hp) (hu i ((hP i).2 hp) hn)
  · intro j ht hn
    exact hV j ((hT j).2 ht) (hv j ((hT j).2 ht) hn)

theorem FiniteLoopMatching.congr {I : Type*} {Γ : LoopCollection}
    {P P' : I → Prop} {T T' V V' : Loop → Prop} {R R' : I → Loop → Prop} {U U' : I → Prop}
    (hP : ∀ i, P i ↔ P' i) (hT : ∀ j : Occurrence Γ, T (occurrenceLoop j) ↔ T' (occurrenceLoop j))
    (hR : ∀ i (j : Occurrence Γ), P i → T (occurrenceLoop j) → (R i (occurrenceLoop j) ↔ R' i (occurrenceLoop j)))
    (hU : ∀ i, P i → (U i ↔ U' i))
    (hV : ∀ j : Occurrence Γ, T (occurrenceLoop j) → (V (occurrenceLoop j) ↔ V' (occurrenceLoop j))) :
    FiniteLoopMatching Γ P T R U V ↔ FiniteLoopMatching Γ P' T' R' U' V' := by
  constructor
  · exact FiniteLoopMatching.imp hP hT (fun i j hp ht => (hR i j hp ht).1)
      (fun i hp => (hU i hp).1) (fun j ht => (hV j ht).1)
  · exact FiniteLoopMatching.imp (fun i => (hP i).symm) (fun j => (hT j).symm)
      (fun i j hp ht => (hR i j ((hP i).2 hp) ((hT j).2 ht)).2)
      (fun i hp => (hU i ((hP i).2 hp)).2) (fun j ht => (hV j ((hT j).2 ht)).2)

theorem RoundPlacement.post_closed_iff {x : FiniteMarked} {side : Bool}
    (p : RoundPlacement x side) (H : Sphere ≃ₜ Sphere) {S : Set Sphere}
    (hS : H '' closedDisc = S) (z : Source x.1) :
    (p.place.trans H) z ∈ S ↔ z ∈ sourceClosedSide x side := by
  change H (p.place z) ∈ S ↔ _
  rw [← hS, H.injective.mem_set_image]
  exact p.closed_iff z

theorem roundLoopsTest_iff {x : FiniteMarked} {side : Bool}
    (p : RoundPlacement x side) {r : CutRecord} (hr : RecordGood r)
    {L : ST2.State × Loop → ℝ}
    (hL : ∀ j : Occurrence r.1.2.1, L (r.1.1, occurrenceLoop j) = intrinsicLength r.1.1 (occurrenceLoop j))
    (H : Sphere ≃ₜ Sphere)
    (he : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, H (OnePoint.some z) = closureExtension (r.2.2.1 side) z)
    (hS : H '' closedDisc = closure (sideDomain r.1.2.2.1 (recordSide r side))) (ε : ℝ) :
    roundLoopsTest p L ε r ↔
      SideLoopsNear ε x r.1.2.1 r.1.2.2.1 (intrinsicLength r.1.1)
        (closure (sideDomain r.1.2.2.1 (recordSide r side))) (p.place.trans H) (postTour H p.tour) := by
  rw [sideLoopsNear_finiteMatching hr.simple]
  apply FiniteLoopMatching.congr
  · intro i
    apply and_congr_right
    intro _
    rw [image_subset_iff]
    exact forall_congr' fun z => imp_congr_right fun _ => (p.post_closed_iff H hS z).symm
  · exact hr.loopOnSide_iff side
  · intro i j hi _
    have ht : p.readTour (r.2.2.1 side) i = postTour H p.tour i := by
      rw [RoundPlacement.readTour, dif_pos hi.2]
      exact p.chartTour_eq i hi.2 he
    simp only [ht, hL j]
  · intro i hi
    have ht : p.readTour (r.2.2.1 side) i = postTour H p.tour i := by
      rw [RoundPlacement.readTour, dif_pos hi.2]
      exact p.chartTour_eq i hi.2 he
    rw [ht]
  · intros
    rfl

#print axioms roundLoopsTest_iff
end CriticalFK.P495
