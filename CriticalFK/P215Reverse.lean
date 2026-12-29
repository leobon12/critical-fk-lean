import CriticalFK.P215Contact
import CriticalFK.P215First
import CriticalFK.P215Drawn

/-! The reverse breadth-first inclusion, including the initial neighbor step. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P215
open S10

section
variable {J : AuxiliaryField} (C : P211.Ctx J) {W : S10.Wall}
  (hW : Occurs (walls false J) W) {s : Side} (hs : IsJordanWindow (sideWindow W s))
  {P : S10.Wall} {r : Side} (hP : EnclosingParent (walls true J) (W.side s) P r)
  (hNC : ∀ V, Occurs (walls true J) V → NoCrossing W V) {b : Bool}
  (hA : (closure (W.side s) ∩ (sideCarpet (walls true J) P r ∪ W.loop.trace)) \ {pole} =
    pt '' (asymmetricLayer (sideWindow W s) (baseMean W s) (P211.sg b) (baseField J W s)).trace)
include C hW hs hP hA

theorem vertex_full_trace {L : ST3.Loop} (hL : (graphAt J W s).vertex L) :
    L.trace ⊆ pt '' (P211.FF (P211.sideNode J W s)).trace := by
  have hc : L.trace ⊆ (graphAt J W s).gasket := by
    rcases hL with rfl | ⟨V, hV, rfl⟩ | ⟨V, hV, rfl, hsub, hi⟩
    · have hz := drawnHalfLayers_zero_eq_base (J := J) (P202.valid_of (C.val false) hW) hs.2
      rw [graphBall_zero] at hz
      exact hz ▸ P211.drawn_sub C hW hs hP hA 0
    · exact P202.trace_sub_sideCarpet (C.val false) hV
    · exact hsub
  intro x hx
  rw [C.car false W hW s]
  obtain ⟨z, hz, he⟩ := side_closure_subset_chart hs.2 (hc hx).1
  exact ⟨hc hx, by rw [← he]; exact OnePoint.coe_ne_infty z⟩

include hNC

theorem first_ball_drawn : graphBall (graphAt J W s) 1 ⊆
    pt '' drawnHalfLayers (sideWindow W s) (baseMean W s) (baseField J W s) 1 := by
  have hz := drawnHalfLayers_zero_eq_base (J := J) (P202.valid_of (C.val false) hW) hs.2
  have hbase : W.loop.trace ⊆ pt '' drawnHalfLayers (sideWindow W s)
      (baseMean W s) (baseField J W s) 1 := by
    rw [graphBall_zero] at hz
    change pt '' drawnHalfLayers (sideWindow W s) (baseMean W s) (baseField J W s) 0 = W.loop.trace at hz
    rw [← hz]
    exact image_mono (drawnHalfLayers_mono _ _ _ (Nat.zero_le 1))
  intro x hx
  obtain ⟨L, hv, hd, hxL⟩ := (mem_graphBall_iff _ 1 x).mp hx
  obtain ⟨y, hyL, hyB⟩ := reached_loop_attachment (j := 0) hd
  rw [graphBall_zero] at hyB
  rcases hv with rfl | ⟨V, hV, rfl⟩ | ⟨V, hV, rfl, hc, hi⟩
  · exact hbase hxL
  · exact False.elim (disjoint_left.mp (P202.side_disj (P202.valid_of (C.val false) hW) s)
      (hV.2.1 hyL) hyB)
  · exact image_mono (drawn_contains_layer (a := []) (by simp) rfl rfl)
      (first_shifted_neighbor C hW hs hP hNC hA hV hi ⟨y, hyL, hyB⟩ hxL)

theorem sweep_ball_subset (ht : TerminalOff (P211.sideNode J W s)) :
    ∀ j, graphBall (graphAt J W s) j ⊆
      pt '' drawnHalfLayers (sideWindow W s) (baseMean W s) (baseField J W s) j := by
  have hg : SweepGood (P211.sideNode J W s) := by
    unfold SweepGood
    intro a
    dsimp only
    intro hp hl
    exact (C.nice false W hW s hs a hp hl).two.A
  have hfwd := sweep_drawn_subset C hW hs hP hA
  have hzero := drawnHalfLayers_zero_eq_base (J := J) (P202.valid_of (C.val false) hW) hs.2
  have hn0 : P211.Nice (P211.sideNode J W s) := C.nice false W hW s hs [] rfl rfl
  intro j
  induction j with
  | zero => exact hzero.symm.subset
  | succ j ih =>
    cases j with
    | zero => exact first_ball_drawn C hW hs hP hNC hA
    | succ k =>
      intro x hx
      obtain ⟨L, hv, hd, hxL⟩ := (mem_graphBall_iff _ (k + 1 + 1) x).mp hx
      by_cases hold : graphDistance (graphAt J W s) L ≤ (k + 1 : ℕ)
      · exact image_mono (drawnHalfLayers_mono _ _ _ (Nat.le_succ (k + 1)))
          (ih ((mem_graphBall_iff _ (k + 1) x).mpr ⟨L, hv, hold, hxL⟩))
      have hoff : ∀ y ∈ L.trace,
          y ∉ pt '' drawnHalfLayers (sideWindow W s) (baseMean W s) (baseField J W s) k := by
        intro y hy hdw
        exact hold (distance_le_of_touch hv ⟨y, hy, hfwd k hdw⟩)
      obtain ⟨y, hyL, hyB⟩ := reached_loop_attachment hd
      obtain ⟨z, hzD, rfl⟩ := ih hyB
      have hLF := vertex_full_trace C hW hs hP hA hv
      have hzF : z ∈ (P211.FF (P211.sideNode J W s)).trace := P211.pt_mem.mp (hLF hyL)
      have hzoff : z ∉ drawnHalfLayers (sideWindow W s) (baseMean W s) (baseField J W s) k :=
        fun h => hoff (pt z) hyL ⟨z, h, rfl⟩
      have hzU : z ∈ points (sideWindow W s) := by
        by_contra h
        apply hzoff
        apply drawnHalfLayers_mono _ _ _ (Nat.zero_le k)
        rw [drawnHalfLayers_zero]
        exact ⟨hn0.two.F.closure hzF, fun hi => h (interior_subset hi)⟩
      obtain ⟨a, ha, hp, hl, hzN⟩ := active_of_off_drawn ht hzU hzF k hzoff
      have hzH := drawn_in_node hg hp hl hzN (by rwa [ha])
      have hsub := sweep_contact_drawn C hW hs hP hNC hA ht hp hl hv hLF hzN hzH hyL
      rw [ha] at hsub
      exact hsub hxL

end
end CriticalFK.P215
