import CriticalFK.P221RawBalls
import CriticalFK.P215First
import CriticalFK.P221ConditionalSupport

/-! The raw full-wall ball identity on a bounded ordinary wall side. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

theorem noCrossing_into_side {V W : S10.Wall} (hW : W.Valid) {s : Side}
    (hn : NoCrossing V W) (hi : (V.loop.trace ∩ W.side s).Nonempty) :
    V.loop.trace ⊆ closure (W.side s) := by
  obtain ⟨x, hxV, hxW⟩ := hi
  have hs := P209.wall_sides hW
  cases s with
  | left =>
    rcases hn with hn | hn
    · exact hn
    · exact False.elim (disjoint_left.mp (hs.disj.closure_right hs.openA) hxW (hn hxV))
  | right =>
    rcases hn with hn | hn
    · exact False.elim (disjoint_left.mp (hs.disj.symm.closure_right hs.openB) hxW (hn hxV))
    · exact hn

section
variable {J : AuxiliaryField} (C : P211.Ctx J) {W : S10.Wall}
  (hW : Occurs (walls false J) W) {s : Side} (hs : IsJordanWindow (sideWindow W s))
  {P : S10.Wall} {r : Side} (hP : EnclosingParent (walls true J) (W.side s) P r)
  (hNC : ∀ V, Occurs (walls true J) V → NoCrossing W V) {b : Bool}
  (hA : (closure (W.side s) ∩ (sideCarpet (walls true J) P r ∪ W.loop.trace)) \ {pole} =
    pt '' (P211.AL (P211.sideNode J W s) (P211.sg b)).trace)
  (hR : RawNice (P211.sideNode J W s))

include C hW hs hP hA
theorem raw_root_state :
    RawEvenWallState J (P211.sideNode J W s) (P211.sg b) := by
  refine ⟨?_, P211.root_kv C hW hs hP hA, ?_⟩
  · cases b <;> norm_num [P211.sg]
  · exact fun i hi => P211.cell_ew (C.val false) (P202.valid_of (C.val false) hW)
      hs.2 (C.car false W hW s) hi

include hNC hR
theorem raw_root_full_or_cover (a : List ℕ)
    (hne : (points (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a).domain).Nonempty)
    (q : Bool) :
    P215.FullCells (walls q J)
      (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a) ∨
    P215.KindCover (walls q J)
      (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a) := by
  have hst := raw_root_state C hW hs hP hA
  apply raw_full_or_cover C hW (P211.sideNode J W s) (P211.sg b) hst hR hs.2 rfl
    (P215.fullCells_of_carpet (C.val false) hW rfl hs.2 (C.car false W hW s))
    _ a hne q
  intro i hi
  have hn : P211.Nice (P211.sideNode J W s) := C.nice false W hW s hs [] rfl rfl
  by_cases hm : (P211.ch (P211.sideNode J W s) i).mean = baseMean W s + P211.sg b
  · exact P215.fullCells_first_high C hW hs hP hNC hA hi hm
  · have hlow : (P211.ch (P211.sideNode J W s) i).mean = baseMean W s - P211.sg b := by
      have ht := P211.ch_mean hn.two hi
      change (P211.ch (P211.sideNode J W s) i).mean = baseMean W s - 1 ∨
        (P211.ch (P211.sideNode J W s) i).mean = baseMean W s + 1 at ht
      cases b <;> norm_num [P211.sg] at hm ⊢ <;>
        rcases ht with ht | ht <;> first | linarith | (exfalso; apply hm; linarith)
    have hne' : (points (sweepNode (sideWindow W s) (baseMean W s)
        (baseField J W s) [i]).domain).Nonempty := ⟨_, P211.cell_nonempty hi⟩
    have hni := P211.nice_ch (hR [i] hne')
    exact P215.fullCells_island C hW hni
      (P212.next_field 0 _ i (V := ⊤) _ le_top rfl)
      (hs.2.subset (P202.cell_le' _ _ _)) ((hst.other i hi).1 hlow)

omit hP hNC hA hR in
theorem root_wall_confinement (i : ℕ)
    (hi : (wallTrace (comparisonWalls J) i ∩ onSphere (sideWindow W s)).Nonempty) :
    wallTrace (comparisonWalls J) i ⊆ pt '' closure (points (sideWindow W s)) := by
  obtain ⟨x, hxi, hxU⟩ := hi
  cases hV : comparisonWalls J i with
  | none => simp [wallTrace, hV] at hxi
  | some V =>
    have htr : wallTrace (comparisonWalls J) i = V.loop.trace := by simp [wallTrace, hV]
    rw [htr] at hxi ⊢
    have hWv := P202.valid_of (C.val false) hW
    have he := P211.side_eq_onSphere hWv (P211.bounded_no_pole hWv hs.2) (Subset.refl (W.side s))
    rw [he] at hxU
    apply Subset.trans _ (P215.side_closure_subset_chart hs.2)
    obtain ⟨q, hq⟩ := (occurs_comparisonWalls_iff J V).mp ⟨i, hV⟩
    cases q
    · have hne : V.loop ≠ W.loop := fun h =>
        disjoint_left.mp (P202.side_disj hWv s) hxU (h ▸ hxi)
      exact (P202.sub_side hWv (P202.trace_connected (P202.valid_of (C.val false) hq)).isPreconnected
        (P202.disj_of (C.val false) hq hW hne) ⟨x, hxi, hxU⟩).trans subset_closure
    · exact noCrossing_into_side hWv (C.nc V W hq hW) ⟨x, hxi, hxU⟩

theorem raw_root_ball_eq (base : ℕ) (hbase : comparisonWalls J base = some W) (n : ℕ) :
    pt '' rawDrawing (sideWindow W s) (baseMean W s) (baseField J W s) n =
      fullWallBall (comparisonWalls J) base n ∩ pt '' closure (points (sideWindow W s)) := by
  let R := P211.sideNode J W s
  have hWv := P202.valid_of (C.val false) hW
  have he := P211.side_eq_onSphere hWv (P211.bounded_no_pole hWv hs.2) (Subset.refl (W.side s))
  have hzero : pt '' frontier (points R.domain) = wallTrace (comparisonWalls J) base := by
    rw [wallTrace, hbase]
    exact (P211.trace_of_side hWv hs.2 he.symm).symm
  have hst := raw_root_state C hW hs hP hA
  have hfwd := rawDrawing_subset_fullWallBall (comparisonWalls J)
    (comparisonWalls_null J C.val) base R hR hs.2 hzero
    (fun a ha => (raw_attached_wall_cover C hW R (P211.sg b) hst hR hs.2 rfl a ha).mono
      (fun V hV => P220.comparisonWalls_occurs J _ V hV))
  apply Subset.antisymm (subset_inter (hfwd n) (image_mono (rawDrawing_subset_closure R hR n)))
  apply fullWallBall_subset_rawDrawing (comparisonWalls J) base R hR hzero hfwd
    (root_wall_confinement C hW hs)
  · intro i hin htouch
    cases hV : comparisonWalls J i with
    | none => simp [wallTrace, hV] at hin
    | some V =>
      have htr : wallTrace (comparisonWalls J) i = V.loop.trace := by simp [wallTrace, hV]
      change (wallTrace _ i ∩ onSphere (sideWindow W s)).Nonempty at hin
      rw [htr, he] at hin
      rw [htr, wallTrace, hbase] at htouch
      rw [htr]
      obtain ⟨q, hq⟩ := (occurs_comparisonWalls_iff J V).mp ⟨i, hV⟩
      cases q
      · obtain ⟨x, hxV, hxW⟩ := hin
        have hne : V.loop ≠ W.loop := fun h =>
          disjoint_left.mp (P202.side_disj hWv s) hxW (h ▸ hxV)
        obtain ⟨y, hyV, hyW⟩ := htouch
        exact False.elim (disjoint_left.mp (P202.disj_of (C.val false) hq hW hne) hyV hyW)
      · exact (P215.first_shifted_neighbor C hW hs hP hNC hA hq hin htouch).trans
          (image_mono (halfLayer_subset_rawDrawing R.domain R.mean R.field []
            ((P211.side_window_conn hWv (P211.bounded_no_pole hWv hs.2) (Subset.refl _)).1)))
  · intro a z i hz hzH hzi
    cases hV : comparisonWalls J i with
    | none => simp [wallTrace, hV] at hzi
    | some V =>
      have htr : wallTrace (comparisonWalls J) i = V.loop.trace := by simp [wallTrace, hV]
      rw [htr] at hzi ⊢
      obtain ⟨q, hq⟩ := (occurs_comparisonWalls_iff J V).mp ⟨i, hV⟩
      exact raw_contact_drawn C R hs.2 hR (raw_root_full_or_cover C hW hs hP hNC hA hR)
        hq hz hzH hzi

end
end CriticalFK.P221
