import CriticalFK.P952Ring

/-! P952: exhaustion of the events means that no step fits the coin of the loop beside the root. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P952
open I01 S03 S08 S48 P490 P656 P659 F14

variable {k : ℕ} {x : FiniteSample k}

/-- Without a peeling event no step fits the coin beside the root. -/
theorem halt_dir {z : PeelState (ST1.representative x.1.1)} (hz : z.Valid) (h : Placed z.disk)
    {E : Filling} {r} (hr : Rooted z E r) (hn : nextPeel x z=none) :
    P480.HaltS (dirOf x.2 (rootKey (atRoot z.disk E r))) z.frame.lengths E := by
  obtain ⟨i,hi⟩ := hr.1
  let D := atRoot z.disk E r
  have hrim : D.boundary=frameRim z.frame := hr.rim hz
  have hvalid : (PeelState.mk D z.frame).Valid :=
    by
    refine valid_from_rim (x:=x) (D:=D) (b:=z.frame) (hz.1.comp r.injective) (j := 0) ?_
    rw [List.rotate_zero]
    exact hrim
  have hplaced : Placed D := h.reroot hi
  have hp : 0 < D.filling.1 := by
    rw [valid_perimeter hvalid]
    simp [SideLengths.perimeter]
  intro step C F hA hs
  by_contra hnstep
  obtain ⟨c,hstep⟩ := Option.ne_none_iff_exists'.mp hnstep
  have hnum := P480.step_perimeter hstep
  have hbad : (∃ a, IsPeelEvent x ⟨D,z.frame⟩ a) → False := by
    rintro ⟨a,ha⟩
    exact nextPeel_none hn ⟨a,event_unroot hz hi ha⟩
  apply hbad
  cases step with
  | bridge t j =>
    cases t with
    | left =>
      obtain ⟨hC,B,_,hper,e,hjoin⟩ := (P480.fatt_left E C F j).mp hA
      apply complete_bridge_left hvalid hplaced hrim hjoin hper
      have hh : j+2 ≤ z.frame.left.length := hnum.1
      omega
    | right =>
      obtain ⟨hC,B,_,hper,e,hjoin⟩ := (P480.fatt_right E C F j).mp hA
      apply complete_bridge_right hvalid hplaced hrim hjoin hper
      exact hC ▸ hnum.1
  | face t runs =>
    obtain ⟨hk,hC,B,_,hper,e,hjoin⟩ := (P480.fatt_face E C F t runs).mp hA
    apply complete_face hvalid hplaced hrim hk hC hjoin hper hnum.2.1
    intro flag hf
    have hkey : rootKey D=physicalLoopKey (ST1.representative x.1.1) flag := by
      rw [rootKey_join hp hjoin,hf]
      rfl
    change t=dirOf x.2 (rootKey D) at hs
    rw [hs,hkey]
    rfl

end CriticalFK.P952
