import CriticalFK.P656CompleteFace
import CriticalFK.P656Unroot

/-! P656: exhaustion of geometric events is the finite exploration stopping rule. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P656
open I01 S03 S08 S48 P490 F14

variable {k : ℕ} {x : FiniteSample k}

theorem halt_of_none {z : PeelState (ST1.representative x.1.1)}
    (hz : z.Valid) (h : Placed z.disk) {E : Filling} {r}
    (hr : Rooted z E r) (hn : nextPeel x z = none) :
    ∃ s, P480.HaltS s z.frame.lengths E := by
  obtain ⟨i,hi⟩ := hr.1
  let D := atRoot z.disk E r
  have hrim : D.boundary=frameRim z.frame := hr.rim hz
  have hvalid : (PeelState.mk D z.frame).Valid :=
    valid_from_rim (hz.1.comp r.injective) (j := 0) (by simpa using hrim)
  have hplaced : Placed D := h.reroot hi
  have hp : 0 < D.filling.1 := by
    rw [valid_perimeter hvalid]
    simp [SideLengths.perimeter]
  let d := slotDart D hp 0
  let s : Side := match D.dart (diskNext _ (diskFlip _ d)) with
    | .inl t => if physicalDirection x t then .right else .left
    | .inr _ => .left
  refine ⟨s,?_⟩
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
    have he : e (.inl (.inr false))=d :=
      Option.some.inj ((hjoin.2.2.2 0 hp).symm.trans (slotDart_spec D hp 0))
    change t=s at hs
    have hf' : D.dart (diskNext _ (diskFlip _ d)) = .inl flag := by
      exact (congrArg (fun q : DiskDart E.2 => D.dart (diskNext E.2 (diskFlip E.2 q))) he).symm.trans hf
    simpa only [s,hf'] using hs

end CriticalFK.P656
