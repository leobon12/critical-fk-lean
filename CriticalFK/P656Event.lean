import CriticalFK.P656Slots
import CriticalFK.P490Face
import CriticalFK.P490Bridge
import CriticalFK.P480Attach
import CriticalFK.P487Attach

/-! P656: each incidence-certified event is a step of the rooted disk exploration. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P656
open I01 S03 S08 S48 F14

variable {k : ℕ} {x : FiniteSample k}

structure LiftedStep (z : PeelState (ST1.representative x.1.1))
    (E : Filling) (r : DiskDart E.2 ≃ DiskDart z.disk.filling.2)
    (a : PeelEvent (ST1.representative x.1.1)) where
  filling : Filling
  rootMap : DiskDart filling.2 ≃ DiskDart a.after.disk.filling.2
  childMap : DiskDart a.child.filling.2 → DiskDart E.2
  restMap : DiskDart filling.2 → DiskDart E.2
  attach : Attach E a.step ⟨a.child.filling, childMap⟩ ⟨filling, restMap⟩
  rooted : Rooted a.after filling rootMap
  child_eq : ∀ b, z.disk.dart (r (childMap b)) = a.child.dart b
  rest_eq : ∀ b, z.disk.dart (r (restMap b)) = a.after.disk.dart (rootMap b)

theorem rooted_after {z : PeelState (ST1.representative x.1.1)} {E : Filling} {r i j : _}
    (hz : z.Valid) (hr : IsReroot E z.disk.filling i r)
    (ht : P490.At z.disk.filling (fun a => sideNumber (z.disk.dart a)) j z.frame.target)
    (he : (z.frame.left.length+1+i) % z.disk.filling.1 = j % z.disk.filling.1) :
    Rooted z E r := by
  apply rooted_of_target hz hr
  exact (ht.mod he.symm).reroot hr (by
    rw [hr.1, valid_perimeter hz]
    simp [SlotFrame.lengths, SideLengths.perimeter])

theorem event_lift {z : PeelState (ST1.representative x.1.1)}
    {E : Filling} {r} (hr : Rooted z E r)
    {a : PeelEvent (ST1.representative x.1.1)} (ha : IsPeelEvent x z a) :
    Nonempty (LiftedStep z E r a) := by
  rcases a with ⟨step, inst, C, Z⟩
  obtain ⟨hz, hZ, hs, hl, hm⟩ := ha
  have hp : E.1 = z.frame.lengths.perimeter := hr.per.trans (valid_perimeter hz)
  have hq := valid_perimeter hZ
  have ht := hr.target hz
  have htt := applySlot_target hs
  dsimp only at hz hZ hs hl hm hq htt
  cases step with
  | bridge s j =>
    cases inst with
    | face => cases hm
    | bridge s' j' paired =>
      obtain ⟨rfl, rfl, hj, hm, _⟩ := hm
      have hnum := P480.step_perimeter hl
      have hper : C.filling.1 + Z.disk.filling.1 + 2 = E.1 := by
        dsimp only at hj hl hq hnum
        rw [← hj, hq, hp]
        omega
      obtain ⟨F, r', hrr⟩ := P480.rer_exists (newRoot Z.disk.filling.1 (.bridge s j)) Z.disk.filling
      cases s with
      | left =>
        simp only [ite_true] at hm
        obtain ⟨e, he, hC, hR, _⟩ := hm
        have hJ := hr.join hz.1 he
        have ht' := P490.bridge_at_right hJ hper
          (m := z.frame.left.length - j - 1) (by
            dsimp [SlotFrame.lengths, SideLengths.perimeter, SideLengths.get] at hp hq hnum
            omega)
          (by convert ht using 1 <;>
              dsimp [SlotFrame.lengths, SideLengths.get] at hnum ⊢ <;> omega)
        have hlabel : P490.At Z.disk.filling (fun a => sideNumber (Z.disk.dart a))
            (z.frame.left.length-j-1) Z.frame.target := by
          simpa only [Equiv.trans_apply, Equiv.apply_symm_apply, ← hR, ← htt] using ht'
        have hL : Z.frame.left.length = z.frame.left.length-j-2 := by
          exact congrArg SideLengths.left (P487.step_left hl).2
        refine ⟨⟨F, r', (fun a => r.symm (e (.inl (.inl a)))),
          (fun a => r.symm (e (.inl (.inr (r' a))))), ?_, ?_, ?_, ?_⟩⟩
        · exact ⟨hj.symm, Z.disk.filling, r', e.trans r.symm, hrr, hper, hJ,
            fun _ => rfl, fun _ => rfl⟩
        · apply rooted_after hZ hrr hlabel
          dsimp only [newRoot]
          congr 1
          dsimp [SlotFrame.lengths, SideLengths.get] at hnum
          omega
        · intro a; simpa only [Equiv.apply_symm_apply] using (hC a).symm
        · intro a; simpa only [Equiv.apply_symm_apply] using (hR (r' a)).symm
      | right =>
        simp only [reduceCtorEq, ite_false] at hm
        obtain ⟨e, he, hR, hC, _⟩ := hm
        have hJ := hr.join hz.1 he
        have hper' : Z.disk.filling.1 + C.filling.1 + 2 = E.1 := by omega
        have ht' := P490.bridge_at_left hJ hper' (m := z.frame.left.length)
          (by dsimp [SlotFrame.lengths, SideLengths.perimeter, SideLengths.get] at hp hq hnum; omega) ht
        have hlabel : P490.At Z.disk.filling (fun a => sideNumber (Z.disk.dart a))
            z.frame.left.length Z.frame.target := by
          simpa only [Equiv.trans_apply, Equiv.apply_symm_apply, ← hR, ← htt] using ht'
        have hL : Z.frame.left.length = z.frame.left.length := by
          exact congrArg SideLengths.left (P487.step_right hl).2
        refine ⟨⟨F, r', (fun a => r.symm (e (.inl (.inr a)))),
          (fun a => r.symm (e (.inl (.inl (r' a))))), ?_, ?_, ?_, ?_⟩⟩
        · exact ⟨hj.symm, Z.disk.filling, r', e.trans r.symm, hrr, hper', hJ,
            fun _ => rfl, fun _ => rfl⟩
        · apply rooted_after hZ hrr hlabel
          dsimp only [newRoot]
          rw [hL, show z.frame.left.length + 1 + (Z.disk.filling.1-1) =
            z.frame.left.length + Z.disk.filling.1 by
              dsimp [SlotFrame.lengths, SideLengths.perimeter] at hq; omega,
            Nat.add_mod_right]
        · intro a; simpa only [Equiv.apply_symm_apply] using (hC a).symm
        · intro a; simpa only [Equiv.apply_symm_apply] using (hR (r' a)).symm
  | face s runs =>
    cases inst with
    | bridge => cases hm
    | face s' degree xs coin =>
      obtain ⟨rfl, rfl, hm, _⟩ := hm
      obtain ⟨hk, hsum, hper, e, he, hC, hR, _⟩ := hm
      have hper' : Z.disk.filling.1 + 2 = E.1 + runs.length := by rw [hr.per]; exact hper
      have hw := P490.run_RW C.filling.2 Z.disk.filling.2 s hk hsum.symm
        (by dsimp [SlotFrame.lengths, SideLengths.perimeter] at hp; omega)
      have hJ := hr.join hz.1 he
      have ht' := P490.face_at hw hJ (by simpa only [P490.run_true] using hper')
        (by dsimp [SlotFrame.lengths, SideLengths.perimeter] at hp; omega) ht
      have hlabel : P490.At Z.disk.filling (fun a => sideNumber (Z.disk.dart a))
          (runs.length-1+z.frame.left.length) Z.frame.target := by
        simpa only [Equiv.trans_apply, Equiv.apply_symm_apply, ← hR, ← htt, P490.run_true] using ht'
      obtain ⟨F, r', hrr⟩ := P480.rer_exists (newRoot Z.disk.filling.1 (.face s runs)) Z.disk.filling
      refine ⟨⟨F, r', (fun a => r.symm (e (.inl (.inl (.inl a))))),
        (fun a => r.symm (e (.inl (.inl (.inr (r' a)))))), ?_, ?_, ?_, ?_⟩⟩
      · exact ⟨hk, hsum.symm, Z.disk.filling, r', e.trans r.symm, hrr, hper', hJ,
          fun _ => rfl, fun _ => rfl⟩
      · apply rooted_after hZ hrr hlabel
        cases s with
        | left =>
          have hL := congrArg SideLengths.left (P487.step_face hl).2
          change Z.frame.left.length = z.frame.left.length + runs.length - 2 at hL
          have hh := (P487.step_face hl).1.2
          change 2 ≤ z.frame.left.length + runs.length at hh
          dsimp only [newRoot]
          congr 1
          omega
        | right =>
          have hL := congrArg SideLengths.left (P487.step_face hl).2
          change Z.frame.left.length = z.frame.left.length at hL
          dsimp only [newRoot]
          rw [Nat.add_mod_mod, hL,
            show z.frame.left.length+1+(runs.length+Z.disk.filling.1-2) =
              (runs.length-1+z.frame.left.length)+Z.disk.filling.1 by
                dsimp [SlotFrame.lengths, SideLengths.perimeter] at hq; omega,
            Nat.add_mod_right]
      · intro a; simpa only [Equiv.apply_symm_apply] using (hC a).symm
      · intro a; simpa only [Equiv.apply_symm_apply] using (hR (r' a)).symm

end CriticalFK.P656
