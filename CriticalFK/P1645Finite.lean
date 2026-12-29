import CriticalFK.P1645Defs
import CriticalFK.P964Pool
import CriticalFK.P865Central
import CriticalFK.P1350
import CriticalFK.P910Trace

/-! P1645: exact integer identities at one finite size. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1645
open I01 S08 P965

variable {x : PalmSample} {n : S12.Address}

theorem rimLen_eq {c} (hc : mosaicCaller x n = some c) : rimLen x n = c.disk.filling.1 := by
  simp [rimLen, hc, P656.boundary_length]

theorem sourceAt_eq {c} (hc : mosaicCaller x n = some c) : sourceAt x n = c.sourceIndex := by simp [sourceAt, hc]

theorem first_state {c} (hc : mosaicCaller x n = some c) : mosaicState x n 0 = some ⟨c.disk, frameAt c.disk.boundary c.sourceIndex
    (c.disk.boundary.idxOf ((c.target x.2.1).getD c.active))⟩ := by simp [mosaicState, hc]

/-- **Length and target of a rim** from the source and the two first side lengths. -/
theorem rim_facts {c} (hc : mosaicCaller x n = some c) (hv : P656.CallerValid c) (ht : (c.target x.2.1).isSome) :
    rimLen x n = sideLen x n 0 .left + sideLen x n 0 .right + 2 ∧
      targetAt x n = (sourceAt x n + sideLen x n 0 .left + 1) % rimLen x n := by
  suffices h : rimLen x n = sideLen x n 0 .left + sideLen x n 0 .right + 2 ∧ ∃ e : ℤ, (0 ≤ targetAt x n ∧ targetAt x n < rimLen x n) ∧
      targetAt x n = sourceAt x n + sideLen x n 0 .left + 1 - e * rimLen x n by
    obtain ⟨h1, e, ⟨h2, h3⟩, h4⟩ := h
    refine ⟨h1, ?_⟩
    rw [← Int.sub_mul_emod_self_right _ e, ← h4, Int.emod_eq_of_lt h2 h3]
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 ht
  have hp := P656.target_perimeter hv (by simp [ht])
  have hS : c.sourceIndex < c.disk.filling.1 := hv.2.2.resolve_right (by omega)
  obtain ⟨h1, h2⟩ := P656.target_spec ht
  have hnd := P656.boundary_nodup c.disk hv.1
  have hlen := P656.boundary_length c.disk
  have hT : c.disk.boundary.idxOf t < c.disk.boundary.length := List.idxOf_lt_length_iff.2 (hv.2.1 t h1)
  have hne : c.disk.boundary.idxOf t ≠ c.sourceIndex := fun h => h2 (by
    have h3 := List.getElem?_idxOf (hv.2.1 t h1)
    unfold FanCaller.active
    rw [← h, h3]; rfl)
  have e1 : targetAt x n = c.disk.boundary.idxOf t := by simp [targetAt, hc, ht]
  have hs : ∀ s, sideLen x n 0 s = ((frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)).sideList s).length := fun s => by
    simp only [sideLen, first_state hc, ht, Option.map_some, Option.getD_some]
  rw [rimLen_eq hc, sourceAt_eq hc, e1, hs, hs]
  have hg := P1350.gap_mod (p := c.disk.boundary.length) (s := c.sourceIndex) (by omega) hT
  simp only [frameAt, SlotFrame.sideList, List.length_reverse, List.length_drop, List.length_take, List.length_rotate, Nat.mod_eq_of_lt hT]
  rw [hg]
  split_ifs with h
  · exact ⟨by omega, 1, by omega, by omega⟩
  · exact ⟨by omega, 0, by omega, by omega⟩

/-- A step: lengths of the child and of the sides. -/
theorem step_lengths {l : ℕ} {z e} (hz : mosaicState x n l = some z) (he : (mosaicTrace x n)[l]? = some e) :
    (∀ s k, e.step = .bridge s k → e.child.filling.1 = k) ∧
    ∀ s runs, e.step = .face s runs → e.child.filling.1 = runs.sum ∧ (sideLen x n (l + 1) s : ℤ) = sideLen x n l s + runs.length - 2 ∧
      ∃ f, FacePanelIdentification x.2.1 z s runs e.child e.after.disk f := by
  obtain ⟨c, hc⟩ : ∃ c, mosaicCaller x n = some c := by
    obtain ⟨c, hc, -⟩ := Option.bind_eq_some_iff.mp hz
    exact ⟨c, hc⟩
  obtain ⟨z', hz', hv, -, -, h1⟩ := P872.step_data hc he
  cases hz.symm.trans hz'
  obtain ⟨-, -, -, hl, h⟩ := hv
  rcases e with ⟨st, ins, C, E⟩
  refine ⟨fun s k hs => ?_, fun s runs hs => ?_⟩
  · dsimp only at hs; subst hs
    cases ins with
    | face => exact h.elim
    | bridge => exact h.2.2.1.symm
  · dsimp only at hs; subst hs
    cases ins with
    | bridge => exact h.elim
    | face =>
      obtain ⟨-, -, ⟨-, h2, -, f, q1, q2, q3, -⟩, -⟩ := h
      refine ⟨h2.symm, ?_, f, q1, q2, q3⟩
      simp only [lengthStep] at hl
      split_ifs at hl with h3
      have h4 := Option.some.inj hl
      have e1 : sideLen x n (l + 1) s = E.frame.lengths.get s := by simp only [sideLen, h1]; cases s <;> rfl
      have e2 : sideLen x n l s = z.frame.lengths.get s := by simp only [sideLen, hz]; cases s <;> rfl
      rw [e1, e2, ← h4]
      cases s <;> simp only [SideLengths.get, SideLengths.set] at h3 ⊢ <;> omega

/-! The ring panels: all inner bases have a number below the number of outer bases. -/

theorem count_false (w : List Bool) : ((List.finRange w.length).filter fun i => w[i] = false).length = w.count false := by
  have h1 : (List.finRange w.length).map (fun i => w[i]) = w := by
    simp
  conv_rhs => rw [← h1]
  rw [List.count, List.countP_map, List.countP_eq_length_filter]
  congr 1

theorem total_of {N k l : ℕ} (w : Fin N → Bool) (h1 : (List.ofFn w).count true = k) (hN : N = k + l) (hk : 0 < k) :
    ((List.finRange N).filter fun i => w i = false ∧ ((List.ofFn w).take (i.val + 1)).count true - 1 < k).length = l := by
  have h2 := List.count_false_add_count_true (List.ofFn w)
  rw [List.length_ofFn] at h2
  have h4 : ((List.finRange N).filter fun i => w i = false).length = (List.ofFn w).count false := by
    rw [List.ofFn_eq_map, List.count, List.countP_map, List.countP_eq_length_filter]
    congr 1
  rw [show l = (List.ofFn w).count false by omega, ← h4]
  congr 1
  refine List.filter_congr fun i _ => ?_
  have h5 := ((List.take_sublist (i.val + 1) (List.ofFn w)).count_le true)
  have h6 : ((List.ofFn w).take (i.val + 1)).count true - 1 < k := by omega
  simp only [h6, and_true]

theorem face_total {z : PeelState (ST1.representative x.2.1.1.1)} {e s runs} (hs : e.step = .face s runs)
    (hf : ∃ f, FacePanelIdentification x.2.1 z s runs e.child e.after.disk f) (hr : 0 < runs.length) :
    innerBefore (facePanel x.2.1 z e) runs.length = runs.sum := by
  have key : ∀ r : RingPanel (ST1.representative x.2.1.1.1), r = facePanel x.2.1 z e → innerBefore r runs.length = runs.sum := by
    intro r hrr
    unfold facePanel at hrr
    split at hrr
    · next h => rw [h] at hs; cases hs
    · next s' runs' h =>
      rw [h] at hs
      cases hs
      rw [dite_eq_left hf] at hrr
      subst hrr
      unfold innerBefore
      dsimp only
      have h1 : (List.count false (runWord s runs)) = runs.sum := by
        have := P490.run_false s runs
        unfold P490.ct at this
        rw [List.take_length, ← List.countP_eq_length_filter] at this
        exact this
      rw [← h1, ← count_false]
      congr 1
      refine List.filter_congr fun i _ => ?_
      have h2 := ((List.take_sublist (i.val + 1) (runWord s runs)).count_le true)
      have h3 : (runWord s runs).count true = runs.length := by
        have := P490.run_true s runs
        unfold P490.ct at this
        rw [List.take_length, ← List.countP_eq_length_filter] at this
        exact this
      have h4 : (if s = .left then ((runWord s runs).take (i.val + 1)).count true - 1
          else runs.length - 1 - (((runWord s runs).take (i.val + 1)).count true - 1)) < runs.length := by split_ifs <;> omega
      simp only [h4, and_true]
  exact key _ rfl

theorem central_total (hc : ∃ c, mosaicCaller x [] = some c) (hk : 0 < palmBlue x) :
    innerBefore (centralPanel x) (palmBlue x) = palmRed x := by
  obtain ⟨c, hc⟩ := hc
  obtain ⟨pair, hp, -⟩ := Option.bind_eq_some_iff.mp hc
  unfold embeddedCut at hp
  dsimp only at hp
  cases hq : S03.selectedCut (markedLoop x)
      (S03.bluePerimeter (ST1.representative (markedLoop x).map) (markedLoop x).loop)
      (S03.redPerimeter (ST1.representative (markedLoop x).map) (markedLoop x).loop) with
  | none => rw [hq] at hp; simp only [bind, Option.bind] at hp; contradiction
  | some c =>
    rw [hq] at hp
    simp only [bind, Option.bind] at hp
    split at hp
    case isFalse => contradiction
    case isTrue h =>
    have hpanel : centralPanel x = ⟨palmBlue x + palmRed x, palmBlue x,
        (fun i => ((List.ofFn c.1.val).take (i.val+1)).count true - 1),
        (fun i => crossedFlag (h.choose.symm (.inr (i,c.1.val i)))),
        (fun i => (S03.ringBase c.1 c.2.1 c.2.2 i).map (fun a => sideNumber (h.choose.symm a))),
        c.1.val⟩ := by
      unfold centralPanel palmBlue palmRed
      dsimp only
      rw [hq]
      exact dite_eq_left h
    rw [hpanel]
    exact total_of c.1.val (P872.count_word c.1) rfl hk

end CriticalFK.P1645
