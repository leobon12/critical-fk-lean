import CriticalFK.P1158Plan
import CriticalFK.P1742Corner

/-! P1616: a point disk which is cut off by a ring of triangles. All flags at its vertex lie on this ring, so
its anchor is on the ring: the direction of the ring is read at the anchor, whichever anchor was chosen. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1616
open I01 S03 S08 P490 P1158

variable {k : ℕ} {x : FiniteSample k}

theorem flag_origin {n : ℕ+} (M : ST1.Decorated n) (u : ST1.Flag n) (c : Bool) :
    ∃ a, (a = .inl u ∨ a = tutteFlip M (.inl u)) ∧ P70.sideColor M a = c ∧
      sideOrigin M a = ST1.flagInclusion M.1.val u (ST1.triangleCorner (if c then 0 else 2)) := by
  by_cases h : (!u.2) = c
  · refine ⟨_, .inl rfl, h, ?_⟩
    subst h
    cases hu : u.2 <;> simp [sideOrigin, hu]
  · refine ⟨_, .inr rfl, ?_, ?_⟩
    · have h1 := (P70.sideColor_flip M (.inl u)).2 ⟨u, rfl⟩
      have h2 : P70.sideColor M (.inl u) = !u.2 := rfl
      rw [h2] at h1
      revert h h1
      cases P70.sideColor M (tutteFlip M (.inl u)) <;> cases u.2 <;> cases c <;> simp
    · rw [flip_origin]
      revert h
      cases u.2 <;> cases c <;> simp [pt, cr]

theorem prev_next {N : ℕ} (j : Fin N) : cyclicPrev (cyclicNext j) = j := by
  refine Fin.ext ?_
  have := j.2
  change ((j.val+1) % N + N - 1) % N = j.val
  rcases Nat.lt_or_ge (j.val+1) N with h | h
  · rw [Nat.mod_eq_of_lt h, show j.val + 1 + N - 1 = j.val + N by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt this]
  · rw [show j.val + 1 = N by omega, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

/-- The anchor of a point disk is a dart of the ring which cut it off. -/
theorem anchor_on_ring {z : PeelState (ST1.representative x.1.1)} (hz : P659.Located z.disk) (hv : z.Valid)
    {s : F14.Side} {runs : List ℕ} {C R : EmbeddedDisk (ST1.representative x.1.1)} (h0 : C.filling.1 = 0)
    (h : EmbeddedFace x z s runs C R) :
    Sum.inl C.anchor ∈ range z.disk.dart ∧ s = if physicalDirection x C.anchor then .right else .left := by
  obtain ⟨hk, hsum, hper, e, hm, hCd, hRd, hb, hrb, i, t, ht, hs, hpt⟩ := h
  have H := run_RW C.filling.2 R.filling.2 s hk hsum.symm (by
    have hq := P656.valid_perimeter hv
    dsimp [SlotFrame.lengths,SideLengths.perimeter] at hq
    omega)
  -- all letters are true
  have hw : ∀ j : Fin (runWord s runs).length, (runWord s runs)[j] = true := by
    intro j
    by_contra hj
    have hj : (runWord s runs)[j] = false := by simpa using hj
    have h1 := ct_succ false j
    have h2 := ct_mono (runWord s runs) false (show j.val + 1 ≤ (runWord s runs).length by omega)
    rw [run_false, hsum, h0, h1, ite_eq_left hj] at h2
    omega
  let f : Fin (runWord s runs).length × Bool → TutteSide (ST1.representative x.1.1) := fun y => z.disk.dart (e (.inr y))
  have ff : ∀ j, tutteFlip _ (f (j, false)) = f (cyclicPrev j, true) := fun j => by
    simp only [f]; rw [← hz.flip, ← hm.1]; rfl
  have fc : ∀ j b, ∃ u, f (j, b) = .inl u := fun j b => (hz.cross _).1 ((hm.2.2.1 _).1 trivial)
  have fn : ∀ j, tutteNext _ (f (j, true)) = f (j, false) := fun j => by
    simp only [f]
    rw [← hz.next _ (fun h => h.uncrossed ((hm.2.2.1 (.inr (j, true))).1 trivial)), ← hm.2.1, next_ring,
      ite_eq_left (hw j).symm]
    rfl
  -- the colour of the ring darts
  have col1 : ∀ j, P70.sideColor _ (f (cyclicPrev j, false)) = P70.sideColor _ (f (j, false)) := fun j => by
    rw [← fn, ← ff, P656.color_turn]
  have colF : ∀ j j', P70.sideColor _ (f (j, false)) = P70.sideColor _ (f (j', false)) := by
    have hx : ∀ j, P70.sideColor _ (f (cyclicNext j, false)) = P70.sideColor _ (f (j, false)) := fun j => by
      rw [← col1 (cyclicNext j), prev_next]
    intro j j'
    exact P84.sameCycle_inv (P84.cycP _) (fun j => P70.sideColor _ (f (j, false))) hx (P84.cycP_trans j j')
  have colN : ∀ j, P70.sideColor _ (f (j, false)) = !P70.sideColor _ (f (cyclicPrev j, true)) := fun j => by
    have h1 := (P70.sideColor_flip _ (f (j, false))).2 (fc j false)
    rw [ff] at h1
    revert h1
    cases P70.sideColor _ (f (j, false)) <;> cases P70.sideColor _ (f (cyclicPrev j, true)) <;> simp
  obtain ⟨j0, -, -, hn0⟩ := H.next_flipRoot
  have col0 : P70.sideColor _ (f (j0, true)) = z.disk.blue := by
    have hr : P490.Slot z.disk.filling.2 (e (.inl (.inr false))) := by
      have h1 := P656.valid_active hv
      rw [← hm.2.2.2] at h1
      obtain ⟨m, hm1, hm2⟩ := List.mem_filterMap.1 h1
      obtain ⟨b, hb1, hb2⟩ := Option.map_eq_some_iff.1 hm2
      exact ⟨m, hb1.trans (congrArg some (hv.1 (P656.sideNumber_injective hb2)))⟩
    rw [← hz.rim _ hr]
    have h1 : f (j0, true) = tutteNext _ (tutteFlip _ (z.disk.dart (e (.inl (.inr false))))) := by
      rw [← hz.flip, ← hm.1, ← hz.next, ← hm.2.1]
      · change _ = z.disk.dart (e (faceNext _ _ _ (.inl (.inr true)))); rw [hn0]
      · intro hS
        have h2 := hS.next
        rw [← hm.2.1] at h2
        change P490.Slot _ (e (faceNext _ _ _ (.inl (.inr true)))) at h2
        rw [hn0] at h2
        exact h2.uncrossed ((hm.2.2.1 _).1 trivial)
    rw [h1, P656.color_turn]
  have colB : ∀ j, P70.sideColor _ (f (j, false)) = C.blue := by
    intro j
    rw [colF j (cyclicNext j0), colN, hb, ← col0, prev_next]
  -- the darts of the ring at the vertex are closed under turns
  let S : TutteSide (ST1.representative x.1.1) → Prop := fun a => ∃ j, a = f (j, false)
  have hS : ∀ a, S (tutteNext _ (tutteFlip _ a)) = S a := by
    intro a
    refine propext ⟨?_, ?_⟩
    · rintro ⟨j, hj⟩
      refine ⟨cyclicNext j, ?_⟩
      have h1 : tutteNext _ (tutteFlip _ (f (cyclicNext j, false))) = f (j, false) := by rw [ff, prev_next, fn]
      have h2 := congrArg (fun a => tutteNext _ (tutteNext _ a)) (hj.trans h1.symm)
      rw [P70.tutteNext_cube, P70.tutteNext_cube] at h2
      exact (P70.tutteFlip_involutive _).injective h2
    · rintro ⟨j, rfl⟩
      exact ⟨cyclicPrev j, by rw [ff, fn]⟩
  rw [hw i] at ht
  replace ht : f (i, true) = .inl t := ht
  have hft : tutteFlip _ (.inl t) = f (cyclicNext i, false) := by
    have h1 := ff (cyclicNext i)
    rw [prev_next, ht] at h1
    rw [← h1, P70.tutteFlip_involutive]
  obtain ⟨a, ha, hac, hao⟩ := flag_origin (ST1.representative x.1.1) t C.blue
  have hSa : S a := by
    rcases ha with rfl | rfl
    · exfalso
      have h1 := colN (cyclicNext i)
      rw [colB, prev_next, ht, hac] at h1
      revert h1; cases C.blue <;> simp
    · exact ⟨_, hft⟩
  obtain ⟨b, hb', hbc, hbo⟩ := flag_origin (ST1.representative x.1.1) C.anchor C.blue
  have hSb : S b := by
    have h1 : sideOrigin _ a = sideOrigin _ b := by rw [hao, hbo]; exact (hpt h0).symm
    exact (P1742.orbit _ S hS h1) ▸ hSa
  have hu : ∃ j c, f (j, c) = .inl C.anchor := by
    obtain ⟨j, hj⟩ := hSb
    rcases hb' with rfl | rfl
    · exact ⟨j, false, hj.symm⟩
    · exact ⟨cyclicPrev j, true, by rw [← ff, ← hj, P70.tutteFlip_involutive]⟩
  obtain ⟨j, c, hu⟩ := hu
  refine ⟨⟨_, hu⟩, ?_⟩
  have he := P659.face_ring_keys hz hm i true j c
  change P659.sideLoop _ (f (i, true)) = P659.sideLoop _ (f (j, c)) at he
  rw [ht, hu] at he
  change physicalLoopKey _ t = physicalLoopKey _ C.anchor at he
  unfold physicalDirection at hs ⊢
  rw [← he]
  exact hs

end CriticalFK.P1616
