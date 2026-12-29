import CriticalFK.P1616Point

/-! P1999: when a ring of triangles cuts off a point disk, every dart of the ring touches this point. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1999
open I01 S03 S08 P490 P1158 P1616

variable {k : ℕ} {x : FiniteSample k}

/-- **All ring darts end at the point.** The argument is that of `P1616.anchor_on_ring`. -/
theorem ring_point {z : PeelState (ST1.representative x.1.1)} (hz : P659.Located z.disk) (hv : z.Valid)
    {s : F14.Side} {runs : List ℕ} {C R : EmbeddedDisk (ST1.representative x.1.1)} (h0 : C.filling.1 = 0)
    (hk : 0 < runs.length) (hsum : runs.sum = C.filling.1) (hper : R.filling.1 + 2 = z.disk.filling.1 + runs.length)
    {e : FaceDart C.filling.2 R.filling.2 (runWord s runs).length ≃ DiskDart z.disk.filling.2}
    (hm : ActiveModel z (faceFlip C.filling.2 R.filling.2) (faceNext C.filling.2 R.filling.2 (runWord s runs))
      (faceCrossed C.filling.2 R.filling.2) (.inl (.inr false)) e)
    (hb : C.blue = !z.disk.blue) (i j : Fin (runWord s runs).length) {t u : ST1.Flag (ST4.size k)}
    (ht : z.disk.dart (e (.inr (i,(runWord s runs)[i]))) = .inl t)
    (hu : z.disk.dart (e (.inr (j,(runWord s runs)[j]))) = .inl u) :
    ST1.flagInclusion (ST1.representative x.1.1).1.val t (ST1.triangleCorner (if C.blue then 0 else 2)) =
      ST1.flagInclusion (ST1.representative x.1.1).1.val u (ST1.triangleCorner (if C.blue then 0 else 2)) := by
  have H := run_RW C.filling.2 R.filling.2 s hk hsum.symm (by
    have hq := P656.valid_perimeter hv
    dsimp [SlotFrame.lengths,SideLengths.perimeter] at hq
    omega)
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
  have col1 : ∀ j, P70.sideColor _ (f (cyclicPrev j, false)) = P70.sideColor _ (f (j, false)) := fun j => by
    rw [← fn, ← ff, P656.color_turn]
  have org1 : ∀ j, sideOrigin _ (f (cyclicPrev j, false)) = sideOrigin _ (f (j, false)) := fun j => by
    rw [← fn, ← ff, P490.origin_turn]
  have colF : ∀ j j', P70.sideColor _ (f (j, false)) = P70.sideColor _ (f (j', false)) := by
    have hx : ∀ j, P70.sideColor _ (f (cyclicNext j, false)) = P70.sideColor _ (f (j, false)) := fun j => by
      rw [← col1 (cyclicNext j), prev_next]
    intro j j'
    exact P84.sameCycle_inv (P84.cycP _) (fun j => P70.sideColor _ (f (j, false))) hx (P84.cycP_trans j j')
  have orgF : ∀ j j', sideOrigin _ (f (j, false)) = sideOrigin _ (f (j', false)) := by
    have hx : ∀ j, sideOrigin _ (f (cyclicNext j, false)) = sideOrigin _ (f (j, false)) := fun j => by
      rw [← org1 (cyclicNext j), prev_next]
    intro j j'
    exact P84.sameCycle_inv (P84.cycP _) (fun j => sideOrigin _ (f (j, false))) hx (P84.cycP_trans j j')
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
  -- the corner is the origin of the dart behind
  have key : ∀ i t, f (i, true) = .inl t → ST1.flagInclusion (ST1.representative x.1.1).1.val t
      (ST1.triangleCorner (if C.blue then 0 else 2)) = sideOrigin _ (f (i, false)) := by
    intro i t ht
    have hft : tutteFlip _ (.inl t) = f (cyclicNext i, false) := by
      have h1 := ff (cyclicNext i)
      rw [prev_next, ht] at h1
      rw [← h1, P70.tutteFlip_involutive]
    obtain ⟨a, ha, hac, hao⟩ := flag_origin (ST1.representative x.1.1) t C.blue
    rcases ha with rfl | rfl
    · exfalso
      have h1 := colN (cyclicNext i)
      rw [colB, prev_next, ht, hac] at h1
      revert h1; cases C.blue <;> simp
    · rw [← hao, hft]; exact orgF _ _
  rw [hw i] at ht
  rw [hw j] at hu
  rw [key i t ht, key j u hu]
  exact orgF _ _
end CriticalFK.P1999
