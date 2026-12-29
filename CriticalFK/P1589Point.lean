import CriticalFK.P659Directions
import CriticalFK.P266Flags

/-! P1589: the direction of a POINT disk behind a face step. All flags at the isolated vertex lie on the loop of the
exposed ring, so the free anchor of the point disk plays no role. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1589
open I01 S03 S08 S48 P656 P490 P84 P659 ST1

/-- A set of flags which is closed under the two crossings at a corner contains all flags at this corner. -/
theorem corner_closed {n : ℕ+} (σ : Rotation n) (R : Flag n → Prop) (c : Bool)
    (h1 : ∀ v, R v → R (across σ 1 v)) (h2 : ∀ v, R v → R (across σ (if c then 2 else 0) v)) {t u : Flag n} (ht : R t)
    (h : flagInclusion σ u (triangleCorner (if c then 0 else 2)) = flagInclusion σ t (triangleCorner (if c then 0 else 2))) :
    R u := by
  have i1 : ∀ v, R (across σ 1 v) ↔ R v := fun v =>
    ⟨fun hv => by have := h1 _ hv; rwa [P70.across_involutive] at this, h1 v⟩
  have i2 : ∀ v, R (across σ (if c then 2 else 0) v) ↔ R v := fun v =>
    ⟨fun hv => by have := h2 _ hv; rwa [P70.across_involutive] at this, h2 v⟩
  have hl := (P266.corner_eq_iff σ (u, if c then 0 else 2) (t, if c then 0 else 2)).1 h
  obtain ⟨d, b⟩ := u
  obtain ⟨d', b'⟩ := t
  cases c
  · simp only [Bool.false_eq_true, ite_false] at hl i2
    have h3 : (vertexGraph (faceRotation σ)).Reachable (if b then edgeFlip n d else d) (if b' then edgeFlip n d' else d') := by
      simpa [P266.label] using hl
    have red : ∀ (d : Dart n) (b : Bool), R (if b then edgeFlip n d else d, false) ↔ R (d, b) := by
      intro d b
      cases b
      · rfl
      · have := i2 (d, true)
        rwa [P70.across_zero] at this
    have st : ∀ a, R (faceRotation σ a, false) = R (a, false) := by
      intro a
      have e1 := i1 (edgeFlip n a, true)
      have e2 := i2 (a, false)
      rw [P70.across_one] at e1
      rw [P70.across_zero] at e2
      exact propext (e1.trans e2)
    have h4 := P70.reachable_invariant _ (fun d => R (d, false)) (by
      rintro a a' ⟨-, rfl | rfl⟩
      · exact (st a).symm
      · exact st a') h3
    exact (red d b).1 (h4 ▸ (red d' b').2 ht)
  · simp only [ite_true] at hl i2
    have h3 : (vertexGraph σ).Reachable d d' := by simpa [P266.label] using hl
    have red : ∀ (d : Dart n) (b : Bool), R (d, false) ↔ R (d, b) := by
      intro d b
      cases b
      · rfl
      · have := i2 (d, true)
        rwa [P70.across_two] at this
    have st : ∀ a, R (σ a, false) = R (a, false) := by
      intro a
      have e1 := i1 (a, false)
      rw [P70.across_one] at e1
      exact propext ((red (σ a) true).trans e1)
    have h4 := P70.reachable_invariant _ (fun d => R (d, false)) (by
      rintro a a' ⟨-, rfl | rfl⟩
      · exact (st a).symm
      · exact st a') h3
    exact (red d b).1 (h4 ▸ (red d' b').2 ht)

theorem all_true {w : List Bool} (h : ct w false w.length = 0) (i : Fin w.length) : w[i] = true := by
  unfold ct at h
  rw [List.take_length, List.length_eq_zero_iff, List.filter_eq_nil_iff] at h
  have := h w[i] (List.getElem_mem _)
  cases hw : w[i] <;> simp_all

theorem face_point_direction {k : ℕ} {x : FiniteSample k}
    {z : PeelState (ST1.representative x.1.1)} (hz : Located z.disk) (hv : z.Valid)
    {s : F14.Side} {runs : List ℕ} {C R : EmbeddedDisk (ST1.representative x.1.1)}
    (hR : Placed R) (hp : C.filling.1 = 0) (h : EmbeddedFace x z s runs C R) :
    s = if physicalDirection x C.outerFlag then .right else .left := by
  obtain ⟨hk, hsum, hper, e, hm, hCd, hRd, hb, hrb, i, u, hu, hs, hpt⟩ := h
  have ho : C.outerFlag = C.anchor := by
    have : boundaryDart C.filling.2 0 = none := by
      cases hd : boundaryDart C.filling.2 0 with
      | none => rfl
      | some a => exact absurd (pos_of_dart a) (by omega)
    simp [EmbeddedDisk.outerFlag, this]
  have hw : ∀ j : Fin (runWord s runs).length, (runWord s runs)[j] = true :=
    all_true ((run_false s runs).trans (hsum.trans hp))
  have H := run_RW C.filling.2 R.filling.2 s hk hsum.symm (by
    have hq := valid_perimeter hv
    dsimp [SlotFrame.lengths, SideLengths.perimeter] at hq
    omega)
  -- colour of the bases
  have hroot : P70.sideColor _ (z.disk.dart (e (.inl (.inr false)))) = z.disk.blue := by
    have h1 := valid_active hv
    obtain ⟨j, hj, d, hd, hd'⟩ := (boundary_mem _).1 h1
    have h2 : e (.inl (.inr false)) = d := hv.1 (sideNumber_injective (hm.2.2.2.trans hd'.symm))
    rw [h2]
    exact hz.rim d ⟨j, hd⟩
  have hroot' : P70.sideColor _ (z.disk.dart (e (.inl (.inr true)))) = z.disk.blue := by
    have h1 := hz.toPlaced.uncrossed (a := e (.inl (.inr false))) (by
      rw [← hm.2.2.1]; exact fun h => h)
    rw [← hm.1] at h1
    exact h1.trans hroot
  have hbase : ∀ j : Fin (runWord s runs).length, ∃ b, faceBase C.filling.2 R.filling.2 (runWord s runs) j = some b ∧
      P70.sideColor _ (z.disk.dart (e b)) = z.disk.blue := by
    intro j
    rw [ring_base_true (hw j)]
    split_ifs with h0
    · exact ⟨_, rfl, hroot'⟩
    · have h1 : ct (runWord s runs) true j.val ≤ runs.length := by
        rw [← run_true s runs]; exact ct_mono _ _ j.isLt.le
      have h2 := valid_perimeter hv
      dsimp [SlotFrame.lengths, SideLengths.perimeter] at h2
      obtain ⟨a, ha⟩ := bd_exists R.filling.2 (by omega) (ct (runWord s runs) true j.val - 1)
      refine ⟨_, by rw [ha]; rfl, ?_⟩
      change P70.sideColor _ (z.disk.dart (e (.inl (.inl (.inr a))))) = _
      rw [← hRd, hR.rim a ⟨_, ha⟩, hrb]
  let RF : ST1.Flag (ST4.size k) → Prop := fun v => ∃ y, z.disk.dart (e (.inr y)) = .inl v
  have hc : ∀ y, ∃ v, z.disk.dart (e (.inr y)) = .inl v := fun y => (hz.cross _).1 ((hm.2.2.1 _).1 trivial)
  have hturn : ∀ j : Fin (runWord s runs).length, ∃ v, z.disk.dart (e (.inr (j, true))) = .inl v ∧
      z.disk.dart (e (.inr (j, false))) = .inl (seam (ST1.representative x.1.1) v) ∧
      decide (Occ (ST1.representative x.1.1) v) = z.disk.blue := by
    intro j
    obtain ⟨v, hv1⟩ := hc (j, true)
    obtain ⟨v', hv2⟩ := hc (j, false)
    obtain ⟨b, hb1, hb2⟩ := hbase j
    have n1 := hz.next (e (.inr (j, true))) (fun h => h.uncrossed ((hm.2.2.1 _).1 (show faceCrossed _ _ (.inr _) from trivial)))
    have n2 := hz.next (e (.inr (j, false))) (fun h => h.uncrossed ((hm.2.2.1 _).1 (show faceCrossed _ _ (.inr _) from trivial)))
    rw [← hm.2.1] at n1 n2
    have f1 : faceNext C.filling.2 R.filling.2 (runWord s runs) (.inr (j, true)) = .inr (j, false) := by
      simp only [faceNext, hw j]; rfl
    have f2 : faceNext C.filling.2 R.filling.2 (runWord s runs) (.inr (j, false)) = b := by
      simp only [faceNext, hw j, hb1]; rfl
    rw [f1, hv1, hv2] at n1
    rw [f2, hv2] at n2
    rcases next_cases (ST1.representative x.1.1) v with ⟨c1, c2⟩ | ⟨c1, -⟩
    · obtain rfl := Sum.inl.inj (n1.trans c1)
      refine ⟨v, hv1, hv2, ?_⟩
      rw [← base_color, ← c2, ← n2]
      exact hb2
    · rw [c1] at n1; cases n1
  have r1 : ∀ v, RF v → RF (across (ST1.representative x.1.1).1.val 1 v) := by
    rintro v ⟨y, hy⟩
    refine ⟨?_, ?_⟩
    · exact match y with | (i, false) => (cyclicPrev i, true) | (i, true) => (cyclicNext i, false)
    · have h1 := hz.flip (e (.inr y))
      rw [← hm.1, hy] at h1
      obtain ⟨j, _ | _⟩ := y <;> exact h1
  have r2 : ∀ v, RF v → RF (seam (ST1.representative x.1.1) v) ∧ decide (Occ (ST1.representative x.1.1) v) = z.disk.blue := by
    rintro v ⟨⟨j, b⟩, hy⟩
    obtain ⟨v', h1, h2, h3⟩ := hturn j
    cases b
    · obtain rfl := Sum.inl.inj (hy.symm.trans h2)
      refine ⟨⟨(j, true), by rw [P70.seam_involutive]; exact h1⟩, ?_⟩
      rw [← h3]
      simp only [Occ, P70.seam_edge]
    · obtain rfl := Sum.inl.inj (hy.symm.trans h1)
      exact ⟨⟨_, h2⟩, h3⟩
  have r3 : ∀ v, RF v → RF (across (ST1.representative x.1.1).1.val (if C.blue then 2 else 0) v) := by
    intro v hv
    obtain ⟨h1, h2⟩ := r2 v hv
    unfold seam at h1
    rw [hb]
    cases hbl : z.disk.blue
    · have : v.1.1 ∉ (ST1.representative x.1.1).2 := by simpa [hbl, Occ] using h2
      simpa [this] using h1
    · have : v.1.1 ∈ (ST1.representative x.1.1).2 := by simpa [hbl, Occ] using h2
      simpa [this] using h1
  have hq := hpt hp
  unfold EmbeddedDisk.point at hq
  obtain ⟨⟨j, b⟩, hy⟩ := corner_closed (ST1.representative x.1.1).1.val RF C.blue r1 r3 ⟨_, hu⟩ hq
  have he := face_ring_keys hz hm i ((runWord s runs)[i]) j b
  rw [hu, hy] at he
  change physicalLoopKey _ u = physicalLoopKey _ C.anchor at he
  rw [ho]
  unfold physicalDirection at hs ⊢
  rw [he] at hs
  exact hs

end CriticalFK.P1589
