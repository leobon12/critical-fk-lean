import CriticalFK.P490Cap
import CriticalFK.P490Track
import CriticalFK.S48DefsLevel

/-! P490: from any point of the closed side to the frontier, inside of a few flags. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P490
open ST1 S03 I01 S48 P84

variable {D : S08.Filling} {J : JoinedDisk D.1 D.2}

theorem cap_rank {k : ℕ} (i : Fin (k+0)) : wordRank (capWord k) i true = i.val := by
  have key : ∀ m ≤ k + 0, P160.cnt (capWord k) m true = m := by
    intro m
    induction m with
    | zero => intro _; exact P160.cnt_zero _ _
    | succ m ih =>
      intro hm
      have h1 := P160.cnt_succ (capWord k) ⟨m, hm⟩ true
      rw [ite_eq_left (show (capWord k).val ⟨m, hm⟩ = true from rfl)] at h1
      rw [h1]
      exact congrArg (· + 1) (ih (by omega))
  exact key i.val i.isLt.le

theorem cap_base {k : ℕ} (A : Disk k) (i : Fin (k+0)) :
    ringBase (capWord k) A pointDisk i = (boundaryDart A i.val).map (Sum.inl ∘ Sum.inl) := by
  unfold ringBase
  rw [ite_eq_left (show (capWord k).val i = true from rfl), cap_rank]

theorem darts_next (h : J.Exact) {x : TutteSide (mp J)} {d : DiskDart D.2} (hx : J.darts x = .inl (.inl d)) :
    (∃ i, boundaryDart D.2 i.val = some d ∧ J.darts (tutteNext (mp J) x) = .inr (i, true)) ∨
      (¬ Slot D.2 d ∧ J.darts (tutteNext (mp J) x) = .inl (.inl (diskNext D.2 d))) := by
  rw [h.2.2.1, hx]
  by_cases H : ∃ i, ringBase (capWord D.1) D.2 pointDisk i = some (.inl (.inl d))
  · left
    refine ⟨H.choose, ?_, by simp only [ringNext]; rw [dite_eq_left H]; rfl⟩
    have h1 := H.choose_spec
    rw [cap_base] at h1
    obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.1 h1
    rw [ha]; exact congrArg some (Sum.inl.inj (Sum.inl.inj he))
  · right
    refine ⟨fun h1 => H ?_, by simp only [ringNext]; rw [dite_eq_right H]⟩
    obtain ⟨m, hm, h1⟩ := h1.lt
    exact ⟨⟨m, hm⟩, by rw [cap_base, h1]; rfl⟩

theorem ring_base (h : J.Exact) {x : TutteSide (mp J)} {i : Fin (D.1+0)} (hx : J.darts x = .inr (i, false)) :
    ∃ d, boundaryDart D.2 i.val = some d ∧ J.darts (tutteNext (mp J) x) = .inl (.inl d) := by
  obtain ⟨d, hd⟩ := bd_exists D.2 (by have := i.isLt; omega) i.val
  refine ⟨d, hd, ?_⟩
  rw [h.2.2.1, hx]
  simp only [ringNext]
  rw [ite_eq_right (show ¬ false = (capWord D.1).val i from Bool.false_ne_true), cap_base, hd]; rfl

theorem origin_eq {x : TutteSide (mp J)} {d : DiskDart D.2} (hx : J.darts x = .inl (.inl d)) :
    origin J d = sideOrigin (mp J) x := by
  unfold origin; rw [← hx, Equiv.symm_apply_apply]

/-- The initial vertex of a ring link `(i, true)` is the one of the boundary dart `i + 1`. -/
theorem link_origin (h : J.Exact) {x : TutteSide (mp J)} {i : Fin (D.1+0)} (hx : J.darts x = .inr (i, true)) :
    ∃ d, boundaryDart D.2 (i.val + 1) = some d ∧ origin J d = sideOrigin (mp J) x := by
  have h1 : J.darts (tutteFlip (mp J) x) = .inr (cyclicNext i, false) := by rw [h.2.1, hx]; rfl
  obtain ⟨d, h2, h3⟩ := ring_base h h1
  refine ⟨d, ?_, by rw [origin_eq h3, origin_turn]⟩
  rw [← h2, ← P160.boundary_mod]; rfl

/-- The initial vertex is kept by the turns in `D`. -/
theorem origin_Turn (h : J.Exact) : Turn D (origin J) := by
  intro a
  obtain ⟨x, hx⟩ := J.darts.surjective (.inl (.inl a))
  have hy : J.darts (tutteFlip (mp J) x) = .inl (.inl (diskFlip D.2 a)) := by rw [h.2.1, hx]; rfl
  rw [origin_eq hx, ← origin_turn (mp J) x]
  rcases darts_next h hy with ⟨i, h1, h2⟩ | ⟨-, h2⟩
  · obtain ⟨d, h3, h4⟩ := link_origin h h2
    rw [← h4]
    have := (bd_next D.2 h1).symm.trans h3
    rw [Option.some.inj this]
  · exact origin_eq h2

theorem darts_inl {d : DiskDart D.2} (hd : diskCrossed D.2 d) (h : J.Exact) : ∃ t, J.darts (.inl t) = .inl (.inl d) := by
  obtain ⟨t, ht⟩ := (h.2.2.2.1 (J.darts.symm (.inl (.inl d)))).2 (by rw [Equiv.apply_symm_apply]; exact hd)
  exact ⟨t, by rw [← ht, Equiv.apply_symm_apply]⟩

/-- A flag of no piece. -/
def Free (J : JoinedDisk D.1 D.2) (l : List (Piece D)) (t : Flag (ST4.size J.index)) : Prop :=
  ∀ (i : ℕ) (P : Piece D), l[i]? = some P → ∀ a, J.darts (.inl t) ≠ .inl (.inl (P.dart a))

variable {l : List (Piece D)}

theorem Ring.free {t : Flag (ST4.size J.index)} (ht : Ring J t) : Free J l t := by
  obtain ⟨y, hy⟩ := ht
  intro i P _ a h; rw [hy] at h; cases h

theorem loose_free {t : Flag (ST4.size J.index)} {d : DiskDart D.2} (ht : J.darts (.inl t) = .inl (.inl d))
    (hd : Loose l d) : Free J l t := by
  intro i P hP a h
  rw [ht] at h; exact hd i P hP a (Sum.inl.inj (Sum.inl.inj h))

theorem Free.loose {t : Flag (ST4.size J.index)} {d : DiskDart D.2} (ht : J.darts (.inl t) = .inl (.inl d))
    (h : Free J l t) : Loose l d := fun i P hP a e => h i P hP a (by rw [ht, e])

/-- The part of a flag in the closed side. -/
def fl (J : JoinedDisk D.1 D.2) (t : Flag (ST4.size J.index)) : Set (Cap J) := range (spot J t) ∩ capSide J

theorem not_ring {t : Flag (ST4.size J.index)} {d : DiskDart D.2} (ht : J.darts (.inl t) = .inl (.inl d)) : ¬ Ring J t := by
  rintro ⟨y, hy⟩; rw [hy] at ht; cases ht

theorem spot_side (h : J.Exact) {t : Flag (ST4.size J.index)} {d : DiskDart D.2} (ht : J.darts (.inl t) = .inl (.inl d))
    (p : Triangle) : spot J t p ∈ capSide J := (mem_capSide h t p).2 fun h1 => (not_ring ht h1).elim

/-- A point of a flag of `D` is joined to both ends of the dart. -/
theorem flag_joined (h : J.Exact) {t : Flag (ST4.size J.index)} {d : DiskDart D.2} (ht : J.darts (.inl t) = .inl (.inl d))
    (p : Triangle) : JoinedIn (fl J t) (spot J t p) (origin J d) ∧ JoinedIn (fl J t) (spot J t p) (origin J (diskFlip D.2 d)) := by
  have h1 : J.darts (tutteFlip (mp J) (.inl t)) = .inl (.inl (diskFlip D.2 d)) := by rw [h.2.1, ht]; rfl
  rw [origin_eq ht, origin_eq h1, flip_origin]
  exact ⟨pt_joined (mp J) fun r _ => ⟨⟨r, rfl⟩, spot_side h ht r⟩, pt_joined (mp J) fun r _ => ⟨⟨r, rfl⟩, spot_side h ht r⟩⟩

/-- The two ends of a crossed dart are joined in its flag. -/
theorem link_joined (h : J.Exact) {t : Flag (ST4.size J.index)} {d : DiskDart D.2} (ht : J.darts (.inl t) = .inl (.inl d)) :
    JoinedIn (fl J t) (origin J d) (origin J (diskFlip D.2 d)) :=
  (flag_joined h ht (triangleCorner 0)).1.symm.trans (flag_joined h ht (triangleCorner 0)).2

/-- The two ends of an uncrossed dart next to free flags. -/
theorem base_free (h : J.Exact) {d : DiskDart D.2} (hu : ¬ diskCrossed D.2 d) (hd : Slot D.2 d ∨ RingBase (Loose l) d) :
    ∃ t, Free J l t ∧ Free J l (seam (mp J) t) ∧ (fl J t ∩ fl J (seam (mp J) t)).Nonempty ∧
      JoinedIn (fl J t ∪ fl J (seam (mp J) t)) (origin J d) (origin J (diskFlip D.2 d)) := by
  obtain ⟨x, hx⟩ := J.darts.surjective (.inl (.inl d))
  rcases x with t | q
  · have := (h.2.2.2.1 (.inl t)).1 ⟨t, rfl⟩
    rw [hx] at this; exact (hu this).elim
  have h0 : J.darts (tutteFlip (mp J) (.inr q)) = .inl (.inl (diskFlip D.2 d)) := by rw [h.2.1, hx]; rfl
  rw [origin_eq hx, origin_eq h0]
  have hfree : Free J l (triangleFlag (mp J) q) ∧ Free J l (seam (mp J) (triangleFlag (mp J) q)) := by
    rcases darts_next h hx with ⟨i, -, h2⟩ | ⟨h1, h2⟩
    · have h3 : Ring J (triangleFlag (mp J) q) := ⟨_, h2⟩
      exact ⟨h3.free, ((ring_seam_iff h _).2 h3).free⟩
    · obtain ⟨-, h3, h4, h5, -, -⟩ := hd.resolve_left h1
      refine ⟨loose_free h2 h3, ?_⟩
      have h6 : tutteNext (mp J) (.inl (triangleFlag (mp J) q)) = .inl (seam (mp J) (triangleFlag (mp J) q)) :=
        ite_eq_left (P70.triangleFlag_first (mp J) q)
      rcases darts_next h h2 with ⟨i, h7, -⟩ | ⟨-, h7⟩
      · exact (Slot.uncrossed ⟨_, h7⟩ h5).elim
      · exact loose_free ((congrArg J.darts h6).symm.trans h7) h4
  generalize hT : triangleFlag (mp J) q = t at hfree
  have hr : ∀ r : Triangle, (Occ' (mp J) t → r.val.2 = 0) → pt (mp J) t r ∈ fl J t ∧
      pt (mp J) (seam (mp J) t) r ∈ fl J (seam (mp J) t) := by
    intro r hr
    have h1 : Ring J t → r.val.2 ≤ 1/3 := fun h1 => by rw [hr (ring_occ h h1)]; norm_num
    exact ⟨⟨⟨r, rfl⟩, (mem_capSide h _ _).2 h1⟩, ⟨r, rfl⟩, (mem_capSide h _ _).2 fun h2 => h1 ((ring_seam_iff h _).1 h2)⟩
  refine ⟨t, hfree.1, hfree.2, ⟨pt (mp J) t (triangleCorner 1), ?_⟩, base_joined (mp J) q ?_⟩
  · have h1 := hr (triangleCorner 1) (fun _ => by simp [triangleCorner])
    refine ⟨h1.1, ?_⟩
    have hm : pt (mp J) (seam (mp J) t) (triangleCorner 1) = pt (mp J) t (triangleCorner 1) := by
      unfold seam; split_ifs <;> exact corner_eq (mp J) t (by decide)
    rw [← hm]; exact h1.2
  · rw [hT]; exact fun r h1 => ⟨.inl (hr r h1).1, .inr (hr r h1).2⟩

/-- A point of a free flag is joined to the origin of a loose dart or of a boundary dart. -/
theorem free_joined (h : J.Exact) {t : Flag (ST4.size J.index)} (ht : Free J l t) {p : Triangle}
    (hp : spot J t p ∈ capSide J) : ∃ d, (Slot D.2 d ∨ (Loose l d ∧ diskCrossed D.2 d)) ∧
      JoinedIn (fl J t) (spot J t p) (origin J d) := by
  rcases flag_cases t h with h1 | ⟨d, h1, h2⟩
  · have h2 : JoinedIn (fl J t) (spot J t p) (spot J t (triangleCorner 0)) :=
      pt_joined (mp J) fun r hr => ⟨⟨r, rfl⟩, (mem_capSide h _ _).2 fun h3 =>
        seg_snd hr ((mem_capSide h t p).1 hp h3) (by simp only [triangleCorner, ite_true]; norm_num)⟩
    have h3 := first_iff (mp J) t
    have h4 := ring_occ h h1
    obtain ⟨⟨i, _ | _⟩, h1⟩ := h1
    · have h5 : ¬ P70.firstFlag (mp J) t := by
        have := (ring_seam h (ring_seam' h h1)).1
        rwa [P70.firstFlag_seam] at this
      obtain ⟨d, h6, h7⟩ := ring_base h h1
      refine ⟨d, .inl ⟨_, h6⟩, ?_⟩
      have h8 : t.2 = true := by
        cases hb : t.2
        · exact (h5 (h3.2 (iff_of_true hb h4))).elim
        · rfl
      rw [origin_eq h7, origin_end, flip_origin, h8]; exact h2
    · have h5 := (ring_seam h h1).1
      obtain ⟨d, h6, h7⟩ := link_origin h h1
      refine ⟨d, .inl ⟨_, h6⟩, ?_⟩
      rw [h7, origin_inl, (h3.1 h5).2 h4]; exact h2
  · exact ⟨d, .inr ⟨ht.loose h1, h2⟩, (flag_joined h h1 p).1⟩

/-- The cells of a piece. -/
def cells (J : JoinedDisk D.1 D.2) (P : Piece D) : Set (Cap J) := ⋃ a, dartCell J (P.dart a)

theorem cell_crossed {t : Flag (ST4.size J.index)} {d : DiskDart D.2} (ht : J.darts (.inl t) = .inl (.inl d)) :
    dartCell J d = range (spot J t) := by
  have : J.darts.symm (.inl (.inl d)) = .inl t := by rw [← ht, Equiv.symm_apply_apply]
  unfold dartCell; rw [this]

theorem origin_cell (h : J.Exact) (d : DiskDart D.2) : origin J d ∈ dartCell J d := by
  by_cases hd : diskCrossed D.2 d
  · obtain ⟨t, ht⟩ := darts_inl hd h
    rw [cell_crossed ht, origin_eq ht]; exact ⟨_, rfl⟩
  · unfold dartCell origin
    rcases h1 : J.darts.symm (.inl (.inl d)) with t | q
    · exact ⟨_, rfl⟩
    · rfl

/-- Inside of the cells of one piece every initial vertex is joined to an end of a boundary dart. -/
theorem piece_walk (h : J.Exact) {P : Piece D} (hP : Sub D P) (a : DiskDart P.filling.2) :
    ∃ y, (∃ b, Slot P.filling.2 b ∧ (y = origin J (P.dart b) ∨ y = origin J (diskFlip D.2 (P.dart b)))) ∧
      JoinedIn (cells J P) (origin J (P.dart a)) y := by
  have hA : ∀ a, origin J (P.dart a) ∈ cells J P := fun a => mem_iUnion.2 ⟨a, origin_cell h _⟩
  have hturn := (origin_Turn h).next
  -- both ends of a crossed dart are joined in the cells
  have hcr : ∀ a, diskCrossed P.filling.2 a →
      JoinedIn (cells J P) (origin J (P.dart a)) (origin J (diskFlip D.2 (P.dart a))) := by
    intro a ha
    obtain ⟨t, ht⟩ := darts_inl ((hP.cross a).1 ha) h
    refine (link_joined h ht).mono ?_
    rintro x ⟨hx, -⟩
    exact mem_iUnion.2 ⟨a, by rw [cell_crossed ht]; exact hx⟩
  -- and those of an uncrossed dart of the inside
  have hun : ∀ a, ¬ Slot P.filling.2 a →
      JoinedIn (cells J P) (origin J (P.dart a)) (origin J (diskFlip D.2 (P.dart a))) := by
    intro a ha
    by_cases hc : diskCrossed P.filling.2 a
    · exact hcr a hc
    obtain ⟨h1, h2⟩ := triangle ha
    obtain ⟨-, h3, h4⟩ := (h2.resolve_left fun h => hc h.1).resolve_left fun h => hc h.1
    have e1 := hP.next a ha
    have e2 := hP.next _ fun h => h.uncrossed h3
    have e3 := hP.next _ fun h => h.uncrossed h4
    have k1 := hcr _ h3
    have k2 := hcr _ h4
    rw [← hturn, ← e2.1] at k1
    rw [← hturn, ← e3.1, h1] at k2
    rw [← hturn, ← e1.1]
    exact (k1.trans k2).symm
  refine connected P.filling.2 (S := fun a => ∃ y, (∃ b, Slot P.filling.2 b ∧ (y = origin J (P.dart b) ∨
      y = origin J (diskFlip D.2 (P.dart b)))) ∧ JoinedIn (cells J P) (origin J (P.dart a)) y) ?_ ?_ ?_ a
  · exact fun a ha => ⟨_, ⟨a, ⟨0, ha⟩, .inl rfl⟩, JoinedIn.refl (hA a)⟩
  · rintro a ⟨y, hy, hj⟩
    by_cases ha : Slot P.filling.2 a
    · exact ⟨_, ⟨_, ha.next, .inl rfl⟩, JoinedIn.refl (hA _)⟩
    · refine ⟨y, hy, ?_⟩
      rw [(hP.next a ha).1, hturn]
      exact (hun a ha).symm.trans hj
  · rintro a ⟨y, hy, hj⟩
    by_cases ha : Slot P.filling.2 a
    · exact ⟨_, ⟨a, ha, .inr rfl⟩, by rw [hP.flip]; exact JoinedIn.refl (by rw [← hP.flip]; exact hA _)⟩
    · refine ⟨y, hy, ?_⟩
      rw [hP.flip]; exact (hun a ha).symm.trans hj

end CriticalFK.P490
