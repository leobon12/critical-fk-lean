import CriticalFK.P490Near

/-! P490: paths to the frontier with small image, for one disk with a map `G`. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P490
open ST1 S03 I01 S48 P84 S08

variable {D : Filling} {J : JoinedDisk D.1 D.2} {l : List (Piece D)}

/-- The part of the closed side which is mapped near `z`. -/
def W (J : JoinedDisk D.1 D.2) (G : Cap J → ℂ) (z : ℂ) (r : ℝ) : Set (Cap J) := {v | v ∈ capSide J ∧ dist (G v) z < r}

variable {G : Cap J → ℂ} {z : ℂ} {r ε : ℝ}

theorem W_mono {r r' : ℝ} (h : r ≤ r') : W J G z r ⊆ W J G z r' := fun _ hv => ⟨hv.1, hv.2.trans_le h⟩

/-- Free flags have small images. -/
def FreeSmall (J : JoinedDisk D.1 D.2) (l : List (Piece D)) (G : Cap J → ℂ) (ε : ℝ) : Prop :=
  ∀ t, Free J l t → ∀ u ∈ fl J t, ∀ v ∈ fl J t, dist (G u) (G v) < ε

theorem near_of {A : Set (Cap J)} (hA : A ⊆ capSide J) (hG : ∀ u ∈ A, ∀ v ∈ A, dist (G u) (G v) < ε) {x y : Cap J}
    (h : JoinedIn A x y) (hx : dist (G x) z < r) : JoinedIn (W J G z (r + ε)) x y :=
  h.mono fun v hv => ⟨hA hv, by
    have := hG v hv x h.source_mem
    linarith [dist_triangle (G v) (G x) z]⟩

theorem fl_near (hS : FreeSmall J l G ε) {t : Flag (ST4.size J.index)} (ht : Free J l t) {x y : Cap J}
    (h : JoinedIn (fl J t) x y) (hx : dist (G x) z < r) : JoinedIn (W J G z (r + ε)) x y :=
  near_of (fun _ h => h.2) (hS t ht) h hx

theorem JoinedIn.dist_target {x y : Cap J} (h : JoinedIn (W J G z r) x y) : dist (G y) z < r := h.target_mem.2

/-- The two ends of a boundary dart of a survivor or of a piece. -/
theorem base_near (h : J.Exact) (hS : FreeSmall J l G ε) {d : DiskDart D.2} (hu : ¬ diskCrossed D.2 d)
    (hd : Slot D.2 d ∨ RingBase (Loose l) d) (hz : dist (G (origin J d)) z < r) :
    JoinedIn (W J G z (r + 2 * ε)) (origin J d) (origin J (diskFlip D.2 d)) := by
  obtain ⟨t, h1, h2, ⟨m, hm, hm'⟩, h4⟩ := base_free h hu hd
  refine h4.mono ?_
  have h5 : dist (G m) z < r + ε := by
    rcases h4.source_mem with h5 | h5
    · linarith [hS t h1 m hm _ h5, dist_triangle (G m) (G (origin J d)) z]
    · linarith [hS _ h2 m hm' _ h5, dist_triangle (G m) (G (origin J d)) z]
  rintro v (hv | hv)
  · exact ⟨hv.2, by linarith [hS t h1 v hv m hm, dist_triangle (G v) (G m) z]⟩
  · exact ⟨hv.2, by linarith [hS _ h2 v hv m hm', dist_triangle (G v) (G m) z]⟩

section
variable {b : SideLengths} {w : List F14.Step} {c : ℕ → SideLengths} {E : ℕ → Piece D}
  (hJ : J.Exact) (hT : Track D (wholePiece D) b w l c E) (hS : FreeSmall J l G ε)

/-- `x` is a frontier vertex. -/
abbrev Fr (J : JoinedDisk D.1 D.2) (w : List F14.Step) (c : ℕ → SideLengths) (E : ℕ → Piece D) (i : ℕ)
    (o : F14.Occurrence) (x : Cap J) : Prop := Front (origin J) w c E i o x

include hJ hT

theorem whole_turn : Turn (wholePiece D).filling (origin J ∘ (wholePiece D).dart) := origin_Turn hJ

theorem slot_front {d : DiskDart D.2} (hd : Slot D.2 d) : (∃ o, Fr J w c E 0 o (origin J d)) ∧
    ∃ o, Fr J w c E 0 o (origin J (diskFlip D.2 d)) := by
  have key : ∀ d, Slot D.2 d → ∃ o, Fr J w c E 0 o (origin J d) := by
    intro d hd
    have h1 : ∀ T : Piece D, T = wholePiece D → ∃ a, Slot T.filling.2 a ∧ T.dart a = d := by rintro T rfl; exact ⟨d, hd, rfl⟩
    obtain ⟨a, h2, rfl⟩ := h1 _ hT.start
    exact hT.front_slot (zero_le) h2
  refine ⟨key d hd, ?_⟩
  rw [← (origin_Turn hJ).next]; exact key _ hd.next

include hS

theorem loose_front {d : DiskDart D.2} (hd : Loose l d) (hc : diskCrossed D.2 d) (hε : 0 < ε) :
    (dist (G (origin J d)) z < r → ∃ i o v, Fr J w c E i o v ∧ JoinedIn (W J G z (r + ε)) (origin J d) v) ∧
    (dist (G (origin J (diskFlip D.2 d))) z < r →
      ∃ i o v, Fr J w c E i o v ∧ JoinedIn (W J G z (r + ε)) (origin J (diskFlip D.2 d)) v) := by
  obtain ⟨t, ht⟩ := darts_inl hc hJ
  have hf := loose_free (l := l) ht hd
  have hj := link_joined hJ ht
  have refl : ∀ x, x ∈ fl J t → dist (G x) z < r → JoinedIn (W J G z (r + ε)) x x := fun x hx h =>
    JoinedIn.refl ⟨hx.2, by linarith⟩
  obtain ⟨i, o, h1⟩ := hT.front_loose (Sub.whole D) (whole_turn hJ hT) hd hc ⟨d, rfl⟩
  constructor <;> intro hz <;> rcases h1 with h1 | h1
  · exact ⟨i, o, _, h1, refl _ hj.source_mem hz⟩
  · exact ⟨i, o, _, h1, fl_near hS hf hj hz⟩
  · exact ⟨i, o, _, h1, fl_near hS hf hj.symm hz⟩
  · exact ⟨i, o, _, h1, refl _ hj.target_mem hz⟩

/-- Ends of ring bases and of boundary darts. -/
theorem end_front {d : DiskDart D.2} (hd : Slot D.2 d ∨ RingBase (Loose l) d) (hε : 0 < ε) {y : Cap J}
    (hy : y = origin J d ∨ y = origin J (diskFlip D.2 d)) (hs : y ∈ capSide J) (hz : dist (G y) z < r) :
    ∃ i o v, Fr J w c E i o v ∧ JoinedIn (W J G z (r + ε)) y v := by
  rcases hd with hd | ⟨h1, h2, h3, h4, h5, h6⟩
  · obtain ⟨⟨o, h1⟩, o', h2⟩ := slot_front hJ hT hd
    have h3 : JoinedIn (W J G z (r + ε)) y y := JoinedIn.refl ⟨hs, by linarith⟩
    rcases hy with rfl | rfl
    · exact ⟨0, o, _, h1, h3⟩
    · exact ⟨0, o', _, h2, h3⟩
  · have hn := (origin_Turn hJ).next
    rcases hy with rfl | rfl
    · have h7 := hn (diskNext D.2 (diskNext D.2 d))
      rw [h6] at h7
      rw [h7] at hz ⊢
      exact (loose_front hJ hT hS h3 h5 hε).2 hz
    · rw [← hn] at hz ⊢
      exact (loose_front hJ hT hS h2 h4 hε).1 hz

/-- A point of a free flag reaches the frontier. -/
theorem free_front {t : Flag (ST4.size J.index)} (ht : Free J l t) (hε : 0 < ε) {p : Triangle}
    (hp : spot J t p ∈ capSide J) (hz : dist (G (spot J t p)) z < r) :
    ∃ i o v, Fr J w c E i o v ∧ JoinedIn (W J G z (r + 2 * ε)) (spot J t p) v := by
  obtain ⟨d, h1, h2⟩ := free_joined hJ ht hp
  have h3 := fl_near hS ht h2 hz
  have h4 := JoinedIn.dist_target h3
  have key : ∃ i o v, Fr J w c E i o v ∧ JoinedIn (W J G z (r + ε + ε)) (origin J d) v := by
    rcases h1 with h1 | ⟨h1, h5⟩
    · exact end_front hJ hT hS (.inl h1) hε (.inl rfl) h3.target_mem.1 h4
    · exact (loose_front hJ hT hS h1 h5 hε).1 h4
  obtain ⟨i, o, v, h5, h6⟩ := key
  exact ⟨i, o, v, h5, (h3.mono (W_mono (by linarith))).trans (h6.mono (W_mono (by linarith)))⟩

/-- An end of a boundary dart of a piece reaches the frontier. -/
theorem slot_piece {i : ℕ} {P : Piece D} (hP : l[i]? = some P) (hε : 0 < ε) {a : DiskDart P.filling.2}
    (ha : Slot P.filling.2 a) {y : Cap J} (hy : y = origin J (P.dart a) ∨ y = origin J (diskFlip D.2 (P.dart a)))
    (hs : y ∈ capSide J) (hz : dist (G y) z < r) : ∃ i o v, Fr J w c E i o v ∧ JoinedIn (W J G z (r + ε)) y v := by
  have h1 := hT.piece (Sub.whole D) (whole_turn hJ hT) hP
  exact end_front hJ hT hS ((hT.slots (Sub.whole D) (whole_turn hJ hT) (fun _ h => h) h1.1).2 P hP a ha) hε hy hs hz

/-- A point of a piece with small cells reaches the frontier. -/
theorem piece_front {i : ℕ} {P : Piece D} (hP : l[i]? = some P) (hε : 0 < ε) (hside : cells J P ⊆ capSide J)
    (hG : ∀ u ∈ cells J P, ∀ v ∈ cells J P, dist (G u) (G v) < ε) {u : Cap J} {a : DiskDart P.filling.2}
    {t : Flag (ST4.size J.index)} (ht : J.darts (.inl t) = .inl (.inl (P.dart a))) {p : Triangle}
    (hu : u = spot J t p) (hz : dist (G u) z < r) :
    ∃ i o v, Fr J w c E i o v ∧ JoinedIn (W J G z (r + 2 * ε)) u v := by
  have h1 := hT.piece (Sub.whole D) (whole_turn hJ hT) hP
  have h2 : JoinedIn (cells J P) u (origin J (P.dart a)) := by
    rw [hu]
    refine (flag_joined hJ ht p).1.mono ?_
    rintro x ⟨hx, -⟩
    exact mem_iUnion.2 ⟨a, by rw [cell_crossed ht]; exact hx⟩
  obtain ⟨y, ⟨b, hb, hy⟩, h3⟩ := piece_walk hJ h1.2 a
  have h4 := near_of hside hG (h2.trans h3) hz
  obtain ⟨i, o, v, h5, h6⟩ := slot_piece hJ hT hS hP hε hb hy h4.target_mem.1 (JoinedIn.dist_target h4)
  exact ⟨i, o, v, h5, (h4.mono (W_mono (by linarith))).trans (h6.mono (W_mono (by linarith)))⟩
end

theorem cells_side (hJ : J.Exact) (P : Piece D) : cells J P ⊆ capSide J := by
  intro x hx
  obtain ⟨a, ha⟩ := mem_iUnion.1 hx
  unfold dartCell at ha
  rcases h1 : J.darts.symm (.inl (.inl (P.dart a))) with t | q
  · rw [h1] at ha
    obtain ⟨p, rfl⟩ := ha
    exact spot_side hJ (by rw [← h1, Equiv.apply_symm_apply]) p
  · rw [h1] at ha
    rw [show x = _ from ha, origin_inr]
    refine (mem_capSide hJ _ _).2 fun h2 => ?_
    have h3 := ring_occ hJ ((ring_seam_iff hJ _).1 h2)
    have h4 := (first_iff _ _).1 (P70.triangleFlag_first (mp J) q)
    rw [h4.2 h3]; simp [triangleCorner]

end CriticalFK.P490
