import CriticalFK.P1999Defs
import CriticalFK.P659Scene
import CriticalFK.P490Flag

/-! P1999: a relabelling of the darts commutes with everything that is read on the sides of the triangles. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1999
open ST1 S03 I01 P526

variable {n : ℕ+} {p : Equiv.Perm (Dart n)} {M N : Decorated n}

theorem seam_move (h : Carries p M N) (t : Flag n) : moveFlag p (seam M t) = seam N (moveFlag p t) := by
  unfold seam
  rw [← h.across]
  congr 2
  exact if_congr (h.occupied t.1) rfl rfl

theorem other_move (h : Carries p M N) (t : Flag n) :
    moveFlag p (P70.otherSeam M t) = P70.otherSeam N (moveFlag p t) := by
  unfold P70.otherSeam
  rw [← h.across]
  congr 2
  exact if_congr (h.occupied t.1) rfl rfl

theorem first_move (h : Carries p M N) (t : Flag n) : P70.firstFlag N (moveFlag p t) ↔ P70.firstFlag M t := by
  have : (moveFlag p t).1.1 ∈ N.2 ↔ t.1.1 ∈ M.2 := (h.occupied t.1).symm
  unfold P70.firstFlag
  simp only [this]
  rfl

theorem triangleOf_move (h : Carries p M N) (t : Flag n) :
    triangleOf N (moveFlag p (triangleFlag M (triangleOf M t))) = triangleOf N (moveFlag p t) := by
  by_cases ht : P70.firstFlag M t
  · rw [P70.triangleFlag_of_first M t ht]
  · rw [P70.triangleFlag_of_second M t ht, seam_move h, P70.triangleOf_seam]

theorem sideOf_tri (h : Carries p M N) (t : Flag n) :
    sideOf p M N (.inr (triangleOf M t)) = .inr (triangleOf N (moveFlag p t)) := congrArg Sum.inr (triangleOf_move h t)

theorem flag_move (h : Carries p M N) (q : TutteTriangle M) :
    triangleFlag N (triangleOf N (moveFlag p (triangleFlag M q))) = moveFlag p (triangleFlag M q) :=
  P70.triangleFlag_of_first N _ ((first_move h _).2 (P70.triangleFlag_first M q))

theorem tri_iff (h : Carries p M N) (t u : Flag n) :
    triangleOf N (moveFlag p t) = triangleOf N (moveFlag p u) ↔ triangleOf M t = triangleOf M u := by
  have key : ∀ {q : Equiv.Perm (Dart n)} {M N : Decorated n}, Carries q M N → ∀ t u, triangleOf M t = triangleOf M u →
      triangleOf N (moveFlag q t) = triangleOf N (moveFlag q u) := fun h t u htu => by
    rw [← triangleOf_move h t, ← triangleOf_move h u, htu]
  refine ⟨fun hh => ?_, key h t u⟩
  have := key h.symm _ _ hh
  rwa [move_back, move_back] at this

theorem sideOf_back (h : Carries p M N) (a : TutteSide M) : sideOf p.symm N M (sideOf p M N a) = a := by
  cases a with
  | inl t => exact congrArg Sum.inl (move_back t)
  | inr q =>
    change Sum.inr _ = _
    rw [flag_move h, move_back, P70.triangleOf_triangleFlag]

theorem sideOf_forth (h : Carries p M N) (a : TutteSide N) : sideOf p M N (sideOf p.symm N M a) = a := by
  have := sideOf_back h.symm a
  rwa [Equiv.symm_symm] at this

theorem sideOf_injective (h : Carries p M N) : Function.Injective (sideOf p M N) :=
  Function.LeftInverse.injective (sideOf_back h)

theorem sideOf_inl {a : TutteSide M} {u : Flag n} (ha : sideOf p M N a = .inl u) : ∃ t, a = .inl t ∧ u = moveFlag p t := by
  cases a with
  | inl t => exact ⟨t, rfl, (Sum.inl.inj ha).symm⟩
  | inr q => cases ha

theorem next_move (h : Carries p M N) (a : TutteSide M) : sideOf p M N (tutteNext M a) = tutteNext N (sideOf p M N a) := by
  cases a with
  | inl t =>
    by_cases ht : P70.firstFlag M t
    · rw [P70.tutteNext_first M t ht]
      change Sum.inl (moveFlag p (seam M t)) = tutteNext N (.inl (moveFlag p t))
      rw [P70.tutteNext_first N _ ((first_move h t).2 ht), seam_move h]
    · rw [P70.tutteNext_second M t ht, sideOf_tri h]
      change _ = tutteNext N (.inl (moveFlag p t))
      rw [P70.tutteNext_second N _ (by simpa only [first_move h] using ht)]
  | inr q => exact congrArg Sum.inl (flag_move h q).symm

theorem flip_move (h : Carries p M N) (a : TutteSide M) : sideOf p M N (tutteFlip M a) = tutteFlip N (sideOf p M N a) := by
  cases a with
  | inl t => exact congrArg Sum.inl (h.across 1 t)
  | inr q =>
    change sideOf p M N (.inr (triangleOf M (P70.otherSeam M (triangleFlag M q)))) =
      Sum.inr (triangleOf N (P70.otherSeam N (triangleFlag N (triangleOf N (moveFlag p (triangleFlag M q))))))
    rw [sideOf_tri h, other_move h, flag_move h]

/-! ### Points and sets of the sphere -/

theorem origin_move (h : Carries p M N) (a : TutteSide M) : home h (sideOrigin M a) = sideOrigin N (sideOf p M N a) := by
  cases a with
  | inl t => rfl
  | inr q =>
    simp only [sideOrigin, sideOf]
    rw [flag_move h, home_apply, seam_move h]
    rfl

theorem image_flag (h : Carries p M N) (t : Flag n) (A : Set Triangle) :
    home h '' (flagInclusion M.1.val t '' A) = flagInclusion N.1.val (moveFlag p t) '' A := by
  rw [image_image]; rfl

theorem image_range (h : Carries p M N) (t : Flag n) :
    home h '' range (flagInclusion M.1.val t) = range (flagInclusion N.1.val (moveFlag p t)) := by
  rw [← image_univ, image_flag h, image_univ]

theorem trace_move (h : Carries p M N) (a : TutteSide M) :
    home h '' tutteSideTrace M a = tutteSideTrace N (sideOf p M N a) := by
  cases a with
  | inl t => exact image_flag h t _
  | inr q =>
    have h1 : (moveFlag p (triangleFlag M q)).1.1 ∈ N.2 ↔ (triangleFlag M q).1.1 ∈ M.2 := (h.occupied _).symm
    simp only [tutteSideTrace, sideOf]
    rw [flag_move h, image_union, image_flag h, image_flag h, seam_move h]
    simp only [h1]

/-- The home of the flags in a set. -/
theorem image_flags (h : Carries p M N) {F : Set (Flag n)} {G : Set (Flag n)} (hF : ∀ t, moveFlag p t ∈ G ↔ t ∈ F) :
    home h '' (⋃ t ∈ F, range (flagInclusion M.1.val t)) = ⋃ t ∈ G, range (flagInclusion N.1.val t) := by
  rw [image_iUnion₂]
  ext q
  simp only [mem_iUnion, exists_prop, image_range]
  constructor
  · rintro ⟨t, ht, hq⟩; exact ⟨_, (hF t).2 ht, hq⟩
  · rintro ⟨t, ht, hq⟩
    refine ⟨moveFlag p.symm t, (hF _).1 (by rwa [move_forth]), by rwa [move_forth]⟩

/-! ### Disks -/

/-- The relation: b is the side a after relabelling. -/
abbrev Moved (p : Equiv.Perm (Dart n)) (M N : Decorated n) (a : TutteSide M) (b : TutteSide N) : Prop := b = sideOf p M N a

variable {D : EmbeddedDisk M} {E : EmbeddedDisk N}

theorem cast_boundary {F G : S08.Filling} (e : F = G) (i : ℕ) (a : DiskDart F.2) :
    boundaryDart G.2 i = some (P659.castDart e a) ↔ boundaryDart F.2 i = some a := by
  subst e; rfl

theorem cast_surj {F G : S08.Filling} (e : F = G) (b : DiskDart G.2) : ∃ a, P659.castDart e a = b := by
  subst e; exact ⟨b, rfl⟩

theorem flags_move (h : Carries p M N) (hd : P659.DiskRel (Moved p M N) D E) (t : Flag n) :
    moveFlag p t ∈ E.flags ↔ t ∈ D.flags := by
  obtain ⟨e, he⟩ := hd
  constructor
  · rintro ⟨b, hb, u, hu, htu⟩
    obtain ⟨a, rfl⟩ := cast_surj e b
    obtain ⟨u', hu', rfl⟩ := sideOf_inl ((he a).symm.trans hu)
    refine ⟨a, fun i hi => ?_, u', hu', (tri_iff h _ _).1 htu⟩
    have := hb i (by rw [← e]; exact hi)
    rwa [Ne, cast_boundary] at this
  · rintro ⟨a, ha, u, hu, htu⟩
    refine ⟨P659.castDart e a, fun i hi => ?_, moveFlag p u, by rw [he a, hu]; rfl, (tri_iff h _ _).2 htu⟩
    rw [Ne, cast_boundary]
    exact ha i (by rw [e]; exact hi)

theorem skeleton_move (h : Carries p M N) (hd : P659.DiskRel (Moved p M N) D E) :
    home h '' D.edgeSkeleton = E.edgeSkeleton := by
  obtain ⟨e, he⟩ := hd
  unfold EmbeddedDisk.edgeSkeleton
  rw [image_iUnion]
  ext q
  simp only [mem_iUnion, trace_move h]
  constructor
  · rintro ⟨a, ha⟩; exact ⟨_, by rw [he a]; exact ha⟩
  · rintro ⟨b, hb⟩
    obtain ⟨a, rfl⟩ := cast_surj e b
    exact ⟨a, by rw [← he a]; exact hb⟩

theorem cell_move (h : Carries p M N) (hd : P659.DiskRel (Moved p M N) D E)
    (hp : D.filling.1 = 0 → E.point = home h D.point) : home h '' D.cell = E.cell := by
  unfold EmbeddedDisk.cell
  rw [image_union, image_union, skeleton_move h hd, image_flags h (flags_move h hd)]
  congr 1
  have e : D.filling.1 = E.filling.1 := congrArg Sigma.fst hd.choose
  ext q
  constructor
  · rintro ⟨r, ⟨h0, rfl⟩, rfl⟩; exact ⟨e ▸ h0, (hp h0).symm⟩
  · rintro ⟨h0, rfl⟩; exact ⟨_, ⟨e.trans h0, rfl⟩, (hp (e.trans h0)).symm⟩
end CriticalFK.P1999
