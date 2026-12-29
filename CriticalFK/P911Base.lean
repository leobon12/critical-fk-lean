import CriticalFK.P491SameFlags
import CriticalFK.P491Cells
import CriticalFK.P490Flag
import CriticalFK.P492FrameSide
import CriticalFK.P482Near
import CriticalFK.P490Disk
import CriticalFK.P491CapTurn

/-! P911: the two flags at the base of a triangle, and the whole cell of an embedded disk. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P911
open S48 I01 S03 ST1 P491 P70

theorem inner_iff {k : ℕ} {D : Disk k} (a : DiskDart D) : InnerDart D a ↔ ¬ P490.Slot D a := by
  constructor
  · rintro h ⟨m, hm⟩; exact inner_not_boundary h m hm
  · intro h
    obtain ⟨h3, h1 | h1 | h1⟩ := P490.triangle h
    · exact inner_of_crossed h1.1
    · exact inner_of_crossed h1.1
    · have h2 := inner_next (inner_next (inner_of_crossed h1.2.1))
      rwa [h3] at h2

variable {E : S08.Filling} (J : JoinedDisk E.1 E.2)

/-- `t` is one of the two flags of the triangle with the base `γ`. -/
def AtBase (γ : DiskDart E.2) (t : Flag (ST4.size J.index)) : Prop :=
  J.darts.symm (.inl (.inl γ)) = .inr (triangleOf (representative J.sample.1) t)

variable {J}

theorem next_inner (h : J.Exact) {x : TutteSide (representative J.sample.1)} {a : DiskDart E.2} (hx : J.darts x = .inl (.inl a))
    (ha : InnerDart E.2 a) : J.darts (tutteNext (representative J.sample.1) x) = .inl (.inl (diskNext E.2 a)) := by
  rcases P491.R.darts_next h hx with ⟨i, hi, -⟩ | ⟨-, h1⟩
  · exact (inner_not_boundary ha _ hi).elim
  · exact h1

theorem dart_crossed (h : J.Exact) {t : Flag (ST4.size J.index)} {a : DiskDart E.2} (ht : J.darts (.inl t) = .inl (.inl a)) :
    diskCrossed E.2 a := by
  have := (h.2.2.2.1 (.inl t)).1 ⟨t, rfl⟩
  rwa [ht] at this

/-- The base follows a second flag. -/
theorem base_second (h : J.Exact) {t : Flag (ST4.size J.index)} {a γ : DiskDart E.2} (ht : J.darts (.inl t) = .inl (.inl a))
    (h2 : ¬ firstFlag (representative J.sample.1) t) : AtBase J γ t ↔ γ = diskNext E.2 a := by
  have h1 := next_inner h ht (inner_of_crossed (dart_crossed h ht))
  rw [tutteNext_second _ _ h2] at h1
  unfold AtBase
  rw [Equiv.symm_apply_eq, h1]
  simp

theorem atBase_seam {γ : DiskDart E.2} {t : Flag (ST4.size J.index)} :
    AtBase J γ (seam (representative J.sample.1) t) ↔ AtBase J γ t := by
  unfold AtBase; rw [triangleOf_seam]

/-- The base of a triangle inside of a piece, in the piece. -/
theorem sameFlag_base {D : S08.Filling} (P : Piece D) (hP : DiskEmbedding P.filling D P.dart) (F : Frame P.filling) (H : Frame D)
    {t : Flag (ST4.size F.cap.index)} {t' : Flag (ST4.size H.cap.index)} (h : SameFlag H.cap P F.cap t t') {γ : DiskDart D.2}
    (hb : AtBase H.cap γ t') : ∃ a, InnerDart P.filling.2 a ∧ γ = P.dart a ∧ AtBase F.cap a t := by
  have key : ∀ {t t'}, SameFlag H.cap P F.cap t t' → AtBase H.cap γ t' → ¬ firstFlag (representative H.cap.sample.1) t' →
      ∃ a, InnerDart P.filling.2 a ∧ γ = P.dart a ∧ AtBase F.cap a t := by
    intro t t' h hb h2
    have h3 : ¬ firstFlag (representative F.cap.sample.1) t := fun hh => h2 ((sameFlag_first P hP F H h).1 hh)
    obtain ⟨a, ha, ha'⟩ := h
    have hi := inner_of_crossed (dart_crossed F.exact ha)
    exact ⟨diskNext _ a, inner_next hi, by rw [(base_second H.exact ha' h2).1 hb, hP.next a hi], (base_second F.exact ha h3).2 rfl⟩
  by_cases h2 : firstFlag (representative H.cap.sample.1) t'
  · obtain ⟨a, h1, h3, h4⟩ := key (sameFlag_seam P hP F H h) (atBase_seam.2 hb) (fun hh => (firstFlag_seam _ _).1 hh h2)
    exact ⟨a, h1, h3, atBase_seam.1 h4⟩
  · exact key h hb h2

/-- All flags of the triangle of an inner dart of an embedded disk are flags of the disk. -/
theorem triangle_flags (h : J.Exact) {C : S08.Filling} {g : DiskDart C.2 → DiskDart E.2} (hg : DiskEmbedding C E g)
    {a : DiskDart C.2} (ha : InnerDart C.2 a) {t : Flag (ST4.size J.index)}
    (ht : (∃ u, J.darts (.inl u) = .inl (.inl (g a)) ∧ triangleOf (representative J.sample.1) t = triangleOf _ u) ∨
      AtBase J (g a) t) : ∃ a', J.darts (.inl t) = .inl (.inl (g a')) := by
  have base : ∀ {a : DiskDart C.2}, InnerDart C.2 a → AtBase J (g a) t → ∃ a', J.darts (.inl t) = .inl (.inl (g a')) := by
    intro a ha hb
    have h0 : J.darts (.inr (triangleOf (representative J.sample.1) t)) = .inl (.inl (g a)) :=
      ((Equiv.symm_apply_eq J.darts).1 hb).symm
    have h1 := next_inner h h0 (hg.inner ha)
    rw [← hg.next a ha] at h1
    change J.darts (.inl (triangleFlag _ _)) = _ at h1
    by_cases h2 : firstFlag (representative J.sample.1) t
    · rw [triangleFlag_of_first _ _ h2] at h1; exact ⟨_, h1⟩
    · rw [triangleFlag_of_second _ _ h2] at h1
      have h3 := next_inner h h1 (hg.inner (inner_next ha))
      rw [← hg.next _ (inner_next ha), tutteNext_first _ _ ((firstFlag_seam _ _).2 h2), seam_involutive] at h3
      exact ⟨_, h3⟩
  rcases ht with ⟨u, hu, htu⟩ | ht
  · by_cases h2 : firstFlag (representative J.sample.1) u
    · have h1 := next_inner h hu (hg.inner ha)
      rw [tutteNext_first _ _ h2, ← hg.next a ha] at h1
      refine base (inner_next (inner_next ha)) ?_
      have h3 := (base_second (γ := g (diskNext _ (diskNext _ a))) h h1 (fun hh => (firstFlag_seam _ _).1 hh h2)).2 (hg.next _ (inner_next ha))
      unfold AtBase at h3 ⊢
      rw [h3, triangleOf_seam, htu]
    · refine base (inner_next ha) ?_
      have h3 := (base_second (γ := g (diskNext _ a)) h hu h2).2 (hg.next _ ha)
      unfold AtBase at h3 ⊢
      rw [h3, htu]
  · exact base ha ht

/-- The edge of an uncrossed dart lies in the two flags at the base. -/
theorem trace_flags {n : ℕ+} (M : Decorated n) (q : TutteTriangle M) {z} (hz : z ∈ tutteSideTrace M (.inr q)) :
    ∃ t p, triangleOf M t = q ∧ z = flagInclusion M.1.val t p ∧ barycentric p (if t.1.1 ∈ M.2 then 2 else 0) = 0 := by
  rcases hz with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · exact ⟨_, p, triangleOf_triangleFlag M q, rfl, hp⟩
  · refine ⟨_, p, (triangleOf_seam M _).trans (triangleOf_triangleFlag M q), rfl, ?_⟩
    rw [seam_edge]; exact hp

/-- Points of the cell of an embedded disk: points of the cells of its darts, and edges on the rim. -/
theorem cell_cases (h : J.Exact) (C : EmbeddedDisk (representative J.sample.1)) (hp : 0 < C.filling.1)
    {g : DiskDart C.filling.2 → DiskDart E.2} (hg : DiskEmbedding C.filling E g) (hd : ∀ b, J.interior.dart (g b) = C.dart b)
    {z : Cap J} (hz : z ∈ C.cell) : (∃ b, z ∈ dartCell J (g b)) ∨
      ∃ b q, P490.Slot C.filling.2 b ∧ J.darts.symm (.inl (.inl (g b))) = .inr q ∧ z ∈ tutteSideTrace (representative J.sample.1) (.inr q) := by
  have hd' : ∀ b, J.darts (C.dart b) = .inl (.inl (g b)) := fun b => by
    rw [← hd b]; exact Equiv.apply_symm_apply _ _
  rcases hz with (hz | hz) | hz
  · obtain ⟨t, ⟨a, ha, u, hu, hut⟩, p, rfl⟩ := mem_iUnion₂.1 hz
    have hi : InnerDart C.filling.2 a := (inner_iff a).2 fun hs => by
      obtain ⟨m, hm, hb⟩ := hs.lt; exact ha m hm hb
    obtain ⟨a', ha'⟩ := triangle_flags h hg hi (t := t) (.inl ⟨u, by rw [← hu]; exact hd' a, hut.symm⟩)
    exact .inl ⟨a', flag_cell J ha' p⟩
  · obtain ⟨b, hz⟩ := mem_iUnion.1 hz
    cases hb : C.dart b with
    | inl t =>
      rw [hb] at hz
      obtain ⟨p, -, rfl⟩ := hz
      exact .inl ⟨b, flag_cell J (by rw [← hb]; exact hd' b) p⟩
    | inr q =>
      rw [hb] at hz
      have hq : J.darts.symm (.inl (.inl (g b))) = .inr q := by rw [Equiv.symm_apply_eq, ← hb, hd']
      by_cases hs : P490.Slot C.filling.2 b
      · exact .inr ⟨b, q, hs, hq, hz⟩
      · obtain ⟨t, p, ht, rfl, -⟩ := trace_flags _ q hz
        obtain ⟨a', ha'⟩ := triangle_flags h hg ((inner_iff b).2 hs) (t := t) (.inr (by unfold AtBase; rw [hq, ht]))
        exact .inl ⟨a', flag_cell J ha' p⟩
  · exact absurd hz.1 hp.ne'

/-- The edges of the disk lie in the closed side. -/
theorem trace_side (hcap : S48.CapSphere) (hE : 0 < E.1) (h : J.Exact) {γ : DiskDart E.2} {q}
    (hq : J.darts.symm (.inl (.inl γ)) = .inr q) : tutteSideTrace (representative J.sample.1) (.inr q) ⊆ capSide J := by
  intro z hz
  obtain ⟨t, p, ht, rfl, hb⟩ := trace_flags _ q hz
  have hcell := ((hcap E hE).2 J h).2.1
  rcases he : J.darts (.inl t) with (a | a) | ⟨i, b⟩
  · exact hcell a (flag_cell J he p)
  · exact a.elim0
  · have R := P482.ringFlags h hE
    have h1 : t = P482.fl J hE i.val b := P482.fl_eq h hE (by rw [he, P482.idx_coe])
    have h2 : p.val.2 = 0 := by
      rw [ite_eq_left (by rw [h1]; exact R.occ _ _)] at hb
      simpa [barycentric] using hb
    have hτ : p.val.1 ∈ Icc (0:ℝ) 1 := ⟨p.2.1, by have := p.2.2.2; linarith⟩
    have h3 : p = P482.pt p.val.1 0 := by
      apply Subtype.ext
      simp only [P482.pt, P482.cl_eq hτ, P482.cl_eq (show (0:ℝ) ∈ Icc (0:ℝ) 1 by simp)]
      exact Prod.ext (by simp) (by simp [h2])
    obtain ⟨y, hy, hs⟩ := P482.half_point J hE h i.val b hτ
    have h0 : P482.corner J hE 0 ∈ capSide J := by
      obtain ⟨a, ha⟩ := P482.corner_cell E J h hE
      apply hcell a
      rw [ha]; exact mem_singleton _
    rw [h1, h3, hs, ← P482.band_eq J hE h _ hy]
    exact P482.band_side J hE h h0 _ (by simp)

#print axioms cell_cases
#print axioms trace_side
end CriticalFK.P911
