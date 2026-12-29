import CriticalFK.P491Vertex
import CriticalFK.P491RDisk
import CriticalFK.S48DefsLevel

/-! Initial vertices in the cap are invariant under disk turns. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P491.R
open ST1 S03 I01 S48 P84 P491.Vertex

abbrev mp {p : ℕ} {D : Disk p} (J : JoinedDisk p D) := representative J.sample.1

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

end CriticalFK.P491.R
