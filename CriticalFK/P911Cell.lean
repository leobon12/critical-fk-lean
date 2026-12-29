import CriticalFK.P911Data

/-! P911: from the cells of the darts to the whole cell of an embedded disk, with the edges on its rim. -/
noncomputable section
open Set Metric
open scoped Classical
namespace CriticalFK.P911
open S48 I01 S03 P70

variable {E : S08.Filling} {F : Frame E}

theorem cell_closed (hcap : S48.CapSphere) (C : EmbeddedDisk (ST1.representative F.cap.sample.1)) (hp : 0 < C.filling.1)
    {g : DiskDart C.filling.2 → DiskDart E.2} (hg : P491.DiskEmbedding C.filling E g)
    (hd : ∀ b, F.cap.interior.dart (g b) = C.dart b) {z : Cap F.cap} (hz : z ∈ C.cell) : F.place z ∈ closedDisc := by
  rcases cell_cases F.exact C hp hg hd hz with ⟨b, hb⟩ | ⟨b, q, -, hq, hb⟩
  · exact P492.frame_dart_closed hcap F _ ⟨z, hb, rfl⟩
  · exact (P492.frame_side hcap F z).2 (trace_side hcap (P492.frame_perimeter_pos F) F.exact hq hb)

theorem corner_trace {n : ℕ+} (M : ST1.Decorated n) (q : TutteTriangle M) :
    P490.pt M (triangleFlag M q) (ST1.triangleCorner 1) ∈ tutteSideTrace M (.inr q) := by
  refine .inl ⟨_, ?_, rfl⟩
  change ST1.barycentric (ST1.triangleCorner 1) (if (triangleFlag M q).1.1 ∈ M.2 then 2 else 0) = 0
  rw [P490.bary_corner]
  split_ifs <;> first | rfl | (exfalso; simp_all)

theorem corner_seam {n : ℕ+} (M : ST1.Decorated n) (t : ST1.Flag n) :
    P490.pt M (seam M t) (ST1.triangleCorner 1) = P490.pt M t (ST1.triangleCorner 1) := by
  unfold seam
  split_ifs
  · exact P490.corner_eq M t (by decide)
  · exact P490.corner_eq M t (by decide)

/-- **The whole cell.** -/
theorem whole_cell (hcap : S48.CapSphere) (C : EmbeddedDisk (ST1.representative F.cap.sample.1)) (hp : 0 < C.filling.1)
    {g : DiskDart C.filling.2 → DiskDart E.2} (hd : ∀ b, F.cap.interior.dart (g b) = C.dart b) {ε : ℝ} (hε : 0 < ε)
    {view : ℂ → ℂ} {deep : Prop} (S : Sits ε F g view deep) (hdeep : deep) {z : Cap F.cap} (hz : z ∈ C.cell) :
    ∃ v ∈ closedBall (0:ℂ) 1, dist (F.place z) (OnePoint.some (view v)) < 3 * ε := by
  rcases cell_cases F.exact C hp S.emb hd hz with ⟨b, hb⟩ | ⟨b, q, hs, hq, hb⟩
  · obtain ⟨v, hv, h⟩ := S.near b _ ⟨z, hb, rfl⟩
    exact ⟨v, hv, h.trans (by linarith)⟩
  · have ho : sideOrigin (ST1.representative F.cap.sample.1) (.inr q) ∈ dartCell F.cap (g b) := by
      unfold dartCell; rw [hq]; exact mem_singleton _
    obtain ⟨v, hv, h⟩ := S.near b _ ⟨_, ho, rfl⟩
    have side := fun {z} (hz : z ∈ tutteSideTrace (ST1.representative F.cap.sample.1) (.inr q)) =>
      (P492.frame_side hcap F z).2 (trace_side hcap (P492.frame_perimeter_pos F) F.exact hq hz)
    have small : ∀ t, triangleOf (ST1.representative F.cap.sample.1) t = q → Small ε F t := fun t ht =>
      S.rim hdeep b hs t (by unfold AtBase; rw [hq, ht])
    have hoc := P492.frame_dart_closed hcap F (g b) ⟨_, ho, rfl⟩
    have ht0 := triangleOf_triangleFlag (ST1.representative F.cap.sample.1) q
    have hts : triangleOf (ST1.representative F.cap.sample.1) (seam _ (triangleFlag _ q)) = q := (triangleOf_seam _ _).trans ht0
    have hm := side (corner_trace (ST1.representative F.cap.sample.1) q)
    have h1 : dist (F.place (P490.pt (ST1.representative F.cap.sample.1) (triangleFlag _ q) (ST1.triangleCorner 1)))
        (F.place (sideOrigin (ST1.representative F.cap.sample.1) (.inr q))) < ε := by
      have h2 := small _ hts (ST1.triangleCorner 1) (ST1.triangleCorner (P490.cr (triangleFlag (ST1.representative F.cap.sample.1) q).2))
      have h3 : spot F.cap (seam (ST1.representative F.cap.sample.1) (triangleFlag _ q)) (ST1.triangleCorner 1) =
        P490.pt (ST1.representative F.cap.sample.1) (triangleFlag _ q) (ST1.triangleCorner 1) := corner_seam _ _
      rw [h3] at h2
      exact h2 hm hoc
    obtain ⟨t, p, ht, rfl, -⟩ := trace_flags _ q hb
    refine ⟨v, hv, ?_⟩
    have h2 : dist (F.place (P490.pt (ST1.representative F.cap.sample.1) t p))
        (F.place (sideOrigin (ST1.representative F.cap.sample.1) (.inr q))) < 2 * ε := by
      rcases (triangleOf_eq_iff _ (triangleFlag _ q) t).1 (ht0.trans ht.symm) with h3 | h3
      · subst h3
        have h4 := small _ ht0 p (ST1.triangleCorner 1) (side hb) hm
        exact (dist_triangle _ _ _).trans_lt ((add_lt_add h4 h1).trans_eq (by ring))
      · subst h3
        exact (small _ hts p _ (side hb) hoc).trans (by linarith)
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add h2 h).trans_eq (by ring))

#print axioms cell_closed
#print axioms whole_cell
end CriticalFK.P911
