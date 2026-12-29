import CriticalFK.P464KGeo

/-! P464, `Q13_grid`, 25: the points outside the cells of the head and its loops (`G2.cover`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib CriticalFK.P25 CriticalFK.P25.Tr CriticalFK.P201 CriticalFK.P460
open IGBlueprint.Lib.N5_3Fin (shore)
open scoped ENNReal NNReal
namespace CriticalFK.P464

/-- The good final cells of a tree. -/
def Gj (x : X2) (j : J1) : Set ℂ := {z | ¬ Cst j ∧ z ∈ Gd' (kt j.1 j.2) (x.2 j) (ks j.1 j.2)}

/-- The union of the cells with values. -/
def Gu (T : ℝ≥0) (x : X2) : Set ℂ := ⋃ q, ⋃ _ : x ∈ A2 T q ∧ lab q ≠ 0, cel (A2 T) (F2 T) x q

theorem ks_ne (j : J1) : ks j.1 j.2 + ks j.1 j.2 ≠ 0 := by
  have := lm4_pos
  rcases ks_or j with h | h <;> rw [h] <;> intro h' <;> linarith

/-- The good final cells are cells with values. -/
theorem gj_sub {T : ℝ≥0} {x : X2} {j : J1} (hj : x.1 ∈ A1 T j) : F1 T j x.1 '' Gj x j ⊆ Gu T x := by
  rintro _ ⟨z, ⟨-, hz⟩, rfl⟩
  obtain ⟨ν, ⟨hν, hv⟩, hz⟩ := mem_iUnion₂.1 hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hq : x ∈ A2 T ⟨j, ν⟩ := ⟨hj, hν⟩
  refine mem_iUnion₂.2 ⟨⟨j, ν⟩, ⟨hq, ?_⟩, hq, w, hw, rfl⟩
  show (tyT p1 (kt j.1 j.2) ν).x + ks j.1 j.2 ≠ 0
  rw [hv]; exact ks_ne j

section
variable {T : ℝ≥0} {x : X2} (hG : G2 T x)
include hG

theorem G2.tree (j : J1) : H \ rgn (tA p1 (kt j.1 j.2)) (tF p1 (kt j.1 j.2)) (x.2 j) ⊆ closure (Gj x j) := by
  rintro z ⟨hz, hn⟩
  by_cases hc : Cst j
  · exact absurd (by rw [leaf_rgn (kt_cst hc)]; exact hz) hn
  · rw [tree_rgn] at hn
    have h := tree_cover (kt_ln hc) (hG.tg j hc) (kt_vt j.1 j.2) (ks_or j) hz hn
    exact closure_mono (fun w hw => show w ∈ Gj x j from ⟨hc, hw⟩) h

/-- The extra line is covered. -/
theorem G2.edge {z : ℂ} (hz : z ∈ H \ rgn eA eF (x.1.2 none)) :
    ∃ n, x.1.2 none ∈ eA ((.right, n), 0) ∧ z ∈ closure (eF ((.right, n), 0) (x.1.2 none) '' Gj x ⟨none, ((.right, n), 0)⟩) := by
  obtain ⟨n, hn, y, hy, e⟩ := (hG.eg none).pocket hz
  refine ⟨n, hn, ?_⟩
  set j : J1 := ⟨none, ((.right, n), 0)⟩ with hj
  have hc : ¬ Cst j := fun h => by have h2 : Side.right = Side.left := h.2.1; simp at h2
  have hln : Ln .right (kt j.1 j.2) [] := kt_ln hc
  have hT : TGeo p1 (kt j.1 j.2) .right (x.2 j) := hG.tg j hc
  obtain ⟨i, hi, hi1, hi2⟩ := hT.full [] hln.1
  have h1 : (Ts p1 (kt j.1 j.2)).ch [] (x.2 j) y ∈ closure (IGBlueprint.pt '' Gd' (kt j.1 j.2) (x.2 j) (ks j.1 j.2)) := by
    refine kid_cl (kt_vt j.1 j.2) (ν := []) (i := i) ⟨⟨⟨trivial, hln.nf⟩, hln.last_nf hi1⟩, ⟨mem_univ _, hi⟩⟩ ?_ (hi2 hy)
    rw [hln.last hi1]; exact zero_sub _
  have h2 : y ∈ closure (IGBlueprint.pt '' Gj x j) := closure_mono (image_mono fun w hw => show w ∈ Gj x j from ⟨hc, hw⟩) h1
  have hsub : Gj x j ⊆ H := by
    rintro w ⟨-, hw⟩
    obtain ⟨ν, -, hw⟩ := mem_iUnion₂.1 hw
    exact ((Ts_ok (kt_vt j.1 j.2)).gd ν _).V_sub hw
  have h3 := shift_cl (kw_gd (w := we) (.right, n) (x.1.2 none)) 0 hsub h2
  have e2 : ta 0 y = y := by
    induction y using OnePoint.rec with
    | infty => rfl
    | coe w => show IGBlueprint.pt (w + ((0 : ℝ) : ℂ)) = IGBlueprint.pt w; simp
  rw [e2, e] at h3
  have h4 := pt_closure h3
  convert h4 using 3
  unfold eF
  simp

/-- **The points outside the cells.** -/
theorem G2.cover : H \ rgn (A2 T) (F2 T) x ⊆ (sg w1 T x.1.1).finiteTrace ∪ closure (Gu T x) := by
  have hτ : H \ rgn (bA T) (bF T) x.1.1 ⊆ (sg w1 T x.1.1).finiteTrace := fun z hz => by
    by_contra h'; exact hz.2 (by rw [hG.base]; exact ⟨hz.1, h'⟩)
  have h1 : H \ rgn (A1 T) (F1 T) x.1 ⊆ (sg w1 T x.1.1).finiteTrace ∪ closure (Gu T x) := by
    intro z hz
    have h2 := glue_cover (A := bA T) (F := bF T) (A' := lA) (F' := lF) (base_cls T) (x := x.1.1) (y := x.1.2) hτ
      (G := fun o => H \ rgn (lA o) (lF o) (x.1.2 o)) (fun i _ => subset_closure) hz
    rcases h2 with h2 | h2
    · exact Or.inl h2
    by_cases hz' : z ∈ rgn (bA T) (bF T) x.1.1
    swap
    · exact Or.inl (hτ ⟨hz.1, hz'⟩)
    right
    obtain ⟨o, ho, y, hy, rfl⟩ := mem_iUnion.1 hz'
    have hy2 : y ∉ rgn (lA o) (lF o) (x.1.2 o) := fun h' => hz.2 (by
      show _ ∈ rgn (gA (bA T) lA) (gF (bF T) lF) (x.1.1, x.1.2)
      rw [grgn_eq]; exact mem_iUnion.2 ⟨o, ho, y, h', rfl⟩)
    rcases o with _ | i
    · obtain ⟨n, hn, hy3⟩ := hG.edge ⟨hy, hy2⟩
      have hc : ContinuousAt (bF T none x.1.1) y :=
        (((base_cls T).wk none _).diff.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hy)).continuousAt
      have h3 := hc.continuousWithinAt.mem_closure_image hy3
      refine closure_mono ?_ h3
      rw [← image_comp]
      exact gj_sub (T := T) (x := x) (j := ⟨none, ((.right, n), 0)⟩) ⟨ho, hn⟩
    · exact absurd (by rw [show rgn (lA (some i)) (lF (some i)) (x.1.2 (some i)) = H from const_rgn _ _]; exact hy) hy2
  intro z hz
  have h2 := glue_cover (A := A1 T) (F := F1 T) (A' := fun j : J1 => tA p1 (kt j.1 j.2)) (F' := fun j : J1 => tF p1 (kt j.1 j.2))
    (glue_cls (base_cls T) fun i => (line_cut i).toCls) (x := x.1) (y := x.2) h1 (G := Gj x) (fun j _ => hG.tree j) hz
  rcases h2 with h2 | h2
  · exact h2
  · right
    obtain ⟨j, hj, h3⟩ := mem_iUnion₂.1 h2
    exact closure_mono (gj_sub hj) h3

end
end CriticalFK.P464
