import CriticalFK.P465SignFill

/-! P1195: the cells of a filled layer, by name (deterministic). -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1195
open S10 P201

variable {U : Window} {Sel : Set ℝ} {x : Rec} {n : ℕ}

/-- Windows which agree in one component of a larger window have the same names there. -/
theorem idx_local {W W' O : Window} {n : ℕ} (hW : W ≤ cel O n) (hW' : W' ≤ O)
    (h : ∀ w ∈ cel O n, w ∈ W' ↔ w ∈ W) {i : ℕ} (hi : idx W i) :
    idx W' i ∧ cel W' i = cel W i := by
  have hle : W ≤ W' := fun w hw => (h w (hW hw)).2 hw
  have hri : rationalPoint i ∈ W' := hle hi.1
  have h1 : cmp W i ≤ cmp W' i := by
    intro w hw
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hi.1) ((connectedComponentIn_subset _ _).trans hle) hw
  have h2 : cmp W' i ≤ cmp W i := by
    have hV : (cmp W' i : Set ℂ) ⊆ cel O n := by
      intro w hw
      have h3 : (cmp W' i : Set ℂ) ⊆ O := (connectedComponentIn_subset _ _).trans hW'
      have h4 := ix_conn (W := O) (C := (cmp W' i : Set ℂ)) isPreconnected_connectedComponentIn
        h3 (self_cmp hri) hw
      have h5 := (mem_cel.1 (hW hi.1)).2.1
      rw [← h5, ← h4]
      exact mem_cel_ix (h3 hw)
    intro w hw
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (self_cmp hri) (fun v hv => (h v (hV hv)).1 (connectedComponentIn_subset _ _ hv)) hw
  have he : cmp W' i = cmp W i := le_antisymm h2 h1
  have hx : idx W' i := ⟨hri, fun m hm => by rw [he]; exact hi.2 m hm⟩
  exact ⟨hx, by rw [cel_idx hx, cel_idx hi, he]⟩

theorem fill_off_le : off U (fillL U Sel x) ≤ off U x.1 := fun _ hw =>
  ⟨hw.1, fun h => hw.2 (fill_sub h)⟩

section
variable (hx : GR U Sel x) (hn : idx (off U x.1) n)
include hx hn

omit hn in
theorem mem_filled (hs : x.1.label n ∈ Sel) {w : ℂ} (hw : w ∈ cel (off U x.1) n) :
    w ∈ off U (fillL U Sel x) ↔ w ∈ off (cel (off U x.1) n) (x.2 n) := by
  rw [mem_off, mem_off, fill_cell hx hw]
  exact ⟨fun h => ⟨hw, fun k => h.2 ⟨hs, k⟩⟩, fun h => ⟨off_le _ _ (cel_le _ _ hw), fun k => h.2 k.2⟩⟩

/-- In a filled cell the mean is the one of the filling. -/
theorem filled_mean (hs : x.1.label n ∈ Sel) {w : ℂ} (hw : w ∈ cel (off U x.1) n) :
    layerMean U (fillL U Sel x) w = layerMean (cel (off U x.1) n) (x.2 n) w := by
  have hm := mem_filled hx hs hw
  have he : ix (off U x.1) w = n := (mem_cel.1 hw).2.1
  rw [layerMean_eq, layerMean_eq]
  by_cases h : w ∈ off U (fillL U Sel x)
  · rw [ite_eq_left h, ite_eq_left (hm.1 h), off_fill hx,
      fill_label (by rw [← off_fill hx]; exact h), he, ite_eq_left hs]
  · rw [ite_eq_right h, ite_eq_right fun k => h (hm.2 k)]

/-- The cells of the filling are cells of the filled layer, with the same names. -/
theorem filled_cell (hs : x.1.label n ∈ Sel) {i : ℕ}
    (hi : CellIndex (cel (off U x.1) n) (x.2 n) i) :
    CellIndex U (fillL U Sel x) i ∧
      cell U (fillL U Sel x) i = cell (cel (off U x.1) n) (x.2 n) i ∧
      (fillL U Sel x).label i = (x.2 n).label i := by
  have hi' : idx (off (cel (off U x.1) n) (x.2 n)) i := hi
  obtain ⟨h1, h2⟩ := idx_local (W' := off U (fillL U Sel x)) (off_le _ _) fill_off_le
    (fun w hw => mem_filled hx hs hw) hi'
  refine ⟨h1, by rw [cell_eq, cell_eq, h2], ?_⟩
  have h3 := filled_mean hx hn hs (off_le _ _ hi'.1)
  rw [layerMean_eq, layerMean_eq, ite_eq_left h1.1, ite_eq_left hi'.1, ix_rat h1, ix_rat hi'] at h3
  exact h3

/-- A cell which is not filled stays. -/
theorem kept_cell (hs : x.1.label n ∉ Sel) :
    CellIndex U (fillL U Sel x) n ∧ cell U (fillL U Sel x) n = cell U x.1 n ∧
      (fillL U Sel x).label n = x.1.label n := by
  have hm : ∀ w ∈ cel (off U x.1) n, w ∈ off U (fillL U Sel x) ↔ w ∈ cel (off U x.1) n :=
    fun w hw => ⟨fun _ => hw, fun _ => ⟨off_le _ _ (cel_le _ _ hw), fun k =>
      hs ((fill_cell hx hw).1 k).1⟩⟩
  have hc : cel (off U x.1) n = cmp (off U x.1) n := cel_idx hn
  have hr : rationalPoint n ∈ cel (off U x.1) n := hc ▸ self_cmp hn.1
  have h0 : cmp (cel (off U x.1) n) n = cel (off U x.1) n := by
    refine le_antisymm (cmp_le _ _) fun w hw => ?_
    have hp : IsPreconnected (cel (off U x.1) n : Set ℂ) := by
      rw [hc]; exact isPreconnected_connectedComponentIn
    exact hp.subset_connectedComponentIn hr Subset.rfl hw
  have hi : idx (cel (off U x.1) n) n := ⟨hr, fun m hm' => by
    rw [h0, hc]; exact hn.2 m hm'⟩
  obtain ⟨h1, h2⟩ := idx_local (W' := off U (fillL U Sel x)) le_rfl fill_off_le hm hi
  have h3 : cell U (fillL U Sel x) n = cell U x.1 n := by
    rw [cell_eq, cell_eq, h2, cel_idx hi, h0]
  refine ⟨h1, h3, ?_⟩
  have h4 := fill_label (U := U) (Sel := Sel) (x := x) (z := rationalPoint n) (by rw [← off_fill hx]; exact h1.1)
  rw [← off_fill hx, ix_rat h1, ix_rat hn, ite_eq_right hs] at h4
  exact h4

end
end CriticalFK.P1195
