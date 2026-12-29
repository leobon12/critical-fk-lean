import CriticalFK.P201TrCh

/-! Cells of a window from which one non-rational point is removed: the same names, the same
cells without the point. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1121
open S10 P201

variable {q : ℂ}

theorem cmp_pn (hr : ∀ n, rationalPoint n ≠ q) {O : Window} {n : ℕ} (hn : rationalPoint n ∈ O) :
    cmp (pn O q) n = pn (cmp O n) q := by
  refine TopologicalSpace.Opens.ext (Subset.antisymm (fun z hz => ?_) ?_)
  · exact ⟨connectedComponentIn_mono _ (pn_le O q) hz, (connectedComponentIn_subset _ _ hz).2⟩
  · exact (conn_punct (cmp O n).isOpen isPreconnected_connectedComponentIn q).subset_connectedComponentIn
      ⟨self_cmp hn, hr n⟩ fun z hz => ⟨cmp_le O n hz.1, hz.2⟩

theorem idx_pn (hr : ∀ n, rationalPoint n ≠ q) {O : Window} {n : ℕ} : idx (pn O q) n ↔ idx O n := by
  by_cases hn : rationalPoint n ∈ O
  · unfold idx
    rw [cmp_pn hr hn]
    exact ⟨fun h => ⟨hn, fun m hm h' => h.2 m hm ⟨h', hr m⟩⟩,
      fun h => ⟨⟨hn, hr n⟩, fun m hm h' => h.2 m hm h'.1⟩⟩
  · exact ⟨fun h => absurd h.1.1 hn, fun h => absurd h.1 hn⟩

theorem ix_pn (hr : ∀ n, rationalPoint n ≠ q) {O : Window} {z : ℂ} (hz : z ∈ O) (hq : z ≠ q) :
    ix (pn O q) z = ix O z := by
  obtain ⟨h1, h2⟩ := ix_spec hz
  refine ix_eq ((idx_pn hr).2 h1) ?_
  rw [cmp_pn hr h1.1]; exact ⟨h2, hq⟩

theorem off_pn (W : Window) (A : Layer) : off (pn W q) A = pn (off W A) q := by
  refine TopologicalSpace.Opens.ext ?_
  ext z
  exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

theorem cellIndex_pn (hr : ∀ n, rationalPoint n ≠ q) {W : Window} {A : Layer} {n : ℕ} :
    CellIndex (pn W q) A n ↔ CellIndex W A n := by
  rw [cellIndex_iff, cellIndex_iff, off_pn, idx_pn hr]

theorem cell_pn (hr : ∀ n, rationalPoint n ≠ q) {W : Window} {A : Layer} {n : ℕ} :
    cell (pn W q) A n = pn (cell W A n) q := by
  rw [cell_eq, cell_eq, off_pn]
  by_cases h : idx (off W A) n
  · rw [cel_idx ((idx_pn hr).2 h), cel_idx h, cmp_pn hr h.1]
  · unfold cel
    rw [ite_eq_right h, ite_eq_right fun h' => h ((idx_pn hr).1 h')]
    refine TopologicalSpace.Opens.ext ?_
    ext z; exact ⟨fun h => h.elim, fun h => h.1.elim⟩

end CriticalFK.P1121
