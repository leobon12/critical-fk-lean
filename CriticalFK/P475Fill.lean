import CriticalFK.P475Cells
import CriticalFK.P201FillTopo
import CriticalFK.P465SignFill

/-! P475: **the cells of a filled layer** (deterministic): a cell which is not filled persists with its label; the cells inside a filled cell are those
of the filling; every cell of the filled layer lies in one old cell. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P475
open S10 P201

variable {U W : Window} {A B : Layer} {q : Set ℂ × ℝ} {z w : ℂ}

theorem cells_iff : q ∈ Cells U A ↔ ∃ z ∈ off U A, q = (connectedComponentIn (off U A : Set ℂ) z, layerMean U A z) := by
  constructor
  · rintro ⟨n, hn, rfl⟩
    have hn' : idx (off U A) n := (cellIndex_iff _ _ _).1 hn
    refine ⟨rationalPoint n, hn'.1, Prod.ext ?_ ?_⟩
    · show points (cell U A n) = _
      rw [cell_eq, ← cel_comp hn'.1, ix_rat hn']; rfl
    · show A.label n = _
      rw [layerMean_eq, ite_eq_left hn'.1, ix_rat hn']
  · rintro ⟨z, hz, rfl⟩
    refine ⟨ix (off U A) z, (cellIndex_iff _ _ _).2 (ix_spec hz).1, Prod.ext ?_ ?_⟩
    · show _ = points (cell U A _)
      rw [cell_eq, ← cel_comp hz]; rfl
    · show _ = A.label _
      rw [layerMean_eq, ite_eq_left hz]

theorem comp_mean (hz : z ∈ off U A) (hw : w ∈ connectedComponentIn (off U A : Set ℂ) z) : layerMean U A w = layerMean U A z := by
  have hw' : w ∈ off U A := connectedComponentIn_subset _ _ hw
  rw [layerMean_eq, layerMean_eq, ite_eq_left hz, ite_eq_left hw',
    ix_conn isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) (mem_connectedComponentIn hz) hw]

theorem cells_at (hq : q ∈ Cells U A) (hw : w ∈ q.1) :
    w ∈ off U A ∧ q = (connectedComponentIn (off U A : Set ℂ) w, layerMean U A w) := by
  obtain ⟨z, hz, rfl⟩ := cells_iff.1 hq
  exact ⟨connectedComponentIn_subset _ _ hw, Prod.ext (connectedComponentIn_eq hw) (comp_mean hz hw).symm⟩

theorem cells_ne (hq : q ∈ Cells U A) : q.1.Nonempty := by
  obtain ⟨z, hz, rfl⟩ := cells_iff.1 hq
  exact ⟨z, mem_connectedComponentIn hz⟩

theorem cells_open (hq : q ∈ Cells U A) : IsOpen q.1 := by
  obtain ⟨z, hz, rfl⟩ := cells_iff.1 hq
  exact (off U A).isOpen.connectedComponentIn

theorem cells_eq {q' : Set ℂ × ℝ} (hq : q ∈ Cells U A) (hq' : q' ∈ Cells U A) (h : (q.1 ∩ q'.1).Nonempty) : q = q' := by
  obtain ⟨w, h1, h2⟩ := h
  exact (cells_at hq h1).2.trans (cells_at hq' h2).2.symm

theorem cells_le (hq : q ∈ Cells U A) : q.1 ⊆ points U := fun _ hw => off_le _ _ (cells_at hq hw).1

theorem cells_congr (ht : A.trace = B.trace) (hl : ∀ n, idx (off U B) n → A.label n = B.label n) : Cells U A = Cells U B := by
  have e : off U A = off U B := by
    ext w; show w ∈ off _ _ ↔ w ∈ off _ _; rw [mem_off, mem_off, ht]
  ext q
  simp only [Cells, mem_ofPred_eq, cellIndex_iff, cell_eq, e]
  exact ⟨fun ⟨n, h1, h2⟩ => ⟨n, h1, by rw [h2, hl n h1]⟩, fun ⟨n, h1, h2⟩ => ⟨n, h1, by rw [h2, hl n h1]⟩⟩

/-- `W` is a union of cells of the layer `A` of `U` and of points of the closed set, and in `W` it is the layer `B`. -/
def Inside (U W : Window) (A B : Layer) : Prop := (∀ z ∈ W, z ∈ off U A ↔ z ∈ off W B) ∧ (∀ z ∈ off W B, layerMean U A z = layerMean W B z) ∧
  ∀ z ∈ off W B, connectedComponentIn (off U A : Set ℂ) z ⊆ W

/-- The cells inside a window which is a union of cells. -/
theorem Inside.cells (h : Inside U W A B) : Cells W B = {q ∈ Cells U A | q.1 ⊆ points W} := by
  obtain ⟨h1, h2, h3⟩ := h
  have key : ∀ z ∈ off W B, connectedComponentIn (off U A : Set ℂ) z = connectedComponentIn (off W B : Set ℂ) z := fun z hz => by
    have hz' : z ∈ off U A := (h1 z (off_le _ _ hz)).2 hz
    refine Subset.antisymm ?_ ?_
    · refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hz') fun w hw => ?_
      exact (h1 w (h3 z hz hw)).1 (connectedComponentIn_subset _ _ hw)
    · refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hz) fun w hw => ?_
      have hw' := connectedComponentIn_subset _ _ hw
      exact (h1 w (off_le _ _ hw')).2 hw'
  ext q
  constructor
  · intro hq
    obtain ⟨z, hz, rfl⟩ := cells_iff.1 hq
    refine ⟨cells_iff.2 ⟨z, (h1 z (off_le _ _ hz)).2 hz, Prod.ext (key z hz).symm (h2 z hz).symm⟩, cells_le hq⟩
  · rintro ⟨hq, hs⟩
    obtain ⟨z, hz, rfl⟩ := cells_iff.1 hq
    have hzW : z ∈ W := hs (mem_connectedComponentIn hz)
    have hz' := (h1 z hzW).1 hz
    exact cells_iff.2 ⟨z, hz', Prod.ext (key z hz') (h2 z hz')⟩

theorem Inside.congr {A' : Layer} (h : Inside U W A B) (ht : A.trace = A'.trace) (hl : ∀ n, idx (off U A') n → A.label n = A'.label n) :
    Inside U W A' B := by
  have e : off U A = off U A' := by
    ext w; show w ∈ off _ _ ↔ w ∈ off _ _; rw [mem_off, mem_off, ht]
  obtain ⟨h1, h2, h3⟩ := h
  rw [e] at h1 h3
  refine ⟨h1, fun z hz => ?_, h3⟩
  have hz' := (h1 z (off_le _ _ hz)).2 hz
  rw [← h2 z hz, layerMean_eq, layerMean_eq, e, ite_eq_left hz', ite_eq_left hz']
  exact (hl _ (ix_spec hz').1).symm

section
variable {b : ℝ} {x : Rec} (hx : GR dWin {b} x)

theorem fill_comp_sub {i : ℕ} (hz : z ∈ cel (off dWin x.1) i) :
    connectedComponentIn (off dWin (P465.flL b x) : Set ℂ) z ⊆ cel (off dWin x.1) i := by
  have hi := (mem_cel.1 hz).2.1
  subst hi
  rw [cel_comp (cel_le _ _ hz)]
  exact connectedComponentIn_mono _ fun w hw => P465.off_sub hw

include hx

/-- A cell which is not filled persists. -/
theorem fill_keep {i : ℕ} (hi : idx (off dWin x.1) i) (hl : x.1.label i ≠ b) :
    ((cel (off dWin x.1) i : Set ℂ), x.1.label i) ∈ Cells dWin (P465.flL b x) := by
  have hz : rationalPoint i ∈ cel (off dWin x.1) i := mem_cel.2 ⟨hi.1, ix_rat hi, hi⟩
  have hin : ∀ w ∈ cel (off dWin x.1) i, w ∈ off dWin (P465.flL b x) := fun w hw =>
    ⟨off_le _ _ (cel_le _ _ hw), fun k => hl ((fill_cell hx hw).1 k).1⟩
  refine cells_iff.2 ⟨_, hin _ hz, Prod.ext ?_ ?_⟩
  · refine Subset.antisymm ?_ (fill_comp_sub hz)
    refine IsPreconnected.subset_connectedComponentIn ?_ hz hin
    have := cel_comp hi.1
    rw [ix_rat hi] at this
    rw [this]; exact isPreconnected_connectedComponentIn
  · show _ = layerMean _ _ _
    rw [P465.fill_val hx (hin _ hz), ix_rat hi, ite_eq_right (fun k => hl (mem_singleton_iff.1 k))]

/-- The inside of a filled cell. -/
theorem fill_in {i : ℕ} (hl : x.1.label i = b) : Inside dWin (cel (off dWin x.1) i) (P465.flL b x) (x.2 i) := by
  have h1 : ∀ z ∈ cel (off dWin x.1) i, z ∈ off dWin (P465.flL b x) ↔ z ∈ off (cel (off dWin x.1) i) (x.2 i) := fun z hz => by
    rw [mem_off, mem_off, fill_cell hx hz]
    exact ⟨fun h => ⟨hz, fun k => h.2 ⟨hl, k⟩⟩, fun h => ⟨off_le _ _ (cel_le _ _ hz), fun k => h.2 k.2⟩⟩
  refine ⟨h1, fun z hz => ?_, fun z hz => ?_⟩
  · have hc := off_le _ _ hz
    rw [P465.fill_val hx ((h1 z hc).2 hz), (mem_cel.1 hc).2.1, ite_eq_left (mem_singleton_iff.2 hl), layerMean_eq, ite_eq_left hz]
  · exact fill_comp_sub (off_le _ _ hz)

omit hx in
/-- Every cell of the filled layer lies in one old cell. -/
theorem fill_old (hq : q ∈ Cells dWin (P465.flL b x)) (hw : w ∈ q.1) :
    ∃ i, idx (off dWin x.1) i ∧ w ∈ cel (off dWin x.1) i ∧ q.1 ⊆ (cel (off dWin x.1) i : Set ℂ) := by
  obtain ⟨h1, e⟩ := cells_at hq hw
  have h2 : w ∈ off dWin x.1 := P465.off_sub h1
  refine ⟨_, (ix_spec h2).1, mem_cel_ix h2, ?_⟩
  rw [e]; exact fill_comp_sub (mem_cel_ix h2)

end

end CriticalFK.P475
