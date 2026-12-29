import CriticalFK.P1195Fill
import CriticalFK.P201Dir
import CriticalFK.P202OneLayer
import CriticalFK.S43Statements

/-! P1195: one revealed layer for each generation of the nested tree. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1195
open S10 P201 S43

/-- The layer which only shows the boundary of the window. -/
def rimLayer (U : Window) (c : ℝ) : Layer := ⟨⟨frontier (points U), isClosed_frontier⟩, fun _ => c⟩

/-- All cells of the generation `m` (the window itself for `m = 0`). -/
def gen (U : Window) (c : ℝ) : ℕ → Fld U → Layer
  | 0 => fun _ => rimLayer U c
  | m + 1 => fillA U univ (HH (2 * heightGap) (2 * heightGap)) (gen U c m)

/-- The labels of a generation. -/
def genS (c : ℝ) : ℕ → Set ℝ
  | 0 => {c}
  | m + 1 => newS (genS c m) univ (2 * heightGap) (2 * heightGap)

theorem genS_finite (c : ℝ) (m : ℕ) : (genS c m).Finite := by
  induction m with
  | zero => exact finite_singleton c
  | succ m ih =>
    refine ((ih.image fun t => t - 2 * heightGap).union
      (ih.image fun t => t + 2 * heightGap)).subset ?_
    rintro s (⟨-, h⟩ | ⟨t, ht, -, h | h⟩)
    · exact absurd (mem_univ _) h
    · exact Or.inl ⟨t, ht, h.symm⟩
    · exact Or.inr ⟨t, ht, h.symm⟩

variable {U : Window}

theorem off_rim (c : ℝ) : off U (rimLayer U c) = U := by
  ext z
  refine ⟨fun h => h.1, fun h => ⟨h, fun k => ?_⟩⟩
  have k' : z ∈ closure (points U) \ interior (points U) := k
  exact k'.2 (interior_maximal Subset.rfl U.isOpen h)

theorem rim_rev (hU : BoundedDisk U) (c : ℝ) :
    IsRev U (gffLaw U fun _ => c) {c} fun _ => rimLayer U c := by
  obtain ⟨-, hb, hco⟩ := dirichlet_iff1.1 hU
  have hd : (rimLayer U c).trace ∩ points U = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz => ?_
    have h1 : z ∈ off U (rimLayer U c) := by rw [off_rim]; exact hz.2
    exact h1.2 hz.1
  have hu : (rimLayer U c).trace ∪ (points U)ᶜ = (points U)ᶜ :=
    union_eq_right.2 fun z hz h => (hd ▸ (⟨hz, h⟩ : z ∈ (rimLayer U c).trace ∩ points U) : z ∈ (∅ : Set ℂ))
  refine ⟨measurable_const, ae_of_all _ fun _ => ⟨Subset.rfl, frontier_subset_closure,
    by rw [hd, measure_empty], by rw [hu]; exact hco⟩, ae_of_all _ fun _ n _ => rfl, fun C _ φ => ?_⟩
  by_cases hC : rimLayer U c ∈ C
  · have e : (fun _ : Fld U => rimLayer U c) ⁻¹' C = univ := eq_univ_of_forall fun _ => hC
    have := gff_prob hb c
    have h1 : ∫ z, layerMean U (rimLayer U c) z * φ z = c * ∫ z, φ z := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show _ * _ = c * _
      by_cases hz : z ∈ points U
      · rw [layerMean_eq, ite_eq_left (by rw [off_rim]; exact hz)]; rfl
      · rw [show φ z = 0 from by_contra fun h => hz (φ.tsupport_subset (subset_tsupport _ h)),
          mul_zero, mul_zero]
    rw [e, Measure.restrict_univ, P202.gff_char_const (adm hb), integral_const, off_rim, h1]
    simp [gv, points]
  · have e : (fun _ : Fld U => rimLayer U c) ⁻¹' C = ∅ := eq_empty_of_forall_notMem fun _ h => hC h
    simp [e]

theorem gen_rev (h1 : TV) (hU : BoundedDisk U) (c : ℝ) (m : ℕ) :
    IsRev U (gffLaw U fun _ => c) (genS c m) (gen U c m) := by
  have hg := gap_pos
  have := gff_prob hU.2 c
  induction m with
  | zero => exact rim_rev hU c
  | succ m ih =>
    obtain ⟨B0, hB0⟩ := (genS_finite c m).isBounded.exists_norm_le
    have hb : ∀ s ∈ genS c m, |s| ≤ |B0| := fun s hs => (hB0 s hs).trans (le_abs_self _)
    refine fill (B := |B0| + 2 * heightGap) hU.2 (by positivity) (fun s hs => ?_)
      (genS_finite c m).measurableSet MeasurableSet.univ
      (filler h1 U (by linarith) (by linarith) (by linarith)) ih (fun s hs _ => ?_)
    · linarith [hb s hs]
    · have h2 := abs_le.1 (hb s hs)
      constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- The records of all generations are regular. -/
theorem gen_good (h1 : TV) (hU : BoundedDisk U) (c : ℝ) : ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ m,
    GR U univ (recA U univ (HH (2 * heightGap) (2 * heightGap)) (gen U c m) h) := by
  have hg := gap_pos
  have := gff_prob hU.2 c
  refine ae_all_iff.2 fun m => ?_
  obtain ⟨B0, hB0⟩ := (genS_finite c m).isBounded.exists_norm_le
  have hA := gen_rev h1 hU c m
  filter_upwards [hA.reg, ae_cellGood (B := |B0|) (α := 2 * heightGap) (β := 2 * heightGap)
    (H := HH (2 * heightGap) (2 * heightGap)) hU.2 (abs_nonneg _)
    (fun s hs => (hB0 s hs).trans (le_abs_self _)) (genS_finite c m).measurableSet
    MeasurableSet.univ (filler h1 U (by linarith) (by linarith) (by linarith)) hA] with h h2 h3
  exact ⟨h2, fun n hn hs => (h3 n ⟨hn, hs⟩).1⟩

/-- **Every node of the generation `m` is a cell of the layer `gen m`**, and in it the next
layer has the mean of the layer of the node. -/
theorem node_cell {c : ℝ} {h : Fld U} (hU : BoundedDisk U)
    (hg : ∀ m, GR U univ (recA U univ (HH (2 * heightGap) (2 * heightGap)) (gen U c m) h)) :
    ∀ s : List ℕ, ActiveNode U c h s →
      ∃ n, CellIndex U (gen U c s.length h) n ∧
        cell U (gen U c s.length h) n = (nodeState U c h s).1 ∧
        (gen U c s.length h).label n = (nodeState U c h s).2 ∧
        (∀ z ∈ (nodeState U c h s).1, layerMean U (gen U c (s.length + 1) h) z =
          layerMean (nodeState U c h s).1 (nodeLayer U c h s) z) ∧
        ∀ i, CellIndex (nodeState U c h s).1 (nodeLayer U c h s) i →
          CellIndex U (gen U c (s.length + 1) h) i ∧
          cell U (gen U c (s.length + 1) h) i = (nodeState U c h (i :: s)).1 ∧
          (gen U c (s.length + 1) h).label i = (nodeState U c h (i :: s)).2 := by
  -- what one filling says
  have step : ∀ (s : List ℕ) (n : ℕ), CellIndex U (gen U c s.length h) n →
      cell U (gen U c s.length h) n = (nodeState U c h s).1 →
      (gen U c s.length h).label n = (nodeState U c h s).2 →
      (∀ z ∈ (nodeState U c h s).1, layerMean U (gen U c (s.length + 1) h) z =
          layerMean (nodeState U c h s).1 (nodeLayer U c h s) z) ∧
        ∀ i, CellIndex (nodeState U c h s).1 (nodeLayer U c h s) i →
          CellIndex U (gen U c (s.length + 1) h) i ∧
          cell U (gen U c (s.length + 1) h) i = (nodeState U c h (i :: s)).1 ∧
          (gen U c (s.length + 1) h).label i = (nodeState U c h (i :: s)).2 := by
    intro s n h1 h2 h3
    have hG := hg s.length
    have hn : idx (off U (gen U c s.length h)) n := h1
    have hV : cel (off U (gen U c s.length h)) n = (nodeState U c h s).1 := by
      rw [← cell_eq]; exact h2
    have hF : (recA U univ (HH (2 * heightGap) (2 * heightGap)) (gen U c s.length) h).2 n =
        HH (2 * heightGap) (2 * heightGap) (cel (off U (gen U c s.length h)) n)
          ((gen U c s.length h).label n)
          (restrictField (cel (off U (gen U c s.length h)) n) h) := ite_eq_left ⟨hn, mem_univ _⟩
    have a1 := fun w hw => filled_mean hG hn (mem_univ _) (w := w) hw
    have a2 := fun i hi => filled_cell hG hn (mem_univ _) (i := i) hi
    rw [hF] at a1 a2
    change ∀ w, w ∈ cel (off U (gen U c s.length h)) n → layerMean U (gen U c (s.length + 1) h) w =
      layerMean (cel (off U (gen U c s.length h)) n) _ w at a1
    change ∀ i, CellIndex (cel (off U (gen U c s.length h)) n) _ i →
      CellIndex U (gen U c (s.length + 1) h) i ∧ cell U (gen U c (s.length + 1) h) i =
        cell (cel (off U (gen U c s.length h)) n) _ i ∧ (gen U c (s.length + 1) h).label i = _ at a2
    rw [hV, h3] at a1 a2
    exact ⟨a1, a2⟩
  intro s
  induction s with
  | nil =>
    intro _
    obtain ⟨hcon, -, -⟩ := dirichlet_iff1.1 hU
    obtain ⟨z, hz⟩ := hcon.nonempty
    have hz' : z ∈ off U (rimLayer U c) := by rw [off_rim]; exact hz
    obtain ⟨k1, k2⟩ := ix_spec hz'
    have hc : cell U (rimLayer U c) (ix (off U (rimLayer U c)) z) = U := by
      rw [cell_eq, cel_idx k1]
      refine le_antisymm ((cmp_le _ _).trans (off_le _ _)) fun w hw => ?_
      have k3 := self_cmp k1.1
      have k4 : (U : Set ℂ) ⊆ off U (rimLayer U c) := by rw [off_rim]
      exact hcon.isPreconnected.subset_connectedComponentIn (off_le _ _ k1.1) k4 hw
    exact ⟨_, k1, hc, rfl, step [] _ k1 hc rfl⟩
  | cons i s ih =>
    rintro ⟨h1, h2⟩
    obtain ⟨n, -, -, -, -, h3⟩ := ih h1
    obtain ⟨k1, k2, k3⟩ := h3 i h2
    exact ⟨i, k1, k2, k3, step (i :: s) i k1 k2 k3⟩

end CriticalFK.P1195
