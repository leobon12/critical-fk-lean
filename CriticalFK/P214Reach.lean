import CriticalFK.P214Area
import CriticalFK.P202Measurable
import CriticalFK.S10StatementsWalls

/-! Countable point termination reaches every original child. The same-field
trace identity is used only to keep an original child's rational representative
off every drawn half-layer. No simultaneous termination of all points is used. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P214
open S10

theorem rationalPoint_mem_cell {U : Window} {A : Layer} {n : ℕ}
    (hn : CellIndex U A n) : rationalPoint n ∈ points (cell U A n) := by
  rw [P202.cell_of_index hn]
  apply MoT.S05M2.mem_cpt
  rw [P202.points_offL]
  exact hn.1

theorem halfLayer_subset_drawn (U : Window) (c : ℝ) (h : Fld U)
    (a : List ℕ) (hp : (sweepNode U c h a).present = true)
    (ha : (sweepNode U c h a).active = true) :
    (halfLayer (sweepNode U c h a).domain (sweepNode U c h a).mean
      (sweepNode U c h a).field).trace ⊆ drawnHalfLayers U c h (a.length + 1) := by
  intro z hz
  apply subset_closure
  exact Or.inr (mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨Nat.lt_succ_self _,
    mem_iUnion.mpr ⟨⟨hp, ha⟩, hz⟩⟩⟩)

theorem halfLayer_subset_full (U : Window) (c : ℝ) (h : Fld U)
    (hid : closure (⋃ n : ℕ, drawnHalfLayers U c h n) = (fullLayer U c h).trace)
    (a : List ℕ) (hp : (sweepNode U c h a).present = true)
    (ha : (sweepNode U c h a).active = true) :
    (halfLayer (sweepNode U c h a).domain (sweepNode U c h a).mean
      (sweepNode U c h a).field).trace ⊆ (fullLayer U c h).trace := by
  rw [← hid]
  exact (halfLayer_subset_drawn U c h a hp ha).trans
    ((subset_iUnion (fun n => drawnHalfLayers U c h n) _).trans subset_closure)

theorem exists_terminal_or_active (U : Window) (c : ℝ) (h : Fld U)
    (hid : closure (⋃ n : ℕ, drawnHalfLayers U c h n) = (fullLayer U c h).trace)
    (z : ℂ) (hz : z ∈ points U \ (fullLayer U c h).trace) (n : ℕ) :
    (∃ a : List ℕ, IsTerminal U c h a ∧ z ∈ points (sweepNode U c h a).domain) ∨
      z ∈ activeAreaSet U c h n := by
  induction n with
  | zero => exact Or.inr (by rw [activeAreaSet_zero]; exact hz.1)
  | succ n ih =>
      rcases ih with ht | hl
      · exact Or.inl ht
      obtain ⟨a, han, hp, ha, hza⟩ := (mem_activeAreaSet_iff _ _ _ _ _).mp hl
      have hzoff : z ∈ points (sweepNode U c h a).domain \
          (halfLayer (sweepNode U c h a).domain (sweepNode U c h a).mean
            (sweepNode U c h a).field).trace :=
        ⟨hza, fun hzlayer => hz.2 (halfLayer_subset_full U c h hid a hp ha hzlayer)⟩
      obtain ⟨i, hi⟩ := P202.exists_cell hzoff
      have hpi : (sweepNode U c h (a ++ [i])).present = true := by
        rw [sweepNode_append_singleton]
        exact decide_eq_true ⟨hp, ha, P202.index_of_mem hi⟩
      have hzi : z ∈ points (sweepNode U c h (a ++ [i])).domain := by
        simpa only [sweepNode_append_singleton, nextHalf] using hi
      by_cases hai : (sweepNode U c h (a ++ [i])).active = true
      · exact Or.inr ((mem_activeAreaSet_iff _ _ _ _ _).mpr
          ⟨a ++ [i], by simp [han], hpi, hai, hzi⟩)
      · exact Or.inl ⟨a ++ [i], ⟨hpi, Bool.eq_false_iff.mpr hai⟩, hzi⟩

theorem reachesOriginalChildren_of_rational_termination (U : Window) (c : ℝ) (h : Fld U)
    (hid : closure (⋃ n : ℕ, drawnHalfLayers U c h n) = (fullLayer U c h).trace)
    (ht : ∀ a, IsTerminal U c h a → ∃ n, CellIndex U (fullLayer U c h) n ∧
      (sweepNode U c h a).domain = cell U (fullLayer U c h) n)
    (hz : ∀ i, rationalPoint i ∈ points U →
      ∃ N : ℕ, rationalPoint i ∉ activeAreaSet U c h N) :
    ReachesOriginalChildren U c h := by
  intro i hi
  obtain ⟨N, hN⟩ := hz i hi.1.1
  obtain ⟨a, ha, hza⟩ := (exists_terminal_or_active U c h hid (rationalPoint i) hi.1 N).resolve_right hN
  obtain ⟨j, hj, hdom⟩ := ht a ha
  have he : j = i := P202.cell_unique (hdom ▸ hza) (rationalPoint_mem_cell hi)
  exact ⟨a, ha, he ▸ hdom⟩

/-- Only clause 3 of U6.2a, the terminal identification in D6.6_kernel,
and the final (countable-point) clause of U6.2f are used. -/
theorem ae_reachesOriginalChildren (ha : U6_2a) (hd : D6_6_kernel) (hu : U6_2f)
    (U : Window) (hU : IsJordanWindow U) (c : ℝ) (μ : Measure (Fld U))
    (hμ : μ ≪ gffLaw U (fun _ => c * heightGap)) :
    ∀ᵐ h ∂μ, ReachesOriginalChildren U c h := by
  obtain ⟨z₀, hz₀⟩ := jordanWindow_nonempty hU
  let z : ℕ → ℂ := fun i => if rationalPoint i ∈ points U then rationalPoint i else z₀
  have hz : ∀ i, z i ∈ points U := by
    intro i
    dsimp [z]
    split_ifs with hi
    · exact hi
    · exact hz₀
  have he := countable_termination_under_ac hu U hU c μ hμ z hz
  have hk := hμ.ae_le (hd U hU c).2
  filter_upwards [ha U hU c μ hμ, hk, he] with h hh hd hhterm
  apply reachesOriginalChildren_of_rational_termination U c h hh.2.2 hd.2.1
  intro i hi
  obtain ⟨N, hN⟩ := hhterm i
  exact ⟨N, by simpa only [z, ite_eq_left hi] using hN N le_rfl⟩

end CriticalFK.P214

#print axioms CriticalFK.P214.ae_reachesOriginalChildren
