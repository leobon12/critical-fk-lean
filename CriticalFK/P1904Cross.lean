import CriticalFK.P1067
import CriticalFK.P1860Cut
import CriticalFK.P1862Defs
import CriticalFK.P1904Rim

/-! P1904, part 3 (deterministic): a target which stays on a disk by lengths (`P1862.Stay`) lies on the rim of this disk. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1904
open S07 K13 P1862 P933
open S10 (MarkSample heightGap)

variable {m : MarkSample} {c : ℝ} {h : Fld dWin}

/-- The disk with source and target number j, and its field. -/
def inp (m : MarkSample) (h : Fld dWin) (j : ℕ) : P474.FieldInput := (((m.1, m.2.1), m.2.2 j), h)

theorem side_nonneg {v : CornerPath} (hR : CornerRegular v) (a : S07.Side) (t : ℝ≥0) : 0 ≤ sidePath v a t := by
  by_cases ht : (t : ℝ≥0∞) < v.1
  · have := hR.2.2.2.1 t ht
    cases a
    exacts [this.1.le, this.2.le]
  · have := hR.2.2.2.2.2.1 t (not_lt.1 ht)
    cases a
    · exact (congrArg Prod.fst this).ge
    · exact (congrArg Prod.snd this).ge

/-- Staying by lengths is a strict crossing. -/
theorem crossing_of {j i : ℕ} {e : ℝ≥0 × S07.Side} (hR : CornerRegular (branchPath (br m c h j)))
    (hj : IsJump (branchPath (br m c h j)) e) (hS : Stay m c h j e i) :
    Crossing (branchPath (br m c h j)) e.2 (between m j e.2 i) e.1 := by
  obtain ⟨t, a⟩ := e
  have hb : BddBelow (sidePath (branchPath (br m c h j)) a '' Iio t) := ⟨0, by rintro _ ⟨r, -, rfl⟩; exact side_nonneg hR a r⟩
  have h1 : ∀ r < t, sInf (sidePath (branchPath (br m c h j)) a '' Iio t) ≤ sidePath (branchPath (br m c h j)) a r :=
    fun r hr => csInf_le hb ⟨r, hr, rfl⟩
  exact ⟨hj, hS.1, hS.2.trans_le (P143.le_leftLim_of (P142.cadlag_side _ a) hj.1 fun r hr => h1 r hr.2), fun r hr => hS.2.trans_le (h1 r hr)⟩

theorem between_self {s : ℝ} (hs : 0 < s) (H : S04.CircleLength (m.1.2.2 : Measure ℂ) s) {j : ℕ} (hy : ‖m.2.2 j‖ = 1) (a : S07.Side) :
    between m j a j = 0 := by
  cases a <;> (show arc _ _ _ = 0; rw [P1860.arc_turn hs H, P1860.turn_self hs H hy, mul_zero])

/-- The point of the rim at the distance `between` from the target. -/
theorem point_between {s : ℝ} (hs : 0 < s) (H : S04.CircleLength (m.1.2.2 : Measure ℂ) s) {i j : ℕ} (hi : ‖m.2.2 i‖ = 1) (hj : ‖m.2.2 j‖ = 1)
    (hne : m.2.2 j ≠ m.2.2 i) (a : S07.Side) :
    (parentComponent (inp m h j).1).point (toBool a) (between m j a i) = m.2.2 i := by
  obtain ⟨a1, a2⟩ := P1860.arcs_of hs H hj hi hne rfl
  have hu : ((m.1.2.2 : Measure ℂ) univ).toReal = s := by rw [H.2.1, ENNReal.toReal_ofReal hs.le]
  have hl := P468.label_coord hs H (a := m.2.2 j) hj (x := m.2.2 i) hi
  cases a
  · show S04.boundaryLabel (m.1.2.2 : Measure ℂ) (m.2.2 j) (-(arc (m.1.2.2 : Measure ℂ) (m.2.2 i) (m.2.2 j)) / ((m.1.2.2 : Measure ℂ) univ).toReal) = _
    rw [hu, a2, ← P91.label_add_one]
    refine Eq.trans (congrArg _ ?_) hl
    field_simp; ring
  · show S04.boundaryLabel (m.1.2.2 : Measure ℂ) (m.2.2 j) (arc (m.1.2.2 : Measure ℂ) (m.2.2 j) (m.2.2 i) / ((m.1.2.2 : Measure ℂ) univ).toReal) = _
    rw [hu, a1, mul_div_cancel_left₀ _ hs.ne', hl]

end CriticalFK.P1904
