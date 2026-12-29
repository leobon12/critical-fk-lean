import CriticalFK.F01Rectangles
import CriticalFK.F01PlaneCells

/-! Rectangular cells cut from the left and right sides of a larger rectangle. -/
noncomputable section
open Set Metric Topology

namespace CriticalFK.F01

def leftRectangleCell {a b c d t : ℝ} (hat : a < t) (htb : t < b) (hcd : c < d) :
    PlaneCell (closedRect a b c d) where
  closed := closedRect a t c d
  cut := verticalCut t c d
  region := {z : ℂ | z.re < t}
  open_region := isOpen_lt Complex.continuous_re continuous_const
  subset := closedRect_mono le_rfl htb.le le_rfl le_rfl
  convex := closedRect_convex a t c d
  compact := closedRect_compact a t c d
  interior_nonempty := by rw [closedRect_interior]; exact openRect_nonempty hat hcd
  interior_eq := by
    rw [closedRect_interior, closedRect_interior]
    ext z
    constructor
    · intro hz
      exact ⟨⟨hz.1, hz.2.1.trans htb, hz.2.2⟩, hz.2.1⟩
    · rintro ⟨hz, ht⟩
      exact ⟨hz.1, ht, hz.2.2⟩
  cut_subset := fun _ hz => ⟨by rw [hz.1]; exact hat.le, by rw [hz.1], hz.2⟩
  gap := closedRect_left_gap htb.le
  cut_compact := verticalCut_compact t c d
  cut_connected := verticalCut_connected hcd.le
  cut_nontrivial := verticalCut_nontrivial hcd
  peripheral_connected := closedRect_left_connected (hat.trans htb).le hat hcd.le
  boundary_nonempty := by
    refine ⟨⟨a, c⟩, ?_, hat⟩
    rw [frontier, (closedRect_compact a b c d).isClosed.closure_eq, closedRect_interior]
    exact ⟨⟨le_rfl, (hat.trans htb).le, le_rfl, hcd.le⟩, fun h => (lt_irrefl a) h.1⟩

theorem closedRect_right_gap {a b c d t : ℝ} (ht : a ≤ t) :
    closedRect t b c d \ verticalCut t c d = closedRect a b c d ∩ {z : ℂ | t < z.re} := by
  ext z
  constructor
  · rintro ⟨hz, hn⟩
    exact ⟨⟨ht.trans hz.1, hz.2⟩,
      lt_of_le_of_ne hz.1 (fun he => hn ⟨he.symm, hz.2.2⟩)⟩
  · rintro ⟨hz, htz⟩
    exact ⟨⟨htz.le, hz.2⟩, fun hj => htz.ne hj.1.symm⟩

theorem closedRect_right_connected {a b c d t : ℝ} (hab : a ≤ b) (htb : t < b) (hcd : c ≤ d) :
    IsConnected (closedRect a b c d ∩ {z : ℂ | t < z.re}) := by
  have hconv := (closedRect_convex a b c d).inter
    ((convex_Ioi t).linear_preimage Complex.reLm)
  exact hconv.isConnected ⟨⟨b, c⟩, ⟨⟨hab, le_rfl, le_rfl, hcd⟩, htb⟩⟩

def rightRectangleCell {a b c d t : ℝ} (hat : a < t) (htb : t < b) (hcd : c < d) :
    PlaneCell (closedRect a b c d) where
  closed := closedRect t b c d
  cut := verticalCut t c d
  region := {z : ℂ | t < z.re}
  open_region := isOpen_lt continuous_const Complex.continuous_re
  subset := closedRect_mono hat.le le_rfl le_rfl le_rfl
  convex := closedRect_convex t b c d
  compact := closedRect_compact t b c d
  interior_nonempty := by rw [closedRect_interior]; exact openRect_nonempty htb hcd
  interior_eq := by
    rw [closedRect_interior, closedRect_interior]
    ext z
    constructor
    · intro hz
      exact ⟨⟨hat.trans hz.1, hz.2⟩, hz.1⟩
    · rintro ⟨hz, ht⟩
      exact ⟨ht, hz.2⟩
  cut_subset := fun _ hz => ⟨by rw [hz.1], by rw [hz.1]; exact htb.le, hz.2⟩
  gap := closedRect_right_gap hat.le
  cut_compact := verticalCut_compact t c d
  cut_connected := verticalCut_connected hcd.le
  cut_nontrivial := verticalCut_nontrivial hcd
  peripheral_connected := closedRect_right_connected (hat.trans htb).le htb hcd.le
  boundary_nonempty := by
    refine ⟨⟨b, c⟩, ?_, htb⟩
    rw [frontier, (closedRect_compact a b c d).isClosed.closure_eq, closedRect_interior]
    exact ⟨⟨(hat.trans htb).le, le_rfl, le_rfl, hcd.le⟩, fun h => (lt_irrefl b) h.2.1⟩

end CriticalFK.F01
