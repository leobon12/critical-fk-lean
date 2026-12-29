import CriticalFK.P1927Repair
import CriticalFK.P1931Repair

/-! `H19.GapHelped` from the repaired gaps: near and far set of the first stage are apart. -/
noncomputable section
open Set Filter
open scoped Classical
namespace CriticalFK.P1488
open I01 S03 ST1 P506 P579 P1492

theorem disjoint_of_apart {n : ℕ+} {M : ST1.Decorated n} {W : Stage M} {e : PassageCase} {r P : ℝ} (h : P1931.Apart W e r P) :
    Disjoint (W.near e r P) (W.far e r P) :=
  h.mono_left (P579.starHull_iterate_mono _ _ (k := 0) (m := 3) (by norm_num))

/-- The five pieces give the helped case. -/
theorem GapHelped_of_pieces (h1 : CriticalFK.P1488.GapCurve) (h2 : CriticalFK.P1488.GapOrdinary) (h3 : CriticalFK.P1488.GapCompletion)
    (h4 : CriticalFK.P1927.GapBlocks) (h5 : CriticalFK.P1931.GapSeamApart) : CriticalFK.H19.GapHelped := by
  refine P1931.GapHelped_repaired h1 h2 h3 ?_ h5
  intro e d hd hh
  obtain ⟨L, hL⟩ := h4 e d hd hh
  exact ⟨L, fun r P hr hP n n' M M' W W' R t a => hL r P hr hP n n' M M' W W' R t (disjoint_of_apart a)⟩

end CriticalFK.P1488
#print axioms CriticalFK.P1488.GapHelped_of_pieces
