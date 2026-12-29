import CriticalFK.S10StatementsWalls
import CriticalFK.P209Loops

/-! Whole walls, including their sides and labels, in the local resampling experiment. -/
noncomputable section
open MeasureTheory ProbabilityTheory IGBlueprint

namespace CriticalFK.P556

theorem sameWall_sides {W V : S10.Wall} (h : S10.SameWall W V) (s : Side) :
    W.side s = V.side s := by
  cases s <;> simp [S10.Wall.side, S10.Wall.right, h.1, h.2.1]

theorem sameWall_data {W V : S10.Wall} (h : S10.SameWall W V) (s : Side) :
    W.datum s = V.datum s := by
  simp only [S10.Wall.datum, h.2.2]

/-- Local wall agreement promotes an entire contained wall, with its actual
side and both-side labels. The source experiment is S10's conditional family. -/
theorem resampled_wholeWalls_of (h : S10.P6_1)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (hP : IsProbabilityMeasure P) (U : Window) {J : ℕ → Ω → S10.AuxiliaryField}
    (hJ : S10.CountableExtensions P U J) :
    ∀ᵐ ω ∂P, ∀ m n : ℕ, ∀ p : Bool, ∀ W,
      S10.Occurs (S10.walls p (J m ω)) W → W.loop.trace ⊆ onSphere U →
      ∃ V, S10.Occurs (S10.walls p (J n ω)) V ∧ S10.SameWall W V ∧
        ∀ s : Side, W.side s = V.side s ∧ W.datum s = V.datum s := by
  have hv : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ p : Bool, S10.ValidSystem p (S10.walls p (J n ω)) := by
    apply ae_all_iff.mpr
    intro n
    have hg : ∀ᵐ j ∂P.map (J n), ∀ p : Bool, S10.ValidSystem p (S10.walls p j) := by
      rw [(hJ.1 n).2]
      filter_upwards [h.2.2.2.1] with j hj
      exact hj.2.2
    exact ae_of_ae_map (hJ.1 n).1.aemeasurable hg
  filter_upwards [hv, h.2.2.1 Ω P hP U J hJ] with ω hv hl
  intro m n p W hW hWU
  obtain ⟨V, hV, hWV⟩ :=
    (P209.loopsFromPortions p U _ _ (hv m p) (hv n p) (hl m n p)).1 W hW hWU
  exact ⟨V, hV, hWV, fun s => ⟨sameWall_sides hWV s, sameWall_data hWV s⟩⟩

end CriticalFK.P556

#print axioms CriticalFK.P556.resampled_wholeWalls_of
