import CriticalFK.P704Defs

/-! P1832. The start flag of the central loop is NOT seen by `P704.history`: two samples which differ only in the start flag on
the same loop have the same weight in the Palm law and the same history, except that the pool is read along another tree
(`history_start`, `palmWeight_start`). But the finite tree is rooted at this flag (`embeddedCut` starts the ring at it). -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1832
open I01

variable {k : ℕ} (y : FiniteSample k) {t u : ST1.Flag (ST4.size k)}

theorem markedLoop_start (h : (ST1.interfaceGraph (ST1.representative y.1.1).1.val (ST1.representative y.1.1).2).connectedComponentMk t =
    (ST1.interfaceGraph (ST1.representative y.1.1).1.val (ST1.representative y.1.1).2).connectedComponentMk u) :
    (markedLoop ⟨k,(y,t)⟩).loop = (markedLoop ⟨k,(y,u)⟩).loop := h

/-- All coordinates of the history except the pool agree. -/
theorem history_start (P : ℝ) (e : P704.Pool)
    (h : (markedLoop ⟨k,(y,t)⟩).loop = (markedLoop ⟨k,(y,u)⟩).loop) :
    (P704.history P ⟨k,(y,t)⟩ e).1 = (P704.history P ⟨k,(y,u)⟩ e).1 ∧
      (P704.history P ⟨k,(y,t)⟩ e).2.1 = (P704.history P ⟨k,(y,u)⟩ e).2.1 := by
  refine ⟨?_, rfl⟩
  simp only [P704.history]
  rw [h]

/-- The Palm law gives the same weight to every start on one side of the loop. -/
theorem palmWeight_start (P : ℝ) (h : (markedLoop ⟨k,(y,t)⟩).loop = (markedLoop ⟨k,(y,u)⟩).loop) (hb : t.2 = u.2) :
    palmWeight P ⟨k,(y,t)⟩ = palmWeight P ⟨k,(y,u)⟩ := by
  have hB : palmBlue ⟨k,(y,t)⟩ = palmBlue ⟨k,(y,u)⟩ := congrArg (S03.bluePerimeter (ST1.representative y.1.1)) h
  have hR : palmRed ⟨k,(y,t)⟩ = palmRed ⟨k,(y,u)⟩ := congrArg (S03.redPerimeter (ST1.representative y.1.1)) h
  simp only [palmWeight, hB, hR, hb]

end CriticalFK.P1832
