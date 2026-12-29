import CriticalFK.P1548Plan

/-! P2147: repaired text of `P1548.Gap13`. A number in the block J which is no request of the list is seen by no row (`rows_pad`), but `ReadsAll` asks for a request there (`reads_lt`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2147
open I01 P598 P1548 P1995
open K13 (Data IsExploration jointInput)

/-- **Repaired text**: the block consists of requests of the list. -/
def Gap13 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (y : RawSurfaceData Ω), IsSurface .free y → ∀ q, IsExploration q (inputLaw y) → ∀ (K : Set ℂ) (W : Window), IsCompact K → K ⊆ points W →
  Pairs y q fun ω r => ∀ᵐ u ∂mosaicMarkLaw, ∀ e J, Good .marks y K (points W) e (ω,u) → Tidy e.1 J → (∀ i ∈ J, i < (mosaicRequests e.1.key.requests).length) → Airy y e.1.key.requests J (ω,u) →
    ∃ π, ReadsAll r.1.1 e.1.key.requests u J π ∧ Fits r π ∧ Within W r π

/-- What is read is a request of the list. -/
theorem reads_lt {v : SurfaceInput} {q : MosaicRequests} {m : MosaicMarks} {n : ℕ} {P : Part} (h : Reads v q m n P) : n < q.length := by
  cases P with
  | sweep a e f => obtain ⟨_,_,_,h,-⟩ := h; exact (List.getElem?_eq_some_iff.1 h).1
  | rest a e => obtain ⟨_,_,h,-⟩ := h; exact (List.getElem?_eq_some_iff.1 h).1
  | bridge a i => obtain ⟨_,_,h,-⟩ := h; exact (List.getElem?_eq_some_iff.1 h).1
  | slice a i e f => obtain ⟨_,_,_,_,h,-⟩ := h; exact (List.getElem?_eq_some_iff.1 h).1
  | central e f => obtain ⟨_,_,h,-⟩ := h; exact (List.getElem?_eq_some_iff.1 h).1

/-- So the conclusion of `P1548.Gap13` is false for a block with a number which is no request. -/
theorem no_reading {v : SurfaceInput} {h : ℕ} {m : MosaicMarks} {J : List ℕ} {n : ℕ} (hn : n ∈ J) (h1 : (mosaicRequests h).length ≤ n) (π : List Part) : ¬ ReadsAll v h m J π := by
  intro H
  unfold ReadsAll at H
  induction H with
  | nil => cases hn
  | cons h2 _ ih => rcases List.mem_cons.1 hn with rfl | hn
                    · exact absurd (reads_lt h2) (not_lt.2 h1)
                    · exact ih hn

/-- **The rows of a block do not see such a number.** -/
theorem rows_pad (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (J : List ℕ) {n : ℕ} (h1 : (mosaicRequests h).length ≤ n) :
    (finiteChartCode x P h m [J ++ [n]]).rows = (finiteChartCode x P h m [J]).rows := by
  have e : (mosaicRequests h)[n]? = none := List.getElem?_eq_none h1
  have e1 : (finiteMosaicPieces x P h m)[n]? = none := by simp [finiteMosaicPieces, List.getElem?_zipIdx, e]
  have e2 : pieceRows h n = [] := by unfold pieceRows; rw [e]
  have i0 : ∀ o y, chartInterface x P h m (n,o,y) = [] := fun o y => by unfold chartInterface; rw [e1]
  have t0 : ∀ s o y rev, transportValues (chartInterface x P h m s) (chartInterface x P h m (n,o,y)) rev = [] := fun s o y rev => by simp [i0, transportValues]
  have t1 : ∀ t o y rev, transportValues (chartInterface x P h m (n,o,y)) (chartInterface x P h m t) rev = [] := fun t o y rev => by simp [i0, transportValues]
  have z : ∀ l : List BoundaryPort, l.flatMap (fun _ => ([] : List SlotRowQuery)) = [] := fun l => List.flatMap_eq_nil_iff.2 fun _ _ => rfl
  simp only [finiteChartCode, List.map_cons, List.map_nil, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, e2, transportRows, piecePorts, t0, t1, List.append_nil, List.length_nil, List.range_zero, z]

end CriticalFK.P2147
#print axioms CriticalFK.P2147.rows_pad
#print axioms CriticalFK.P2147.no_reading
