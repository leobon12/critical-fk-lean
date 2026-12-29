import CriticalFK.P1989Whole
import CriticalFK.P1989Slice
import CriticalFK.P965Assembly

/-! P1989: **the ports of a regular sequence of charts settle** (`P1893.Gap9`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1989
open I01 S08 P965 P873 P872 P865 P1514 P1649
open P1981 (Env)

variable {c : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample}

/-- An interface of an unknown number. -/
theorem lab_none (i : ℕ) (b : Bool) (k j : ℕ) (hi : (mosaicRequests c.key.requests)[i]? = none) : lab c Q M X i b k j = [] := by
  have : chartInterface (X j) (Q j) c.key.requests (M j) (i, b, k) = [] := by
    have hget : (finiteMosaicPieces (X j) (Q j) c.key.requests (M j))[i]? = none := by
      simp only [finiteMosaicPieces, List.getElem?_map, List.getElem?_zipIdx, hi, Option.map_none]
    unfold chartInterface
    dsimp only
    rw [hget]
  rw [lab, this]; rfl

/-- **Every interface is good.** -/
theorem port (E : Env c Q M X) (i : ℕ) (b : Bool) (k : ℕ) : Okay c Q M X (lab c Q M X i b k) := by
  cases hi : (mosaicRequests c.key.requests)[i]? with
  | none => exact (Good.nil.congr (.of_forall fun j => lab_none i b k j hi)).okay
  | some r =>
    cases b
    · cases r with
      | fresh a => exact (Good.nil.congr (.of_forall fun j => by rw [lab, P1647.interface_eq _ _ hi]; rfl)).okay
      | central a b => exact (Good.nil.congr (.of_forall fun j => by rw [lab, P1647.interface_eq _ _ hi]; rfl)).okay
      | sweep n t u => exact (sweep E hi false k).okay
      | terminal n t => exact terminal E hi k
      | bridge n ε => exact (jump_in E hi rfl k).okay
      | face n ε => exact (jump_in E hi rfl k).okay
      | chunk n ε t u => exact (jump_in E hi rfl k).okay
    · refine Good.okay ?_
      have quiet : r.isSweep = false → r.isChunk = false → Good c Q M X (lab c Q M X i true k) := fun h1 h2 =>
        Good.nil.congr (.of_forall fun j => by
          rw [lab, P965.quiet_port fun r' hr' => by cases hi.symm.trans hr'; exact ⟨h1, h2⟩]; rfl)
      have ring : isRing r = true → Good c Q M X (lab c Q M X i true k) := fun hr => by
        rcases k with - | - | k
        · exact outer E hi hr
        · exact inner E hi hr
        · refine Good.nil.congr ((legal_at E hi).mono fun j hv => ?_)
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h1⟩ := P1648.face_read hi hr hv
          rw [lab, h1]; rfl
      cases r with
      | fresh a => exact quiet rfl rfl
      | central a b => exact central E hi k
      | sweep n t u => exact sweep E hi true k
      | terminal n t => exact quiet rfl rfl
      | bridge n ε => exact quiet rfl rfl
      | face n ε => exact ring rfl
      | chunk n ε t u => exact ring rfl

/-- **`P1893.Gap9`**: the ports of a regular sequence settle. -/
theorem Gap9_of : CriticalFK.P1893.Gap9 := by
  intro c hc Q M X F L
  have E : Env c Q M X := ⟨hc, F, L⟩
  refine signature_settles (c := c) (Q := Q) (M := M) (X := X) (bs := fun j => portLabels (X j) (Q j) c.key.requests (M j))
    (k := (chartPorts c.key.requests true ++ chartPorts c.key.requests false).length)
    (fun j => by simp only [portLabels, List.length_map]) fun r _ => ?_
  cases hr : (chartPorts c.key.requests true ++ chartPorts c.key.requests false)[r]? with
  | none => exact (Good.nil.congr (.of_forall fun j => by simp only [portLabels, List.getElem?_map, hr]; rfl)).okay
  | some a => exact (port E a.1 a.2.1 a.2.2).congr (.of_forall fun j => by simp only [portLabels, List.getElem?_map, hr]; rfl)

end CriticalFK.P1989
#print axioms CriticalFK.P1989.Gap9_of
