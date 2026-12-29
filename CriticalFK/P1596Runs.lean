import CriticalFK.P1596Words
import CriticalFK.P659

/-! P1596: the runs of the central ring are the runs of the word of the cut. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1596
open I01 S03 P659

theorem central_runs (hr : S03.U3_ring) (x : PalmSample) (hb : x.2.2.2 = false) :
    P1302.centralRuns x = wordRuns (readCode x).2.1 ∧ (readCode x).1 = (palmBlue x, palmRed x) := by
  obtain ⟨q, hq'⟩ : ∃ q : RingWord (palmBlue x) (palmRed x) × (Disk (palmBlue x) × Disk (palmRed x)),
      selectedCut (markedLoop x) (palmBlue x) (palmRed x) = some q :=
    P85.selected_exists hr (m := markedLoop x) hb rfl rfl
  have hex : ∃ e, RingInOriginal (markedLoop x) q.1 q.2.1 q.2.2 e :=
    P505.ringInOriginal_of_cut (P85.selected_spec hq')
  rw [readCode_of_selected hq']
  refine ⟨?_, rfl⟩
  have hp : (⟨(centralPanel x).length, (centralPanel x).baseIndex⟩ : Σ n, Fin n → ℕ) =
      ⟨palmBlue x + palmRed x, fun i => blues q.1 i - 1⟩ := by
    unfold centralPanel
    dsimp only
    rw [hq']
    dsimp only
    exact congrArg (fun r : RingPanel (ST1.representative x.2.1.1.1) => (⟨r.length, r.baseIndex⟩ : Σ n, Fin n → ℕ))
      (dite_eq_left hex)
  exact congrArg (fun p : Σ n, Fin n → ℕ => (List.range (palmBlue x)).map fun j =>
    ((List.finRange p.1).filter fun i => p.2 i = j).length - 1) hp

end CriticalFK.P1596
