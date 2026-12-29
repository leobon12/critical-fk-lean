import CriticalFK.S17DefsExtraction

/-! The numerical closed-record interface, exposed separately so that D7.3/L7.4
provers can supply it from the owner's regularized observation arrays. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S17

def openPassageBudget {Ω O W} (E : PassageData Ω O W) (ω : Ω) (j : ℕ)
    (V : Set O) (x y : O) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (w : W j) (_ : E.available ω j w)
    (_ : range (E.draw ω j w) ⊆ V)
    (_ : dist (E.draw ω j w 0) x < ε) (_ : dist (E.draw ω j w 1) y < ε), E.cost ω j w

/-- One coarse upper envelope is bounded by a strictly finer lower envelope.
This is the actual cofinal closed-record assertion needed from D7.3/L7.4,
expressed in raw costs before any certificate or comparison is used. -/
def ProfileSandwich {Ω O W} (E : PassageData Ω O W) (ω : Ω) : Prop :=
  ∀ (K V : Set O) (x y : O) (ε : ℝ), IsCompact K → x ∈ K → y ∈ K →
    IsOpen V → K ⊆ V → 0 < ε →
    ∃ (V' : Set O) (ε' : ℝ), IsOpen V' ∧ K ⊆ V' ∧ V' ⊆ V ∧
      0 < ε' ∧ ε' < ε ∧
      limsup (fun j => openPassageBudget E ω j V x y ε) atTop ≤
        liminf (fun j => openPassageBudget E ω j V' x y ε') atTop

theorem openPassageBudget_no_walks {Ω O W} (E : PassageData Ω O W)
    (ω : Ω) (j : ℕ) (V : Set O) (x y : O) (ε : ℝ)
    (h : ∀ w, ¬ E.available ω j w) : openPassageBudget E ω j V x y ε = ∞ := by
  simp [openPassageBudget, h]

theorem constantPassage_openBudget {O : Window} (x : O) (V : Set O)
    (hx : x ∈ V) (ε : ℝ) (hε : 0 < ε) (j : ℕ) :
    openPassageBudget (constantPassage x) () j V x x ε = 0 := by
  apply le_antisymm _ bot_le
  apply iInf_le_of_le ()
  apply iInf_le_of_le trivial
  apply iInf_le_of_le (show range ((constantPassage x).draw () j ()) ⊆ V from ?_)
  · apply iInf_le_of_le (by simpa [constantPassage] using hε)
    apply iInf_le_of_le (by simpa [constantPassage] using hε)
    simp [PassageData.cost, constantPassage]
  · rintro z ⟨t, rfl⟩
    exact hx

end CriticalFK.S17
