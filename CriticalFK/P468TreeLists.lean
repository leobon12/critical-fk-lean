import CriticalFK.P468NodeLine
import CriticalFK.P468TreeBeads

/-! Complete pocket lists at every alternating address. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P468
open S44 P25 MoT.S13S2 IGBlueprint.Lib

def beadLeft (s : Side) (σ : List ℕ) : ℝ := if σ = [] then -1 else s.select 0 (-1)
def beadRight (s : Side) (σ : List ℕ) : ℝ := if σ = [] then -1 else s.select (-1) 0

theorem bead_weights (s : Side) (σ : List ℕ) :
    -2 < beadLeft s σ ∧ -2 < beadRight s σ := by
  cases s <;> by_cases h : σ = [] <;> simp [beadLeft, beadRight, h, Side.select]

theorem bead_split_law (s : Side) (σ : List ℕ) :
    (cuttingTree.S (beadAddress s σ)).law = ln (beadLeft s σ) (beadRight s σ) := by
  by_cases h : σ = []
  · subst σ
    simp [beadAddress, cuttingTree, cutState, PrefixState.split, std, wl, wr, beadLeft, beadRight]
  · rw [beadAddress_split s h]
    simp only [beadSplit, std, bead_wl, bead_wr, beadLeft, beadRight, ite_eq_right h]

theorem bead_split_ok (s : Side) (σ : List ℕ) :
    (cuttingTree.S (beadAddress s σ)).ok = oks (beadLeft s σ) (beadRight s σ) := by
  by_cases h : σ = []
  · subst σ
    simp [beadAddress, cuttingTree, cutState, PrefixState.split, std, wl, wr, beadLeft, beadRight]
  · rw [beadAddress_split s h]
    simp only [beadSplit, std, bead_wl, bead_wr, beadLeft, beadRight, ite_eq_right h]

theorem bead_split_kid (s : Side) (σ : List ℕ) :
    (cuttingTree.S (beadAddress s σ)).kid = kd (beadLeft s σ) (beadRight s σ) := by
  by_cases h : σ = []
  · subst σ
    simp [beadAddress, cuttingTree, cutState, PrefixState.split, std, wl, wr, beadLeft, beadRight]
  · rw [beadAddress_split s h]
    simp only [beadSplit, std, bead_wl, bead_wr, beadLeft, beadRight, ite_eq_right h]

def PocketLists (l r : ℝ) (c : Curve) : Prop := N4_5I.Good c ∧
  ∀ s (q : Pocket), q.ofChord c → q.side = s →
    ∃ k, c ∈ slot s (pk l r s) k ∧ (pk l r s k c).dom = q.dom

theorem ae_pocketLists {l r : ℝ} (hl : -2 < l) (hr : -2 < r) :
    ∀ᵐ c ∂ln l r, PocketLists l r c := by
  have hp := ae_all_iff.2 fun s => (pk_spec hl hr s).2
  filter_upwards [ln_good hl hr, hp] with c hc hp using ⟨hc, hp⟩

def TreePockets (ω : Om) : Prop :=
  ∀ s σ, PocketLists (beadLeft s σ) (beadRight s σ) (ω (beadAddress s σ))

theorem ae_treePockets : ∀ᵐ ω ∂cuttingTree.P, TreePockets ω := by
  apply ae_all_iff.2
  intro s
  apply ae_all_iff.2
  intro σ
  haveI := fun ν => (cuttingTree_ok ν).prob
  have hp := ae_pocketLists (bead_weights s σ).1 (bead_weights s σ).2
  rw [← bead_split_law s σ] at hp
  exact (measurePreserving_eval_infinitePi (fun ν => (cuttingTree.S ν).law)
    (beadAddress s σ)).quasiMeasurePreserving.ae hp

def TreeLines (φ ψ : HField) (ω : Om) : Prop :=
  ∀ s σ, σ ≠ [] → ω ∈ cuttingTree.ex (beadAddress s σ) →
    graphPath 4 (Word.adjacent
      (wl (beadValues s (decide (Even σ.length))) (s.sign * lm4) (beadOrientation (decide (Even σ.length))))
      (wr (beadValues s (decide (Even σ.length))) (s.sign * lm4) (beadOrientation (decide (Even σ.length)))))
      (InteractingSLE.Sec7.Lemma725RefFull.dilField
        (Real.exp_pos (nodeLogScale cuttingTree (beadAddress s σ) φ ω))
        (unstdField (s.sign * lm4) (beadOrientation (decide (Even σ.length)))
          (nodeField cuttingTree (beadAddress s σ) ω ψ))) =
      (ω (beadAddress s σ)).map
        (dilation (Real.exp (nodeLogScale cuttingTree (beadAddress s σ) φ ω)))

theorem ae_treeLines (K : Kernel Om HField) [IsMarkovKernel K]
    (hK : ∀ N ω (Φ : HTest), ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂K ω =
      Complex.exp (∑' μ, cuttingTree.term Φ (cuttingInterior N) ω μ)) (φ : HField) :
    ∀ᵐ q ∂cuttingTree.P ⊗ₘ K, TreeLines φ q.2 q.1 := by
  apply ae_all_iff.2
  intro s
  apply ae_all_iff.2
  intro σ
  by_cases hσ : σ = []
  · exact ae_of_all _ fun _ hn => (hn hσ).elim
  · filter_upwards [cuttingTree_quantum_graph (beadAddress s σ) (beadSplit_fits s _)
      (beadAddress_split s hσ) K hK φ] with q hq using fun _ => hq

end CriticalFK.P468

#print axioms CriticalFK.P468.ae_treePockets
#print axioms CriticalFK.P468.ae_treeLines
