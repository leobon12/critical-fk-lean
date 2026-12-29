import CriticalFK.P607Coupling
import CriticalFK.P607LineScale

/-! All rescaled line identities on a single event of full measure. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P607
open S44 P468 P467 P25
open InteractingSLE.Sec7.Lemma725RefFull (dilField)

def RawLines (x : Duo) (ω : Om) : Prop :=
  S44.line x.2 = ω [] ∧ ∀ (ν : Nd) (s : Side) (e : Bool),
    cutState ν = .bead s e → ω ∈ cuttingTree.ex ν →
    graphPath 4 (Word.adjacent (wl (beadValues s e) (s.sign * lm4) (beadOrientation e))
      (wr (beadValues s e) (s.sign * lm4) (beadOrientation e)))
      (dilField (Real.exp_pos (nodeLogScale cuttingTree ν x.1 ω))
        (unstdField (s.sign * lm4) (beadOrientation e) (nodeField cuttingTree ν ω x.2))) =
      (ω ν).map (dilation (Real.exp (nodeLogScale cuttingTree ν x.1 ω)))

theorem ae_rawLines (K : Kernel Om HField) [IsMarkovKernel K]
    (hK : ∀ N ω (Φ : HTest), ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂K ω =
      Complex.exp (∑' ν, cuttingTree.term Φ (cuttingInterior N) ω ν))
    (hroot : ∀ᵐ q ∂cuttingTree.P ⊗ₘ K, S44.line q.2 = q.1 []) (h : HField) :
    ∀ᵐ q ∂cuttingTree.P ⊗ₘ K, RawLines (h,q.2) q.1 := by
  have h1 : ∀ ν s e, ∀ᵐ q ∂cuttingTree.P ⊗ₘ K,
      cutState ν = .bead s e → q.1 ∈ cuttingTree.ex ν →
      graphPath 4 (Word.adjacent (wl (beadValues s e) (s.sign * lm4) (beadOrientation e))
        (wr (beadValues s e) (s.sign * lm4) (beadOrientation e)))
        (dilField (Real.exp_pos (nodeLogScale cuttingTree ν h q.1))
          (unstdField (s.sign * lm4) (beadOrientation e) (nodeField cuttingTree ν q.1 q.2))) =
        (q.1 ν).map (dilation (Real.exp (nodeLogScale cuttingTree ν h q.1))) := by
    intro ν s e
    by_cases hs : cutState ν = .bead s e
    · have he : cuttingTree.S ν = beadSplit s e := by simp [cuttingTree,hs,PrefixState.split]
      exact (cuttingTree_quantum_graph ν (beadSplit_fits s e) he K hK h).mono
        fun q hq _ => hq
    · exact ae_of_all _ fun _ h => (hs h).elim
  filter_upwards [hroot, ae_all_iff.2 fun ν => ae_all_iff.2 fun s => ae_all_iff.2 (h1 ν s)]
    with q h0 h1
  exact ⟨h0,h1⟩

end CriticalFK.P607
#print axioms CriticalFK.P607.ae_rawLines
