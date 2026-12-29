import CriticalFK.P468TreeQuantum
import CriticalFK.P607Cover

/-! Coupling the alternating tree with the zero boundary Gaussian field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P607
open P468 P25 IGBlueprint.Lib
open P431 (trunk trunk_ready)

theorem raw_coupling : ∃ K : Kernel Om HField, IsMarkovKernel K ∧
    (∀ N ω (Φ : HTest), ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂K ω =
      Complex.exp (∑' ν, cuttingTree.term Φ (cuttingInterior N) ω ν)) ∧
    (cuttingTree.P ⊗ₘ K).map Prod.snd = gffLaw hWin (fun _ => 0) ∧
    ∀ᵐ q ∂cuttingTree.P ⊗ₘ K, S44.line q.2 = q.1 [] := by
  have h := cuttingTree_ok
  have hP := h.prob
  have hR := cuttingTree_rgn 0
  obtain ⟨B,hB⟩ := hR.bd
  obtain ⟨K,hK,hKc⟩ := exists_kernel (fun ω => ⟨hR.op ω,hR.sub ω⟩)
    (fun ω => hR.mm.comp measurable_prodMk_left) hB hR.mgc
  have hc : ∀ N ω (Φ : HTest), ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂K ω =
      Complex.exp (∑' ν, cuttingTree.term Φ (cuttingInterior N) ω ν) := by
    intro N ω Φ
    rw [cutting_sum_eq, hKc]; rfl
  have hJ := P25.joint h (show [] ∈ cuttingInterior 0 by simp [cuttingInterior]) rfl
    (cuttingTree_full 0) (cutting_sum_eq 0) K hKc
  have hf : Measurable fun q : Om × HField => (q.1 [],q.2) :=
    ((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd
  refine ⟨K,hK,hc,?_,?_⟩
  · have he : trunk.field 4 = gffLaw hWin (fun _ => 0) := by
      apply N15_6.gffLaw_congr
      intro z hz
      simpa [hl, hr, two] using mean_adj (-1) (-1) hz
    rw [← he, ← N37_3.paired_snd ord4.1 trunk_ready.1,
      ← hJ, Measure.map_map measurable_snd hf]
    rfl
  · have hg := (N15_6.fieldGraph_graphPath ord4.1 trunk_ready.1).2
    rw [← hJ] at hg
    exact ae_of_ae_map hf.aemeasurable hg

end CriticalFK.P607
#print axioms CriticalFK.P607.raw_coupling
