import CriticalFK.P468TreeRegions
import CriticalFK.P468TreeCoupling

/-! One coupling for every node of the infinite alternating tree. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib
open SupercriticalConformalCovariance (IsConformalBijection)
open CriticalFK.P431 (trunk trunk_legal trunk_ready)
open scoped ENNReal Classical
namespace CriticalFK.P468
open P25 S10

theorem cutting_sum_eq (N : ℕ) (ω : Om) (Φ : HTest) :
    Complex.exp (∑' ν, cuttingTree.term Φ (cuttingInterior N) ω ν) =
      gc (cuttingTree.rg (cuttingInterior 0) ω) (cuttingTree.vf (cuttingInterior 0) ω) Φ := by
  rw [cuttingTree_ok.sum_eq (fun ν hν => by rw [cutting_leaf_vl (cutting_bd_leaf hν)]),
    cutting_rg_eq N 0, cutting_vf_eq N 0]

theorem cuttingTree_coupling {φ : ℂ → ℂ} {U : Window}
    (hφ : IsConformalBijection φ (points hWin) (points U)) (hU : BoundedDisk U)
    {c : ℝ} {F : Fld U → Layer} (hF : TwoValuedMap U c (2 * lm4) (2 * lm4) F) :
    ∃ K : Kernel Om HField, IsMarkovKernel K ∧
      (∀ N ω (Φ : HTest), ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂K ω =
        Complex.exp (∑' ν, cuttingTree.term Φ (cuttingInterior N) ω ν)) ∧
      (cuttingTree.P ⊗ₘ K).map Prod.snd = trunk.field 4 ∧
      (cuttingTree.P ⊗ₘ K).map (fun q => fU hφ c q.2) = gffLaw U (fun _ => c) ∧
      ∀ᵐ q ∂cuttingTree.P ⊗ₘ K, graphPath 4 trunk q.2 = q.1 [] ∧
        (mkL U φ c (cuttingTree.rg (cuttingInterior 0) q.1)
          (cuttingTree.vf (cuttingInterior 0) q.1)).trace = (F (fU hφ c q.2)).trace ∧
        ∀ n, CellIndex U (mkL U φ c (cuttingTree.rg (cuttingInterior 0) q.1)
          (cuttingTree.vf (cuttingInterior 0) q.1)) n →
          (mkL U φ c (cuttingTree.rg (cuttingInterior 0) q.1)
            (cuttingTree.vf (cuttingInterior 0) q.1)).label n = (F (fU hφ c q.2)).label n := by
  have h := cuttingTree_ok
  have hP := h.prob
  have hR := cuttingTree_rgn 0
  obtain ⟨K, hK, hKc, hC⟩ := hR.coupling' hφ hU c
  have hc : ∀ N ω (Φ : HTest), ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂K ω =
      Complex.exp (∑' ν, cuttingTree.term Φ (cuttingInterior N) ω ν) := by
    intro N ω Φ
    rw [cutting_sum_eq, hKc]
  have hJ := P25.joint h (show [] ∈ cuttingInterior 0 by simp [cuttingInterior]) rfl
    (cuttingTree_full 0) (cutting_sum_eq 0) K hKc
  have hf : Measurable fun q : Om × HField => (q.1 [], q.2) :=
    ((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd
  have hX : Measurable fun q : Om × HField => fU hφ c q.2 := (measurable_fU hφ c).comp measurable_snd
  have hL := hR.measL hφ c
  have hf2 : Measurable fun q : Om × HField =>
      (fU hφ c q.2, mkL U φ c (cuttingTree.rg (cuttingInterior 0) q.1)
        (cuttingTree.vf (cuttingInterior 0) q.1)) := hX.prodMk (hL.comp measurable_fst)
  refine ⟨K, hK, hc, ?_, ?_, ?_⟩
  · rw [← N37_3.paired_snd ord4.1 trunk_ready.1, ← hJ, Measure.map_map measurable_snd hf]; rfl
  · rw [← hC.2.1, Measure.map_map measurable_fst hf2]; rfl
  · have h1 := ae_of_ae_map hf2.aemeasurable
      (P25.unique U hU c (2 * lm4) (2 * lm4) criticalPm.ha criticalPm.hb
        criticalPm.hab F hF _ hC)
    have h2 := (N15_6.fieldGraph_graphPath ord4.1 trunk_ready.1).2
    rw [← hJ] at h2
    filter_upwards [h1, ae_of_ae_map hf.aemeasurable h2] with q a1 a2 using ⟨a2, a1⟩

theorem cuttingTree_node_graph (ν : Nd) {x : ℝ × ℝ} {s σ : ℝ}
    (hf : Fits x s σ) (hS : cuttingTree.S ν = std x s σ)
    (K : Kernel Om HField) [IsMarkovKernel K]
    (hK : ∀ N ω (Φ : HTest), ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂K ω =
      Complex.exp (∑' μ, cuttingTree.term Φ (cuttingInterior N) ω μ)) :
    ∀ᵐ q ∂cuttingTree.P ⊗ₘ K, NodeGraph cuttingTree ν x s σ q :=
  complete_node_graph cuttingTree_ok (cuttingInterior ν.length) ν
    (cuttingInterior_depth ν.length) (cuttingTree_full ν.length) hf hS K (hK ν.length)

end CriticalFK.P468

#print axioms CriticalFK.P468.cuttingTree_coupling
#print axioms CriticalFK.P468.cuttingTree_node_graph
