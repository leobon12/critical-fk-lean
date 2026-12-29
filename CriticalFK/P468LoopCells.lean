import CriticalFK.P468LoopChart
import CriticalFK.P468Terminal
import CriticalFK.P468TreeCells
import CriticalFK.S44StatementsMap

/-! The terminal cells of the completed tree are the cells of the fixed signed layer. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P468
open P25

def completedLayer (ω : Om) : S10.Layer :=
  mkL dWin loopCoord 0 (cuttingTree.rg (cuttingInterior 0) ω)
    (cuttingTree.vf (cuttingInterior 0) ω)

def LoopMatch (ω : Om) (ψ : HField) : Prop :=
  S44.line ψ = ω [] ∧ (completedLayer ω).trace = (S44.loopLayer ψ).trace ∧
    ∀ n, S10.CellIndex dWin (completedLayer ω) n →
      (completedLayer ω).label n = (S44.loopLayer ψ).label n

theorem loop_coupling : ∃ K : Kernel Om HField, IsMarkovKernel K ∧
    (∀ N ω (Φ : HTest), ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂K ω =
      Complex.exp (∑' ν, cuttingTree.term Φ (cuttingInterior N) ω ν)) ∧
    (cuttingTree.P ⊗ₘ K).map Prod.snd = S44.zeroLaw ∧
    ∀ᵐ q ∂cuttingTree.P ⊗ₘ K, LoopMatch q.1 q.2 := by
  obtain ⟨K, hK, hc, hs, _, he⟩ := cuttingTree_coupling loopCoord_conf P201.bd_dWin loop_twoValued
  refine ⟨K, hK, hc, ?_, ?_⟩
  · apply hs.trans
    apply N15_6.gffLaw_congr
    intro z hz
    rw [N9_5Fin.mean_adj 4 (-1) (-1) hz]
    simp [N9_5Fin.two]
  · filter_upwards [he] with q hq
    simpa only [LoopMatch, completedLayer, S44.line, S44.loopLayer, loop_fU] using hq

theorem loop_cell_eq {ω : Om} {ψ : HField} (hm : LoopMatch ω ψ) {n : ℕ}
    (hn : S10.CellIndex dWin (S44.loopLayer ψ) n) :
    ∃ ν, cuttingTree.bd (cuttingInterior 0) ω ν ∧
      S44.filling ψ n = V (cuttingTree.ch ν ω) := by
  have hi := (cell_congr hm.2.1 n).1.mpr hn
  obtain ⟨ν, hν, he, _⟩ := layer_cell loopCoord_conf cuttingTree_ok (cuttingInterior 0) ω 0 hi
  refine ⟨ν, hν, ?_⟩
  unfold S44.filling
  rw [← (cell_congr hm.2.1 n).2, completedLayer, he, toHalf_image (cuttingTree_ok.gd ν ω).V_sub]

theorem even_old_loop {ω : Om} {ψ : HField} (hm : LoopMatch ω ψ)
    {s : Side} {σ : List ℕ} (hσ : σ ≠ []) (he : Even σ.length) {k : ℕ}
    (ho : ω ∈ cuttingTree.ex ((s, k) :: beadAddress s σ)) :
    ∃ n, S10.CellIndex dWin (S44.loopLayer ψ) n ∧
      S44.filling ψ n = V (cuttingTree.ch ((s, k) :: beadAddress s σ) ω) ∧
      (S44.loopLayer ψ).label n = s.sign * (2 * lm4) := by
  obtain ⟨n, hn, hd, hl⟩ := even_old_layer_cell loopCoord_conf ω 0 s hσ he k ho
  refine ⟨n, (cell_congr hm.2.1 n).1.mp hn, ?_, ?_⟩
  · unfold S44.filling
    rw [← (cell_congr hm.2.1 n).2, completedLayer, hd, toHalf_image (cuttingTree_ok.gd _ ω).V_sub]
  · rw [← hm.2.2 n hn, completedLayer, hl, zero_add]

theorem pt_frontier_cs (ω : Om) (ν : Nd) {z : ℂ} :
    pt z ∈ frontier (cuttingTree.cs ν ω) ↔ z ∈ frontier (V (cuttingTree.ch ν ω)) := by
  change z ∈ pt ⁻¹' frontier (cuttingTree.cs ν ω) ↔ _
  have hf : pt ⁻¹' frontier (cuttingTree.cs ν ω) = frontier (pt ⁻¹' cuttingTree.cs ν ω) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_frontier_eq_frontier_preimage
      OnePoint.continuous_coe _
  rw [hf, cuttingTree_ok.cs_eq]
  have he : pt ⁻¹' (pt '' V (cuttingTree.ch ν ω)) = V (cuttingTree.ch ν ω) :=
    Set.preimage_image_eq _ OnePoint.coe_injective
  rw [he]

end CriticalFK.P468

#print axioms CriticalFK.P468.loop_coupling
#print axioms CriticalFK.P468.loop_cell_eq
#print axioms CriticalFK.P468.even_old_loop
