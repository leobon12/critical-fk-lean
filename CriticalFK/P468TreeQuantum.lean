import CriticalFK.P468TreeDilation
import CriticalFK.P468InfiniteCoupling
import CriticalFK.P282Median
import MoT.S05M6

/-! The median normalization is known from the quantum field and earlier cuts. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P468
open P25 P25.Tr IGBlueprint.Lib
open InteractingSLE.Sec7.Lemma725RefFull (dilField)

def nodeQuantum (T : Tr) (ν : Nd) (ω : Om) (h : HField) : HField :=
  chg 2 hWin (localCoord (T.ch ν ω)) h

theorem measurable_nodeQuantum {T : Tr} {B : ℝ} (hT : T.Ok B) (ν : Nd) :
    Measurable fun q : Om × HField => nodeQuantum T ν q.1 q.2 := by
  have h := S05M6.measurable_chg_family (Ω := Om) 2 (U := hWin) (V := hWin)
    (F := fun ω => localCoord (T.ch ν ω))
    (fun ω => ⟨(hT.gd ν ω).diff, (hT.gd ν ω).injOn,
      fun z hz => ((hT.gd ν ω).coe hz).1⟩)
    (fun z hz => Lib.N34_4.OfChordMeas.measurable_value.comp (hT.mch ν z hz))
  exact h.comp measurable_swap

def nodeLogScale (T : Tr) (ν : Nd) (φ : HField) (ω : Om) : ℝ :=
  -Real.log (if P282.Mass 2 (nodeQuantum T ν ω φ)
    then S41.medianRadius 2 (nodeQuantum T ν ω φ) else 1)

theorem measurable_nodeLogScale {T : Tr} {B : ℝ} (hT : T.Ok B) (ν : Nd) :
    Measurable fun q : Om × HField => nodeLogScale T ν q.2 q.1 :=
  (Real.measurable_log.comp ((P282.measurable_median 2).comp
    (measurable_nodeQuantum hT ν))).neg

theorem measurable_nodeLogScale_fixed {T : Tr} {B : ℝ} (hT : T.Ok B) (ν : Nd)
    (φ : HField) : Measurable (nodeLogScale T ν φ) := by
  have hm : Measurable (fun q : Om × HField => nodeLogScale T ν q.2 q.1) :=
    measurable_nodeLogScale (T := T) (B := B) hT ν
  have hi : Measurable (fun ω : Om => (ω, φ)) := measurable_id.prodMk measurable_const
  have hc := hm.comp hi
  exact hc

theorem nodeLogScale_update (T : Tr) (ν : Nd) (φ : HField) (ω : Om) (c : Curve) :
    nodeLogScale T ν φ (Function.update ω ν c) = nodeLogScale T ν φ ω := by
  have he : T.ch ν (Function.update ω ν c) = T.ch ν ω := (Tr.agree (T := T)
    (ν := ν) (ω := Function.update ω ν c) (ω' := ω)
    (fun κ hκ => Function.update_of_ne (fun e : κ = ν => by
      subst κ; exact (lt_irrefl _ hκ)) c ω)).1
  simp only [nodeLogScale, nodeQuantum, he]
  rfl

theorem nodeLogScale_record (T : Tr) (ν : Nd) (φ : HField) (ω : Om) :
    nodeLogScale T ν φ (cutRecord ν.length ω) = nodeLogScale T ν φ ω := by
  simp only [nodeLogScale, nodeQuantum, (cutRecord_node (T := T) (ν := ν) le_rfl ω).1]
  rfl

theorem nodeLogScale_mass {T : Tr} {ν : Nd} {φ : HField} {ω : Om}
    (h : P282.Mass 2 (nodeQuantum T ν ω φ)) :
    Real.exp (nodeLogScale T ν φ ω) = (S41.medianRadius 2 (nodeQuantum T ν ω φ))⁻¹ := by
  rw [nodeLogScale, ite_eq_left h, Real.exp_neg, Real.exp_log (P282.median_pos le_rfl h)]

theorem cuttingTree_quantum_graph (ν : Nd) {x : ℝ × ℝ} {s σ : ℝ}
    (hf : Fits x s σ) (hS : cuttingTree.S ν = std x s σ)
    (K : Kernel Om HField) [IsMarkovKernel K]
    (hK : ∀ N ω (Φ : HTest), ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂K ω =
      Complex.exp (∑' μ, cuttingTree.term Φ (cuttingInterior N) ω μ)) (φ : HField) :
    ∀ᵐ q ∂cuttingTree.P ⊗ₘ K, q.1 ∈ cuttingTree.ex ν →
      graphPath 4 (Word.adjacent (wl x s σ) (wr x s σ))
        (dilField (Real.exp_pos (nodeLogScale cuttingTree ν φ q.1))
          (unstdField s σ (nodeField cuttingTree ν q.1 q.2))) =
        (q.1 ν).map (dilation (Real.exp (nodeLogScale cuttingTree ν φ q.1))) := by
  have hm : Measurable (nodeLogScale cuttingTree ν φ) :=
    measurable_nodeLogScale_fixed cuttingTree_ok ν φ
  exact complete_node_dil_graph (T := cuttingTree) cuttingTree_ok (cuttingInterior ν.length) ν
    (cuttingInterior_depth ν.length) (cuttingTree_full ν.length) hf hS K (hK ν.length)
    hm
    (nodeLogScale_update cuttingTree ν φ) (nodeLogScale_record cuttingTree ν φ)

end CriticalFK.P468

#print axioms CriticalFK.P468.cuttingTree_quantum_graph
