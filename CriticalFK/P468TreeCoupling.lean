import CriticalFK.P468TreeGraph
import CriticalFK.P468TreePrefix

/-! A completed cutting tree, retaining its conditional field kernel. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib
open SupercriticalConformalCovariance (IsConformalBijection)
open CriticalFK.P431 (trunk trunk_legal trunk_ready)
open scoped ENNReal Classical
namespace CriticalFK.P468
open P25 S10

theorem TailTyped.coupling {T : Tr} {p : Pm} {τ : Nd → Ty} {N : ℕ} {B : ℝ}
    (hT : TailTyped T p τ N) (h : T.Ok B) (h0 : T.x0 = (0, 0))
    (hni : ∀ ν, ∀ᵐ c ∂(T.S ν).law, NI H ((T.S ν).reg c))
    (hrt : T.S [] = std (0, 0) 0 1) {φ : ℂ → ℂ} {U : Window}
    (hφ : IsConformalBijection φ (points hWin) (points U)) (hU : BoundedDisk U)
    {c : ℝ} {F : Fld U → Layer} (hF : TwoValuedMap U c p.a p.b F) :
    ∃ K : Kernel Om HField, IsMarkovKernel K ∧
      (∀ ω (Φ : HTest), ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂K ω =
        Complex.exp (∑' ν, T.term Φ (tailInterior p τ N) ω ν)) ∧
      (T.P ⊗ₘ K).map Prod.snd = trunk.field 4 ∧
      (T.P ⊗ₘ K).map (fun q => fU hφ c q.2) = gffLaw U (fun _ => c) ∧
      ∀ᵐ q ∂T.P ⊗ₘ K, graphPath 4 trunk q.2 = q.1 [] ∧
        (mkL U φ c (T.rg (tailInterior p τ N) q.1) (T.vf (tailInterior p τ N) q.1)).trace =
          (F (fU hφ c q.2)).trace ∧
        ∀ n, CellIndex U (mkL U φ c (T.rg (tailInterior p τ N) q.1)
          (T.vf (tailInterior p τ N) q.1)) n →
          (mkL U φ c (T.rg (tailInterior p τ N) q.1) (T.vf (tailInterior p τ N) q.1)).label n =
            (F (fU hφ c q.2)).label n := by
  have hP := h.prob
  have hR := hT.rgn h h0 hni
  obtain ⟨K, hK, hKc, hC⟩ := hR.coupling' hφ hU c
  have hA : [] ∈ tailInterior p τ N := by simp [tailInterior]
  have hs := fun ω Φ => h.sum_eq (A := tailInterior p τ N) (ω := ω)
    (fun ν hν => by rw [(hT.leaf_vl hν).2.2]) Φ
  have hJ := P25.joint h hA hrt (hT.full h) hs K hKc
  have hf : Measurable fun q : Om × HField => (q.1 [], q.2) :=
    ((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd
  have hX : Measurable fun q : Om × HField => fU hφ c q.2 := (measurable_fU hφ c).comp measurable_snd
  have hL := hR.measL hφ c
  have hf2 : Measurable fun q : Om × HField =>
      (fU hφ c q.2, mkL U φ c (T.rg (tailInterior p τ N) q.1) (T.vf (tailInterior p τ N) q.1)) :=
    hX.prodMk (hL.comp measurable_fst)
  refine ⟨K, hK, ?_, ?_, ?_, ?_⟩
  · intro ω Φ
    rw [hKc, hs]
  · rw [← N37_3.paired_snd ord4.1 trunk_ready.1, ← hJ, Measure.map_map measurable_snd hf]; rfl
  · rw [← hC.2.1, Measure.map_map measurable_fst hf2]; rfl
  · have h1 := ae_of_ae_map hf2.aemeasurable
      (P25.unique U hU c p.a p.b p.ha p.hb p.hab F hF _ hC)
    have h2 := (N15_6.fieldGraph_graphPath ord4.1 trunk_ready.1).2
    rw [← hJ] at h2
    filter_upwards [h1, ae_of_ae_map hf.aemeasurable h2] with q a1 a2 using ⟨a2, a1⟩

theorem tailInterior_depth {p : Pm} {τ : Nd → Ty} {N d : ℕ} (hd : d ≤ N) :
    {ν : Nd | ν.length ≤ d} ⊆ tailInterior p τ N := by
  intro ν hν hh
  exact (not_lt_of_ge (hν.trans hd)) hh.1

theorem TailTyped.node_graph {T : Tr} {p : Pm} {τ : Nd → Ty} {N : ℕ} {B : ℝ}
    (hT : TailTyped T p τ N) (h : T.Ok B) {ν : Nd} (hν : ν.length ≤ N)
    {x : ℝ × ℝ} {s σ : ℝ} (hf : Fits x s σ) (hS : T.S ν = std x s σ)
    (K : Kernel Om HField) [IsMarkovKernel K]
    (hK : ∀ ω (Φ : HTest), ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂K ω =
      Complex.exp (∑' μ, T.term Φ (tailInterior p τ N) ω μ)) :
    ∀ᵐ q ∂T.P ⊗ₘ K, NodeGraph T ν x s σ q :=
  complete_node_graph h _ ν (tailInterior_depth hν) (hT.full h) hf hS K hK

end CriticalFK.P468

#print axioms CriticalFK.P468.TailTyped.coupling
#print axioms CriticalFK.P468.TailTyped.node_graph
