import CriticalFK.P468TreeTail

/-! The field and its two-valued set after a finite prefix of admissible cuts. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib
open SupercriticalConformalCovariance (IsConformalBijection)
open CriticalFK.P431 (trunk trunk_legal trunk_ready)
open scoped ENNReal Classical
namespace CriticalFK.P468
open P25 S10

theorem TailTyped.joint {T : Tr} {p : Pm} {τ : Nd → Ty} {N : ℕ} {B : ℝ}
    (hT : TailTyped T p τ N) (h : T.Ok B) (h0 : T.x0 = (0, 0))
    (hni : ∀ ν, ∀ᵐ c ∂(T.S ν).law, NI H ((T.S ν).reg c))
    (hrt : T.S [] = std (0, 0) 0 1) {φ : ℂ → ℂ} {U : Window}
    (hφ : IsConformalBijection φ (points hWin) (points U)) (hU : BoundedDisk U)
    {c : ℝ} {F : Fld U → Layer} (hF : TwoValuedMap U c p.a p.b F) :
    ∃ Q : Measure (Om × HField), IsProbabilityMeasure Q ∧ Q.map Prod.fst = T.P ∧
      Q.map Prod.snd = trunk.field 4 ∧
      Q.map (fun q => fU hφ c q.2) = gffLaw U (fun _ => c) ∧
      ∀ᵐ q ∂Q, graphPath 4 trunk q.2 = q.1 [] ∧
        (F (fU hφ c q.2)).trace =
          (mkL U φ c (T.rg (tailInterior p τ N) q.1) (T.vf (tailInterior p τ N) q.1)).trace := by
  have hP := h.prob
  have hR := hT.rgn h h0 hni
  obtain ⟨K, hK, hKc, hC⟩ := hR.coupling' hφ hU c
  have hA : [] ∈ tailInterior p τ N := by simp [tailInterior]
  have hJ := P25.joint h hA hrt (hT.full h)
    (fun ω Φ => h.sum_eq (fun ν hν => by rw [(hT.leaf_vl hν).2.2]) Φ) K hKc
  have hf : Measurable fun q : Om × HField => (q.1 [], q.2) :=
    ((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have i2 : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  have hX : Measurable fun q : Om × HField => fU hφ c q.2 := (measurable_fU hφ c).comp measurable_snd
  have hL := hR.measL hφ c
  have hf2 : Measurable fun q : Om × HField =>
      (fU hφ c q.2, mkL U φ c (T.rg (tailInterior p τ N) q.1) (T.vf (tailInterior p τ N) q.1)) :=
    hX.prodMk (hL.comp measurable_fst)
  refine ⟨T.P ⊗ₘ K, inferInstance, Measure.fst_compProd T.P K, ?_, ?_, ?_⟩
  · rw [← N37_3.paired_snd ord4.1 trunk_ready.1, ← hJ, Measure.map_map measurable_snd hf]; rfl
  · rw [← hC.2.1, Measure.map_map measurable_fst hf2]; rfl
  · have h1 := ae_of_ae_map hf2.aemeasurable
      (P25.unique U hU c p.a p.b p.ha p.hb p.hab F hF _ hC)
    have h2 := (N15_6.fieldGraph_graphPath ord4.1 trunk_ready.1).2
    rw [← hJ] at h2
    filter_upwards [h1, ae_of_ae_map hf.aemeasurable h2] with q a1 a2 using ⟨a2, a1.1.symm⟩

end CriticalFK.P468

#print axioms CriticalFK.P468.TailTyped.joint
