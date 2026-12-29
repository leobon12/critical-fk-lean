import CriticalFK.ST3Joint
import CriticalFK.S03DefsUnits
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! P527: the joint bridge of p. 211 on one probability space. Area, loops and mesh converge almost
surely, the compact graph converges in probability, all to coordinates of ONE limit: then the joint
laws converge weakly. Along a subsequence everything converges almost surely; bounded convergence. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace CriticalFK.P527

/-- Convergence of the four coordinates is convergence of the joint state with its mesh. -/
theorem joint_tendsto {X : ℕ → ST3.JointWithMesh} {Y : ST3.JointWithMesh}
    (ha : Tendsto (fun j => ST3.jointArea (X j).1) atTop (𝓝 (ST3.jointArea Y.1)))
    (hg : Tendsto (fun j => ST3.jointGraph (X j).1) atTop (𝓝 (ST3.jointGraph Y.1)))
    (hl : Tendsto (fun j => ST3.jointLoops (X j).1) atTop (𝓝 (ST3.jointLoops Y.1)))
    (hm : Tendsto (fun j => (X j).2) atTop (𝓝 Y.2)) : Tendsto X atTop (𝓝 Y) :=
  (ha.prodMk_nhds (hg.prodMk_nhds hl)).prodMk_nhds hm

theorem joint_weakLimit {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ST3.JointWithMesh) (Y : Ω → ST3.JointWithMesh)
    (hX : ∀ j, Measurable (X j)) (hY : Measurable Y)
    (ha : ∀ᵐ ω ∂μ, Tendsto (fun j => ST3.jointArea (X j ω).1) atTop (𝓝 (ST3.jointArea (Y ω).1)))
    (hl : ∀ᵐ ω ∂μ, Tendsto (fun j => ST3.jointLoops (X j ω).1) atTop (𝓝 (ST3.jointLoops (Y ω).1)))
    (hm : ∀ᵐ ω ∂μ, Tendsto (fun j => (X j ω).2) atTop (𝓝 (Y ω).2))
    (hg : TendstoInMeasure μ (fun j ω => ST3.jointGraph (X j ω).1) atTop
      (fun ω => ST3.jointGraph (Y ω).1)) :
    S03.WeakLimit (fun j => μ.map (X j)) (μ.map Y) := by
  refine ⟨fun j => inferInstance, inferInstance, fun f => ?_⟩
  have hf : Measurable f := f.continuous.measurable
  simp only [integral_map (hX _).aemeasurable hf.aestronglyMeasurable,
    integral_map hY.aemeasurable hf.aestronglyMeasurable]
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms, hms, hae⟩ := TendstoInMeasure.exists_seq_tendsto_ae
    (f := fun k ω => ST3.jointGraph (X (ns k) ω).1) (g := fun ω => ST3.jointGraph (Y ω).1)
    (fun ε hε => (hg ε hε).comp hns)
  refine ⟨ms, tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun k => (hf.comp (hX _)).aestronglyMeasurable) (integrable_const _)
    (fun k => ae_of_all _ fun ω => f.norm_coe_le_norm _) ?_⟩
  have hs : Tendsto (fun k => ns (ms k)) atTop atTop := hns.comp hms.tendsto_atTop
  filter_upwards [ha, hl, hm, hae] with ω h1 h2 h3 h4
  exact (f.continuous.tendsto _).comp
    (joint_tendsto (h1.comp hs) h4 (h2.comp hs) (h3.comp hs))

#print axioms joint_weakLimit
end CriticalFK.P527
