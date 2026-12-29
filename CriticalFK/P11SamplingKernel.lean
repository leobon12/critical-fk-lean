import MoT.Pf.S17_N7a
import MoT.S27F2A
import MoT.S04C3B
import Mathlib.Probability.Kernel.Composition.Prod

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical ProbabilityTheory

namespace CriticalFK.P11

def planeAreaKernel (γ : ℝ) : Kernel PlaneField ℂ :=
  ⟨MoT.planeArea γ, MoT.S04C3.meas_plane γ⟩

instance planeAreaKernel_sfinite (γ : ℝ) : IsSFiniteKernel (planeAreaKernel γ) := by
  let κ := planeAreaKernel γ
  let κn (n : ℤ) := κ.restrict (MoT.Pf.S17_N7.measurableSet_ann n)
  have hn (n : ℤ) : IsSFiniteKernel (κn n) :=
    MoT.S27F2.isSFiniteKernel_of_finite (κn n) fun h => by
      change ((MoT.planeArea γ h).restrict (MoT.Pf.S17_N7.ann n)) univ ≠ ⊤
      rw [Measure.restrict_apply_univ]
      exact MoT.Pf.S17_N7.planeArea_ann γ h n
  have he : Kernel.sum κn = κ := by
    apply Kernel.ext
    intro h
    apply Measure.ext
    intro S hS
    rw [Kernel.sum_apply, Measure.sum_apply _ hS]
    change (∑' n : ℤ, (MoT.planeArea γ h).restrict (MoT.Pf.S17_N7.ann n) S) = _
    simp_rw [Measure.restrict_apply hS]
    have hd : Pairwise (fun m n : ℤ => Disjoint (S ∩ MoT.Pf.S17_N7.ann m) (S ∩ MoT.Pf.S17_N7.ann n)) := by
      intro m n hmn
      exact disjoint_left.2 fun z hm hn => hmn (hm.2.2.symm.trans hn.2.2)
    rw [← measure_iUnion hd (fun n => hS.inter (MoT.Pf.S17_N7.measurableSet_ann n))]
    have hu : (⋃ n : ℤ, S ∩ MoT.Pf.S17_N7.ann n) = S ∩ ({0} : Set ℂ)ᶜ := by
      ext z
      simp only [mem_iUnion, mem_inter_iff, MoT.Pf.S17_N7.ann, mem_ofPred_eq,
        mem_compl_iff, mem_singleton_iff]
      exact ⟨fun ⟨_, hz, hn, _⟩ => ⟨hz, hn⟩, fun ⟨hz, hn⟩ => ⟨_, hz, hn, rfl⟩⟩
    rw [hu]
    exact measure_inter_conull (by simpa using MoT.Pf.S17_N7.planeArea_zero γ h)
  change IsSFiniteKernel κ
  rw [← he]
  exact Kernel.isSFiniteKernel_sum (hκs := hn)

theorem measurable_pt : Measurable (pt : ℂ → Sph) := by
  let : BorelSpace Sph := ⟨rfl⟩
  exact OnePoint.continuous_coe.measurable

def sphereAreaKernel (γ : ℝ) : Kernel PlaneField Sph :=
  (planeAreaKernel γ).map pt

instance sphereAreaKernel_sfinite (γ : ℝ) : IsSFiniteKernel (sphereAreaKernel γ) := by
  unfold sphereAreaKernel
  infer_instance

theorem measurable_triple : Measurable (fun p : Sph × Sph × Sph => ![p.1, p.2.1, p.2.2]) := by
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact measurable_fst
  · exact measurable_snd.fst
  · exact measurable_snd.snd

theorem marks_kernel_measurable (γ : ℝ) :
    Measurable (fun h : PlaneField =>
      ((((MoT.planeArea γ h).map pt).prod
        (((MoT.planeArea γ h).map pt).prod ((MoT.planeArea γ h).map pt))).map
        (fun p => ![p.1, p.2.1, p.2.2])).map (fun p => (h, p))) := by
  let κ := sphereAreaKernel γ
  let τ := (κ ×ₖ (κ ×ₖ κ)).map (fun p => ![p.1, p.2.1, p.2.2])
  have hm := ((Kernel.deterministic (id : PlaneField → PlaneField) measurable_id) ×ₖ τ).measurable
  convert hm using 1
  funext h
  rw [Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod]
  congr 1
  simp only [τ, Kernel.map_apply _ measurable_triple, Kernel.prod_apply]
  change _ = ((sphereAreaKernel γ h).prod
    ((sphereAreaKernel γ h).prod (sphereAreaKernel γ h))).map _
  simp only [sphereAreaKernel, Kernel.map_apply _ measurable_pt]
  rfl

end CriticalFK.P11
