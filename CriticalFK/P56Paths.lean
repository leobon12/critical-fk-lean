import CriticalFK.S31StatementsCircles
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P56
open S31

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem gaussian_lincomb {I J : Type*} {V : I → Ω → ℝ}
    (hV : IsGaussianProcess V P) (a b : J → I) (c : J → ℝ) :
    IsGaussianProcess (fun j ω => V (a j) ω - c j * V (b j) ω) P := by
  classical
  refine hV.of_isGaussianProcess fun j => ⟨{a j, b j}, ?_, ?_⟩
  · exact ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({a j, b j} : Finset I) => ℝ)
        ⟨a j, by simp⟩ - c j • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : ({a j, b j} : Finset I) => ℝ) ⟨b j, by simp⟩
  · intro ω; simp [Finset.restrict]

/-- The continuous-path representative is measurable after completion. -/
theorem aemeasurable_toC {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ≥0 → ℝ}
    (hm : ∀ t, Measurable (fun ω => X ω t))
    (hc : ∀ᵐ ω ∂P, Continuous (X ω)) :
    AEMeasurable (fun ω => MoT.Lev.toC (X ω)) P := by
  obtain ⟨G, hG, hGm, hG0⟩ := MoT.ae_iff_exists_measurableSet_conull hc
  refine ⟨G.indicator (fun ω => MoT.Lev.toC (X ω)), ?_, ?_⟩
  · refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    have he : (fun ω => (G.indicator (fun ω => MoT.Lev.toC (X ω)) ω) t) =
        G.indicator (fun ω => X ω t) := by
      funext ω
      by_cases h : ω ∈ G
      · simp only [indicator_of_mem h, MoT.S04L1.toC_apply (hG ω h)]
      · simp only [indicator_of_notMem h, ContinuousMap.zero_apply]
    rw [he]
    exact (hm t).indicator hGm
  · filter_upwards [hG0] with ω h
    rw [indicator_of_mem h]

theorem map_path_eq_wiener {W : Ω → MoT.HalfPath}
    (hm : AEMeasurable W P)
    (hpre : IsPreBrownianReal (fun t ω => W ω t) P) :
    P.map W = brownLaw := by
  refine MoT.S04L1.ext_of_preBrownian ?_ MoT.S04L1.isPreBrownianReal_wiener
  refine ⟨fun I => ⟨(measurable_pi_iff.2 fun i => MoT.S04L1.measurable_eval _).aemeasurable, ?_⟩⟩
  have hr : Measurable fun b : MoT.HalfPath => I.restrict fun t => b t :=
    measurable_pi_iff.2 fun i => MoT.S04L1.measurable_eval _
  rw [← (hpre.hasLaw I).map_eq, AEMeasurable.map_map_of_aemeasurable hr.aemeasurable hm]
  rfl

/-- Independence of evaluations gives independence of continuous paths. -/
theorem indep_path_left {E : Type*} [MeasurableSpace E]
    {W : Ω → MoT.HalfPath} {Y : Ω → E}
    (h : IndepFun (fun ω t => W ω t) Y P) : IndepFun W Y P := by
  rw [IndepFun_iff_Indep] at h ⊢
  refine indep_of_indep_of_le_left h ?_
  refine Measurable.comap_le
    (@ContinuousMap.measurable_iff_eval _ _ _ _ _ _ _ _ _ _ _ (_) _ |>.2 fun t => ?_)
  exact (measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) t).comp
    (comap_measurable (fun ω t => W ω t))

theorem indep_path_pair {W V : Ω → MoT.HalfPath}
    (h : IndepFun (fun ω t => W ω t) (fun ω t => V ω t) P) :
    IndepFun W V P := (indep_path_left (indep_path_left h).symm).symm

theorem indep_path_family_left {B E : Type*} [MeasurableSpace E]
    {W : Ω → B → MoT.HalfPath} {Y : Ω → E}
    (h : IndepFun (fun ω (p : B × ℝ≥0) => W ω p.1 p.2) Y P) :
    IndepFun W Y P := by
  rw [IndepFun_iff_Indep] at h ⊢
  refine indep_of_indep_of_le_left h ?_
  apply Measurable.comap_le
  letI : MeasurableSpace Ω := MeasurableSpace.comap
    (fun ω (p : B × ℝ≥0) => W ω p.1 p.2) inferInstance
  refine measurable_pi_iff.2 fun b => ?_
  refine (@ContinuousMap.measurable_iff_eval _ _ _ _ _ _ _ _ _ _ _ (_) _ |>.2 fun t => ?_)
  exact (measurable_pi_apply (X := fun _ : B × ℝ≥0 => ℝ) (b,t)).comp
    (comap_measurable (fun ω (p : B × ℝ≥0) => W ω p.1 p.2))

end CriticalFK.P56
