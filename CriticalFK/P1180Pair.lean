import CriticalFK.P1075Disintegration
import CriticalFK.P1138Lift
import CriticalFK.P1180Resample

/-! P1180: over a finite window of walls the conditional law of the lift follows the prescription. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open LQGMetric
open scoped ENNReal

namespace CriticalFK.P1180
open S10 P1013 P1075

section
variable {p : Bool} {Q : Measure WallSample} (hQ : PreliminaryCoupling p Q)
  {L : PalmSample → PlaneField} (hm : Measurable L)
  (he : ∀ᵐ x ∂wallCampbell Q, L x = liftAtWall x.1.1 x.2)

include hQ he in
/-- What holds for all real lifts of almost every field holds for the lift at almost every wall. -/
theorem ae_lift {R : PlaneField → Prop} (h : ∀ᵐ J ∂auxiliaryLaw, ∀ T, IsRealLift J T → R T) :
    ∀ᵐ x ∂wallCampbell Q, IsRealLift x.1.1 (L x) ∧ R (L x) := by
  rw [← hQ.2.1] at h
  have h1 := ae_of_ae_map measurable_fst.aemeasurable h
  have h2 : ∀ᵐ x ∂wallCampbell Q, ∀ T, IsRealLift x.1.1 T → R T :=
    (P208.ae_wallCampbell_iff Q _).2 (h1.mono fun x hx _ _ => hx)
  filter_upwards [h2, he, hQ.2.2.2.2.2.2.1] with x a b c
  rw [b]
  exact ⟨c.1, a _ c.1⟩

variable {E : Set S10.Wall} [IsFiniteMeasure (joint Q L E)]

include hQ hm he in
/-- The same for the conditional law given the wall. -/
theorem ae_fibre {R : PlaneField → Prop} (h : ∀ᵐ J ∂auxiliaryLaw, ∀ T, IsRealLift J T → R T) :
    ∀ᵐ W ∂(joint Q L E).fst, ∀ᵐ T ∂fieldKernel Q L E W, R T := by
  have := P206.palm_standardBorel
  have := P206.wall_standardBorel
  have := P206.auxiliary_standardBorel
  have : StandardBorelSpace PlaneField := standardBorelSpace_distOn _
  have : Nonempty PalmSample := ⟨((Quot.mk _ 0, fun _ => none), defaultWall)⟩
  have : IsFiniteMeasure (wallWindow Q E) := by
    refine ⟨?_⟩
    have h := measure_lt_top (joint Q L E) univ
    unfold P1075.joint at h
    rwa [Measure.map_apply (measurable_snd.prodMk hm) MeasurableSet.univ] at h
  have h1 : ∀ᵐ y ∂joint Q L E, R y.2 :=
    P202.ae_map_of (G := fun y : S10.Wall × PlaneField => R y.2) (measurable_snd.prodMk hm)
      (ae_restrict_of_ae ((ae_lift hQ he h).mono fun x hx => hx.2))
  rw [← kernel_joint Q L E] at h1
  exact Measure.ae_ae_of_ae_compProd h1

omit hQ in
include hm in
/-- A property of almost every counted wall. -/
theorem ae_wall {R : S10.Wall → Prop} (h : ∀ᵐ x ∂wallWindow Q E, R x.2) :
    ∀ᵐ W ∂(joint Q L E).fst, R W := by
  have := P206.palm_standardBorel
  have := P206.wall_standardBorel
  have : Nonempty PalmSample := ⟨((Quot.mk _ 0, fun _ => none), defaultWall)⟩
  have : IsFiniteMeasure (wallWindow Q E) := by
    refine ⟨?_⟩
    have h := measure_lt_top (joint Q L E) univ
    unfold P1075.joint at h
    rwa [Measure.map_apply (measurable_snd.prodMk hm) MeasurableSet.univ] at h
  rw [joint_fst hm]
  exact P202.ae_map_of measurable_snd h

include hQ hm he in
theorem pair_law (hE : MeasurableSet E) (hfin : wallCampbell Q (Prod.snd ⁻¹' E) < ∞) :
    ∀ᵐ W ∂(joint Q L E).fst, ∀ φ ψ : PlaneTest, tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow W .left) →
      tsupport (ψ : ℂ → ℝ) ⊆ points (sideWindow W .right) →
      ∫ h, cis (h φ + h ψ) ∂fieldKernel Q L E W = P209.duo W φ ψ := by
  have h1 : ∀ᵐ W ∂(joint Q L E).fst, ∀ F F' : Finset (ℕ × ℕ), ∀ j j' : ℕ × ℕ,
      tsupport (P209.τ F j : ℂ → ℝ) ⊆ points (P202.sw .left W) →
      tsupport (P209.τ F' j' : ℂ → ℝ) ⊆ points (P202.sw .right W) →
      ∫ h, cis (h (P209.τ F j) + h (P209.τ F' j')) ∂fieldKernel Q L E W =
        charGaussian (W.datum .left * mass (P209.τ F j) + W.datum .right * mass (P209.τ F' j'))
        (greenCov (points (P202.sw .left W)) (P209.τ F j) (P209.τ F j) +
          greenCov (points (P202.sw .right W)) (P209.τ F' j') (P209.τ F' j')) :=
    ae_all_iff.2 fun F => ae_all_iff.2 fun F' => ae_all_iff.2 fun j => ae_all_iff.2 fun j' =>
      P1075.pair_one hQ hm he hE hfin _ _
  filter_upwards [h1, ae_fst_valid hQ hm E] with W h2 hW φ ψ hφ hψ
  rw [P202.sw_eq hW, P202.sw_eq hW] at h2
  obtain ⟨F, j, a1, a2, a3, a4⟩ := P209.exists_approx hW .left φ hφ
  obtain ⟨F', j', b1, b2, b3, b4⟩ := P209.exists_approx hW .right ψ hψ
  have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by unfold charGaussian; fun_prop
  have h7 : Tendsto (fun i => P209.duo W (P209.τ F (j i)) (P209.τ F' (j' i))) atTop (𝓝 (P209.duo W φ ψ)) :=
    (hcc.tendsto _).comp (((a3.const_mul _).add (b3.const_mul _)).prodMk_nhds (a4.add b4))
  have h8 : Tendsto (fun i => ∫ h, cis (h (P209.τ F (j i)) + h (P209.τ F' (j' i))) ∂fieldKernel Q L E W) atTop
      (𝓝 (∫ h, cis (h φ + h ψ) ∂fieldKernel Q L E W)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_)
      (integrable_const _) (fun k => ae_of_all _ fun h => (Lib.N27_1Fin.norm_cis_one _).le) (ae_of_all _ fun T => ?_)
    · exact (Lib.N27_1Fin.cis_cont.measurable.comp
        ((measurable_distOn_apply _).add (measurable_distOn_apply _))).aestronglyMeasurable
    · exact (Lib.N27_1Fin.cis_cont.tendsto _).comp (((T.continuous.tendsto _).comp a2).add
        ((T.continuous.tendsto _).comp b2))
  exact tendsto_nhds_unique h8 (h7.congr fun i => (h2 F F' (j i) (j' i) (a1 i) (b1 i)).symm)

include hQ hm he in
/-- The conditional law fits the prescription at almost every wall. -/
theorem ae_fits (hs : ∀ᵐ x ∂Q, ∀ W, Occurs x.2 W → SmallCarpet ⊤ (pt ⁻¹' W.loop.trace))
    (hE : MeasurableSet E) (hfin : wallCampbell Q (Prod.snd ⁻¹' E) < ∞) :
    ∀ᵐ W ∂(joint Q L E).fst, P209.Fits W (fieldKernel Q L E W) := by
  have h1 : ∀ᵐ W ∂(joint Q L E).fst, SmallCarpet ⊤ (pt ⁻¹' W.loop.trace) :=
    ae_wall hm (ae_restrict_of_ae ((P208.ae_wallCampbell_iff Q
      (fun x => SmallCarpet ⊤ (pt ⁻¹' x.2.loop.trace))).2 hs))
  filter_upwards [h1, ae_fst_valid hQ hm E, pair_law hQ hm he hE hfin,
    ae_fibre hQ hm he P202.ae_lift_regular] with W a b c d
  exact ⟨b, inferInstance, c, d, a⟩
end

end CriticalFK.P1180
