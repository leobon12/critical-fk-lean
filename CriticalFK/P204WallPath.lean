import CriticalFK.P204WallBoundary
import CriticalFK.P204ChartArcs
import CriticalFK.P204IntervalReadout

/-! Continuous boundary paths as Borel random elements, and Borel subarcs. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P204
open S10

attribute [local instance] Lib.CurveBorel.sphMetric Lib.CurveBorel.sph_secondCountable
  Lib.PathMeasurable.sph_borel

/-- A continuous version in the compact-open path space, with its
specification on every input whose original path is continuous. -/
theorem exists_measurable_realPath {X : Type*} [MeasurableSpace X]
    (v : X → ℝ → Sph) (hv : ∀ t, Measurable fun x => v x t) :
    ∃ G : X → C(ℝ, Sph), Measurable G ∧
      ∀ x, Continuous (v x) → ⇑(G x) = v x := by
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense ℝ
  letI : Countable D := hD.to_subtype
  let e : C(ℝ, Sph) → (D → Sph) := fun f d => f d.1
  have hem : Measurable e := measurable_pi_iff.2 fun d =>
    (continuous_eval_const d.1).measurable
  have hei : Function.Injective e := by
    intro f g h
    apply DFunLike.coe_injective
    exact Continuous.ext_on hd f.continuous g.continuous fun x hx => congrFun h ⟨x, hx⟩
  have he : MeasurableEmbedding e := hem.measurableEmbedding hei
  obtain ⟨r, hr, hre⟩ := he.exists_measurable_extend
    (measurable_id (α := C(ℝ, Sph))) (fun _ => ⟨ContinuousMap.const _ pole⟩)
  refine ⟨fun x => r (fun d => v x d.1),
    hr.comp (measurable_pi_iff.2 fun d => hv d.1), ?_⟩
  intro x hx
  have h : (fun d : D => v x d.1) = e ⟨v x, hx⟩ := rfl
  change ⇑(r (fun d => v x d.1)) = v x
  rw [h]
  exact congrArg (fun f : C(ℝ, Sph) => ⇑f) (congrFun hre ⟨v x, hx⟩)

theorem exists_wallPath :
    ∃ G : Wall → C(ℝ, Sph), Measurable G ∧
      ∀ W, W.Valid → ∃ f : SphereMap,
        Extended f disc W.left ∧ InjOn f (closure disc) ∧
        ∀ t, G W t = f (cpt t) := by
  obtain ⟨F, hF, hspec⟩ := exists_wallBoundaryReadout
  let v := fun W t => F (W, cis t)
  obtain ⟨G, hG, hGv⟩ := exists_measurable_realPath v
    (fun t => hF.comp (measurable_id.prodMk measurable_const))
  refine ⟨G, hG, ?_⟩
  intro W hW
  obtain ⟨f, hf, hi, he⟩ := hspec W hW
  have hv : v W = fun t => f (cpt t) := by
    funext t
    exact he (cis t) (by
      rw [closure_ball (0 : ℂ) one_ne_zero]
      simp only [mem_closedBall, dist_zero_right]
      exact (Complex.norm_exp_ofReal_mul_I t).le)
  have hc : Continuous (v W) := by
    rw [hv]
    exact hf.2.comp_continuous Lib.N77_4Narrow.continuous_cpt
      (fun t => cpt_mem_closedDisc t)
  exact ⟨f, hf, hi, fun t => congrFun (hGv W hc) t |>.trans (congrFun hv t)⟩

def pathArc (g : C(ℝ, Sph)) (v : ℝ × ℝ) : Curve :=
  Curve.ofFun (fun u => g (v.1 + u * (v.2 - v.1)))

theorem measurable_pathArc :
    Measurable (fun x : C(ℝ, Sph) × (ℝ × ℝ) => pathArc x.1 x.2) := by
  let f := fun (x : C(ℝ, Sph) × (ℝ × ℝ)) u => x.1 (x.2.1 + u * (x.2.2 - x.2.1))
  obtain ⟨G, hG, he⟩ := Lib.N27_3.exists_measurable_curve f (fun u =>
    continuous_eval.measurable.comp (measurable_fst.prodMk
      (measurable_snd.fst.add (measurable_const.mul
        (measurable_snd.snd.sub measurable_snd.fst)))))
  have h : G = fun x => pathArc x.1 x.2 := by
    funext x
    exact he x (x.1.continuous.comp
      (continuous_const.add (continuous_subtype_val.mul continuous_const)))
  rwa [h] at hG

theorem pathArc_eq_chartArc {g : C(ℝ, Sph)} {f : SphereMap}
    (he : ∀ t, g t = f (cpt t)) (s t : ℝ) :
    pathArc g (s, t) = chartArc f s (t - s) := by
  unfold pathArc chartArc chartPath
  congr 1
  funext u
  exact he _

end CriticalFK.P204
