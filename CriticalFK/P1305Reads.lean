import CriticalFK.P1180Window
import CriticalFK.P202SideWindow
import CriticalFK.P209Limit
import CriticalFK.P1305Small

/-! P1305: the intensity of the walls with the window `D` well inside their side `t` reads only the
part of the field which is kept when the noise in `D` is drawn again. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall joint
open LQGMetric LQGMetric.Blueprint
open scoped ENNReal

namespace CriticalFK.P1305
open S10 P1013 P1075 P206 P1081 P1180 P202

/-- The walls with the closure of `D` inside the side `t`. -/
def around (D : Window) (t : Side) : Set S10.Wall := {W | closure (points D) ⊆ points (sw t W)}

theorem measurableSet_around {D : Window} (hD : Bornology.IsBounded (points D)) (t : Side) :
    MeasurableSet (around D t) := measurableSet_sub_sw t hD.isCompact_closure

theorem around_side {D : Window} {t : Side} {W : S10.Wall} (h : W ∈ around D t) :
    closure (points D) ⊆ points (sideWindow W t) := h.trans (sw_le t W)

theorem side_avoids {W : S10.Wall} {t : Side} {z : ℂ} (h : z ∈ points (sideWindow W t)) :
    pt z ∉ W.loop.trace := fun hn => (P209.side_disj W t).le_bot ⟨h, hn⟩

instance (ρ : Measure PlaneField) [IsProbabilityMeasure ρ] (κ : Kernel AuxiliaryField S10.Wall)
    [IsSFiniteKernel κ] : IsSFiniteKernel (P1180.average ρ glue κ) := by
  unfold P1180.average; infer_instance

/-- **The intensity reads the kept part.** -/
theorem counted_reads {p : Bool} {Q : Measure WallSample} (hQ : PreliminaryCoupling p Q)
    (hs : ∀ᵐ x ∂Q, ∀ W, Occurs x.2 W → SmallCarpet ⊤ (pt ⁻¹' W.loop.trace))
    {K : Kernel AuxiliaryField WallSystem} [IsMarkovKernel K] (hK : auxiliaryLaw.compProd K = Q)
    {D : Window} (hD : Bornology.IsBounded (points D)) (P : AuxiliaryProjection D) (t : Side) :
    ∃ θ : Kernel AuxiliaryField S10.Wall, IsSFiniteKernel θ ∧
      ∀ᵐ J ∂auxiliaryLaw, ((countedKernel K).restrict (measurableSet_around hD t)) J =
        θ (resid P J) := by
  have := P206.wall_standardBorel
  have hsig : SigmaFinite ((wallCampbell Q).map Prod.snd) := hQ.2.2.2.2.2.2.2.2.2
  let ν := (wallCampbell Q).map Prod.snd
  let E : ℕ → Set S10.Wall := fun n => around D t ∩ disjointed (spanningSets ν) n
  have hE : ∀ n, MeasurableSet (E n) := fun n => (measurableSet_around hD t).inter
    (MeasurableSet.disjointed (measurableSet_spanningSets ν) n)
  have hfin : ∀ n, wallCampbell Q (Prod.snd ⁻¹' E n) < ∞ := fun n => by
    rw [← Measure.map_apply measurable_snd (hE n)]
    exact (measure_mono (inter_subset_right.trans (disjointed_subset _ n))).trans_lt
      (measure_spanningSets_lt_top ν n)
  have hu : around D t = ⋃ n, E n := by
    rw [← inter_iUnion, iUnion_disjointed, iUnion_spanningSets, inter_univ]
  have hd : Pairwise (Function.onFun Disjoint E) := fun i j hij =>
    ((disjoint_disjointed (spanningSets ν)) hij).mono inter_subset_right inter_subset_right
  have hV : ZBAdmissible D := zbAdmissible_of_isBounded hD
  have key : ∀ n, ∀ᵐ J ∂auxiliaryLaw, ((countedKernel K).restrict (hE n)) J =
      P1180.average (noiseLaw P) glue ((countedKernel K).restrict (hE n)) (resid P J) := by
    intro n
    have hf : (auxiliaryLaw.compProd ((countedKernel K).restrict (hE n))) univ < ∞ := by
      rw [window_intensity hK (hE n), Measure.map_apply (measurable_fst.fst.prodMk measurable_snd)
        MeasurableSet.univ, preimage_univ, wallWindow, Measure.restrict_apply_univ]
      exact hfin n
    exact intensity_reads (measurable_resid P) (measurable_noise P) measurable_glue (indep_law P)
      (glue_noise P) _ hf (window_invariant hQ hs hK hV P (hE n) (hfin n) fun W hW z hz =>
        side_avoids (around_side hW.1 (subset_closure hz)))
  refine ⟨Kernel.sum fun n => P1180.average (noiseLaw P) glue ((countedKernel K).restrict (hE n)),
    inferInstance, ?_⟩
  filter_upwards [ae_all_iff.2 key] with J hJ
  rw [Kernel.restrict_apply, Kernel.sum_apply]
  conv_lhs => rw [hu]
  rw [Measure.restrict_iUnion hd hE]
  congr 1
  funext n
  rw [← hJ n, Kernel.restrict_apply]

end CriticalFK.P1305
