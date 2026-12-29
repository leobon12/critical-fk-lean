import CriticalFK.P569Weyl
import CriticalFK.P569Area
import CriticalFK.P546Chart
import CriticalFK.P02WeylTransfer
import CriticalFK.P1437
import CriticalFK.S18DefsModification

/-! P569: what one recipe does to the metric of an ordinary extraction, forwards and backwards. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P569
open I01

/-- The metric as a function of the field. -/
def fieldMetric (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (F : PlaneField) : P02.Distance prototypeChart.1 :=
  S02.localMetric ξ D prototypeChart.1 (restrictField prototypeChart.1 F)

theorem metric_change {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x)
    {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∀ᵐ ω ∂x.law, Weighted ξ.val f (x.metric ξ D ω) (fieldMetric ξ D (x.field ω + regular ⊤ f)) := by
  have hM := (P02.L2_10_of.2 ξ D hD).1
  have h := hM.weyl (ST2.Pcrit : Measure ST2.State) S01.sampledPlaneWindow
    (fun s => restrictField S01.sampledPlaneWindow (ST2.localField 2 s.1))
    (P46.sampledPlane_locallyAC P02.L2_10_of P1437.sphere_area_input) f hf
  filter_upwards [P546.state_ae hx h] with ω hω
  set U := S01.sampledPlaneWindow
  set η := restrictField U (ST2.localField 2 (x.state ω).1)
  have h0 : restrictField U (x.field ω) = shift η (x.height ω) := by
    rw [OrdinaryData.field, P02.restrictField_shift_general le_top]
  have h1 : restrictField U (x.field ω + regular ⊤ f) = shift (η + regular U f) (x.height ω) := by
    refine (restrict_add hf.continuous _).trans ?_
    rw [h0, P53.shift_add_field]
  have key : ∀ a b : U, S02.localMetric ξ D U (restrictField U (x.field ω + regular ⊤ f)) (a, b) =
      P02.weylDistance ξ.val f (S02.localMetric ξ D U (restrictField U (x.field ω))) a b := by
    intro a b
    rw [h1, h0, hM.homogeneous, hω]
    exact (P02.weylDistance_scale _ _ _ _ _ (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top
      (fun p => hM.homogeneous U η _ p.1 p.2) a b).symm
  exact key

/-- A recipe is bounded, smooth, and does nothing outside the attachment disk. -/
theorem placed_smooth {r : S18.Recipe} {A B : Set ℂ} (h : r.Supported A B) (s : S15.Shell) :
    ContDiff ℝ (⊤ : ℕ∞) (r.placed s) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) r.shift := h.1.sub (contDiff_const.mul h.2.1)
  exact h1.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem placed_zero {r : S18.Recipe} {A : Set ℂ} (h : r.Supported A (Metric.ball 0 2)) {s : S15.Shell}
    (hs : 0 < s.radius) : ∀ z ∉ Metric.closedBall s.center (2 * s.radius), r.placed s z = 0 := by
  intro z hz
  by_contra h0
  have h1 := h.2.2.2.2.2 (subset_tsupport _ h0)
  rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le, div_lt_iff₀ hs, ← dist_eq_norm] at h1
  exact hz h1.le

theorem recipes_bounded {n : ℕ} {r : Fin n → S18.Recipe} {A B : Set ℂ} (h : ∀ a, (r a).Supported A B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a s z, |(r a).placed s z| ≤ M := by
  have key a : ∃ M : ℝ, ∀ z, |(r a).shift z| ≤ M := by
    have h1 : HasCompactSupport (r a).shift := (h a).2.2.1.sub ((h a).2.2.2.1.mul_left (f := fun _ => (r a).height))
    have h2 : Continuous (r a).shift := (h a).1.continuous.sub (continuous_const.mul (h a).2.1.continuous)
    exact h1.exists_bound_of_continuous h2
  choose M hM using key
  refine ⟨∑ a, |M a|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun a s z => ?_⟩
  exact (hM a _).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun a => |M a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)))

theorem regular_neg_cancel {f : ℂ → ℝ} (hf : Continuous f) (F : PlaneField) :
    F + regular ⊤ f + regular ⊤ (fun z => -f z) = F := by
  ext φ
  change F φ + regular ⊤ f φ + regular ⊤ (fun z => -f z) φ = F φ
  rw [Lib.N25_2.regular_apply (hf.locallyIntegrable.locallyIntegrableOn _),
    Lib.N25_2.regular_apply (f := fun z => -f z) (hf.neg.locallyIntegrable.locallyIntegrableOn _)]
  simp only [neg_mul, mul_neg, integral_neg, smul_eq_mul]
  ring

#print axioms metric_change
end CriticalFK.P569
