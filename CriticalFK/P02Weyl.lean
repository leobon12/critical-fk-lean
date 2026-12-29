import CriticalFK.P02WeylTransfer
import CriticalFK.P02WeightedRestriction
import CriticalFK.P02LocalCover
import Mathlib.Topology.Compactness.Lindelof

/-! Smooth Weyl scaling on every locally absolutely continuous field law. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

theorem locallyAC_restrict {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {U V : Window}
    (h : Ω → Fld U) (hh : LocallyAC U P h) (hVU : V ≤ U) :
    LocallyAC V P (fun ω => restrictField V (h ω)) := by
  have hm := Lib.N2_3R.measurable_restrictField hVU
  apply (LocalACBridge_of P V _ (hm.comp hh.1)).mp
  have H := P54.localAC_restrict ((LocalACBridge_of P U h hh.1).mpr hh) V hVU
  simpa only [Measure.map_map hm hh.1, Function.comp_def] using H

theorem weyl_of_core (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D)
    (M : MetricRule) (hM : LocalMetricCore ξ D M)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Window) (h : Ω → Fld U) (hac : LocallyAC U P h)
    (f : ℂ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∀ᵐ ω ∂P, ∀ x y : U,
      M U (h ω + regular U f) (x, y) = weylDistance ξ f (M U (h ω)) x y := by
  have hgac := locallyAC_add_smooth P h hac f hf
  choose r hr hsub μ hprob hGFF hAC using (fun z : U => hac.2 z z.2)
  let V (z : U) := disk z (r z)
  have hVU (z : U) : V z ≤ U := Metric.ball_subset_closedBall.trans (hsub z)
  have hpatch (z : U) : ∀ᵐ ω ∂P,
      (∀ x y : V z, M (V z) (restrictField (V z) (h ω) + regular (V z) f) (x, y) =
        weylDistance ξ f (M (V z) (restrictField (V z) (h ω))) x y) ∧
      IsLocalLengthMetric (M (V z) (restrictField (V z) (h ω))) ∧
      (∀ x y : V z, internalDistance (M U (h ω)) {u | u.1 ∈ (V z : Set ℂ)}
        ⟨x, hVU z x.2⟩ ⟨y, hVU z y.2⟩ = M (V z) (restrictField (V z) (h ω)) (x, y)) ∧
      (∀ x y : V z, internalDistance (M U (h ω + regular U f))
        {u | u.1 ∈ (V z : Set ℂ)} ⟨x, hVU z x.2⟩ ⟨y, hVU z y.2⟩ =
          M (V z) (restrictField (V z) (h ω) + regular (V z) f) (x, y)) := by
    letI : IsProbabilityMeasure (μ z) := hprob z
    have hw := ac_patch_weyl ξ D hD M hM ⟨z, Metric.mem_ball_self (hr z)⟩
      P (fun ω => restrictField (V z) (h ω))
      ((Lib.N2_3R.measurable_restrictField (hVU z)).comp hac.1)
      (μ z) (hGFF z) (hAC z) ⟨f, hf.continuous⟩
    filter_upwards [hw, hM.local_length P (V z) _ (locallyAC_restrict P h hac (hVU z)),
      hM.restriction P U (V z) (hVU z) h hac,
      hM.restriction P U (V z) (hVU z) _ hgac] with ω hw hg hb hs
    refine ⟨hw, hg, hb, ?_⟩
    simpa only [MoT.S03S2.rest_add (hVU z), MoT.S03S2.rest_reg (hVU z)
      (MoT.S03S2.loc_cont hf.continuous.continuousOn)] using hs
  have hcover : (U : Set ℂ) ⊆ ⋃ z : U, (V z : Set ℂ) := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr ⟨y, hy⟩)⟩
  obtain ⟨J, hJ, hJcover⟩ := (HereditarilyLindelofSpace.isLindelof (U : Set ℂ)).elim_countable_subcover
    (fun z : U => (V z : Set ℂ)) (fun z => (V z).isOpen) hcover
  letI : Countable J := hJ.to_subtype
  filter_upwards [ae_all_iff.mpr (fun j : J => hpatch j.1),
    hM.local_length P U h hac, hM.local_length P U _ hgac] with ω hω hd he
  let W := weightedCode ξ f hf.continuous (M U (h ω)) hd
  have hW : IsLocalLengthMetric W := weightedCode_geometry ξ f hf.continuous _ hd
  have heq := distance_eq_of_internal_cover W (M U (h ω + regular U f)) hW he
    (Homeomorph.refl U) (fun j : J => {u : U | u.1 ∈ (V j.1 : Set ℂ)})
    (fun j : J => {u : U | u.1 ∈ (V j.1 : Set ℂ)})
    (fun j => (V j.1).isOpen.preimage continuous_subtype_val)
    (fun j => (V j.1).isOpen.preimage continuous_subtype_val)
    (by
      intro x
      obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp (hJcover x.2)
      exact ⟨⟨j, hj⟩, hx⟩)
    (fun _ _ hx => hx) (by
      intro j x hx y hy
      have H := hω j
      exact (weightedCode_internal (hVU j.1) ξ f hf.continuous _ _ hd H.2.1 H.2.2.1
        ⟨x, hx⟩ ⟨y, hy⟩).trans ((H.1 ⟨x, hx⟩ ⟨y, hy⟩).symm.trans
          (H.2.2.2 ⟨x, hx⟩ ⟨y, hy⟩).symm))
  exact fun x y => (heq x y).trans (weightedCode_apply ξ f hf.continuous _ hd x y)

end CriticalFK.P02
