import CriticalFK.P25Unique
import CriticalFK.P212Conf
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_6Component

/-!
# One two-valued set in two charts

`two_charts`: two bounded windows, the same field seen from both in the half-plane, and a two-valued set of the field in each of them. Then the
sets and the heights agree in the half-plane. No boundary regularity is used.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint TopologicalSpace
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open SupercriticalConformalCovariance.ZBConformal
open InteractingSLE (hittingSigma)
open LQGMetric (measurable_distOn_iff measurable_distOn_apply CondIndepEv)
open scoped ENNReal
namespace CriticalFK.P466
open S10 P25

/-- A test is determined by its integrals. -/
theorem test_ext {U : Window} {χ φ : Test U} (key : ∀ u : ℂ → ℝ, ∫ x, u x * χ x = ∫ x, u x * φ x) : χ = φ := by
  have hs := key fun x => χ x - φ x
  have hc : Continuous fun x => χ x - φ x := χ.continuous.sub φ.continuous
  have hcs : HasCompactSupport fun x => χ x - φ x := χ.hasCompactSupport.sub φ.hasCompactSupport
  have i1 : Integrable fun x => (χ x - φ x) * χ x :=
    (hc.mul χ.continuous).integrable_of_hasCompactSupport (hcs.mul_right)
  have i2 : Integrable fun x => (χ x - φ x) * φ x :=
    (hc.mul φ.continuous).integrable_of_hasCompactSupport (hcs.mul_right)
  have h0 : ∫ x, (χ x - φ x) * (χ x - φ x) = 0 := by
    have : ∫ x, ((χ x - φ x) * χ x - (χ x - φ x) * φ x) = 0 := by
      rw [integral_sub i1 i2, hs, sub_self]
    rw [← this]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  have h1 := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg _)
    ((hc.mul hc).integrable_of_hasCompactSupport hcs.mul_right)).1 h0
  have h2 := (Continuous.ae_eq_iff_eq volume (hc.mul hc) continuous_const).1 h1
  ext z
  have := congrFun h2 z
  exact sub_eq_zero.1 (mul_self_eq_zero.1 this)

/-- `pullAdd` through a bijection. -/
theorem pullAdd_conf {f : ℂ → ℂ} {U V : Window} (hf : IsConformalBijection f (points V) (points U)) (b : ℝ) (T : Fld U) (φ : Test V) :
    pullAdd V f (fun _ => b) T φ = T (confPushTest hf φ) + ∫ z, b * φ z := by
  obtain ⟨P, -, h2, h3, -⟩ := Lib.N4_6FieldCompose.pullAdd_rule (U := U) (V := V) (b := fun _ => b) hf.1 hf.2.injOn hf.2.mapsTo continuousOn_const
  rw [h2, show P φ = confPushTest hf φ from test_ext fun u => (h3 u φ).trans (integral_mul_confPushTest hf φ u).symm]

theorem fieldH_pull {φ : ℂ → ℂ} {U : Window} (hφ : IsConformalBijection φ (points hWin) (points U)) (c : ℝ) (T : Fld U) :
    fieldH hφ c T = pullAdd hWin φ (fun _ => -c) T := by
  refine DFunLike.ext _ _ fun ψ => ?_
  rw [fieldH_apply, pullAdd_conf hφ]
  have h := integral_mul_confPushTest hφ ψ fun _ => c
  rw [h]
  simp only [neg_mul, integral_neg]; ring

section
variable {φ₁ φ₂ : ℂ → ℂ} {U₁ U₂ : Window} (h₁ : IsConformalBijection φ₁ (points hWin) (points U₁))
  (h₂ : IsConformalBijection φ₂ (points hWin) (points U₂)) (b₁ : Bornology.IsBounded (points U₁)) (b₂ : Bornology.IsBounded (points U₂))
  {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X₁ : Ω → Fld U₁} {X₂ : Ω → Fld U₂} {L₁ L₂ : Ω → Layer} {c a b : ℝ}
include h₁ h₂ b₁ b₂

/-- Components of the intersection of two sets with simply connected components. -/
theorem cells_inter {O O' : Set ℂ} (hO : IsOpen O) (hO' : IsOpen O') (hOH : O ⊆ IGBlueprint.H)
    (h : ∀ y ∈ O, IsSimplyConnected (connectedComponentIn O y)) (h' : ∀ y ∈ O', IsSimplyConnected (connectedComponentIn O' y))
    {y : ℂ} (hy : y ∈ O ∩ O') : IsSimplyConnected (connectedComponentIn (O ∩ O') y) := by
  have k := Lib.N4_6Component.simplyConnected_inter_component (hO.connectedComponentIn (x := y)) (hO'.connectedComponentIn (x := y))
    (h y hy.1) (h' y hy.2) ((connectedComponentIn_subset _ _).trans hOH) (a := y) ⟨mem_connectedComponentIn hy.1, mem_connectedComponentIn hy.2⟩
  have e : connectedComponentIn (connectedComponentIn O y ∩ connectedComponentIn O' y) y = connectedComponentIn (O ∩ O') y := by
    refine (connectedComponentIn_mono _ (inter_subset_inter (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _))).antisymm ?_
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hy)
      (subset_inter (connectedComponentIn_mono _ inter_subset_left) (connectedComponentIn_mono _ inter_subset_right))
  rwa [e] at k

theorem two_charts (m₁ : Measurable X₁) (m₂ : Measurable X₂) (l₁ : P.map X₁ = gffLaw U₁ fun _ => c)
    (hf : ∀ ω, fieldH h₁ c (X₁ ω) = fieldH h₂ c (X₂ ω)) (hL₁ : Measurable L₁) (hL₂ : Measurable L₂) (ha : 0 < a) (hb : 0 < b)
    (hd : MeasurableSpace.comap L₂ inferInstance ≤ MeasurableSpace.comap X₂ inferInstance)
    (hP₁ : TwoValuedCoupling U₁ c a b (P.map fun ω => (X₁ ω, L₁ ω))) (hP₂ : TwoValuedCoupling U₂ c a b (P.map fun ω => (X₂ ω, L₂ ω))) :
    ∀ᵐ ω ∂P, setH φ₁ (L₁ ω).trace = setH φ₂ (L₂ ω).trace ∧
      ∀ z ∈ IGBlueprint.H \ setH φ₁ (L₁ ω).trace, layerMean U₁ (L₁ ω) (φ₁ z) = layerMean U₂ (L₂ ω) (φ₂ z) := by
  set m := max a b with hm
  have n1 : a ≤ m := le_max_left _ _
  have n2 : b ≤ m := le_max_right _ _
  have hm0 : 0 < m := by linarith
  have q1 : |a| ≤ m := by rw [abs_of_pos ha]; linarith
  have q2 : |b| ≤ m := by rw [abs_of_pos hb]; linarith
  have hA := ae_layer m₁ hL₁ hP₁
  have hB := ae_layer m₂ hL₂ hP₂
  have e : (fun ω => fieldH h₁ c (X₁ ω)) = fun ω => fieldH h₂ c (X₂ ω) := funext hf
  have sA := lset h₁ b₁ m₁ hL₁ hm0.le q1 q2 hP₁
  have sB := lset h₂ b₂ m₂ hL₂ hm0.le q1 q2 hP₂
  rw [← e] at sB
  have hG := isGFF_fieldH h₁ b₁ m₁ l₁
  have ind : CondIndepEv (MeasurableSpace.comap (fun ω => fieldH h₁ c (X₁ ω)) inferInstance)
      (MeasurableSpace.comap (fun ω => setH φ₁ (L₁ ω).trace) hittingSigma)
      (MeasurableSpace.comap (fun ω => setH φ₂ (L₂ ω).trace) hittingSigma) P := by
    have k2 : Measurable[mΩ, hittingSigma] fun ω => setH φ₁ (L₁ ω).trace := (measurable_setH h₁).comp hL₁
    refine (InteractingSLE.Sec6.condIndepEv_of_le_aeSigma hG.measurable.comap_le k2.comap_le ?_).symm
    have k3 : MeasurableSpace.comap (fun ω => setH φ₂ (L₂ ω).trace) hittingSigma ≤ MeasurableSpace.comap L₂ inferInstance := by
      refine @measurable_iff_comap_le _ _ (MeasurableSpace.comap L₂ inferInstance) hittingSigma _ |>.1 ?_
      exact (measurable_setH h₂).comp (comap_measurable L₂)
    rw [e]
    refine (k3.trans (hd.trans (comap_fieldH h₂ X₂ c))).trans fun s hs => ⟨s, hs, EventuallyEqSet.rfl⟩
  have cells : ∀ᵐ ω ∂P, ∀ y ∈ IGBlueprint.H \ (setH φ₁ (L₁ ω).trace ∪ setH φ₂ (L₂ ω).trace),
      IsSimplyConnected (connectedComponentIn (IGBlueprint.H \ (setH φ₁ (L₁ ω).trace ∪ setH φ₂ (L₂ ω).trace)) y) := by
    filter_upwards [sA.cells, sB.cells] with ω k1 k2 y hy
    have e2 : IGBlueprint.H \ (setH φ₁ (L₁ ω).trace ∪ setH φ₂ (L₂ ω).trace) =
        (IGBlueprint.H \ setH φ₁ (L₁ ω).trace) ∩ (IGBlueprint.H \ setH φ₂ (L₂ ω).trace) := by ext x; simp; tauto
    rw [e2] at hy ⊢
    exact cells_inter h₁ h₂ b₁ b₂ (sA.rel ω).2 (sB.rel ω).2 sdiff_subset k1 k2 hy
  have key := eq_of hG sA sB ind cells hm0 (fun δ hδ z => ae_of_all _ fun ω => pt_bound h₁ hm0.le _ δ hδ z)
    (fun δ hδ z => ae_of_all _ fun ω => pt_bound h₂ hm0.le _ δ hδ z) (α := -a) (β := b)
    (by linarith)
    (hA.mono fun ω h y hy => val_two h₁ q1 q2 h.2.2.2 y hy)
    (hB.mono fun ω h y hy => val_two h₂ q1 q2 h.2.2.2 y hy)
    (hA.mono fun ω h => setH_null h₁ h.2.1) (hB.mono fun ω h => setH_null h₂ h.2.1)
  filter_upwards [key, hA, hB] with ω k1 k2 k3
  refine ⟨k1.1, fun z hz => ?_⟩
  have hv := k1.2 z hz
  have z1 : φ₁ z ∈ points U₁ \ (L₁ ω).trace := ⟨h₁.2.mapsTo hz.1, fun h => hz.2 ⟨hz.1, h⟩⟩
  have hz' := hz
  rw [k1.1] at hz'
  have z2 : φ₂ z ∈ points U₂ \ (L₂ ω).trace := ⟨h₂.2.mapsTo hz.1, fun h => hz'.2 ⟨hz.1, h⟩⟩
  rw [valH, valH, lm_val q1 q2 k2.2.2.2 z1, lm_val q1 q2 k3.2.2.2 z2] at hv
  linarith

end
end CriticalFK.P466
