import CriticalFK.P38GreenSum
import CriticalFK.P201GreenC

/-! A quantitative bound for the residual variance in small cells. The
diameter hypothesis is used only for bounded domains, avoiding the junk
value of the real diameter of an unbounded set. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB
open scoped Classical

namespace CriticalFK.P203

theorem poincare_of_diameter {W : Set ℂ} (hW : Bornology.IsBounded W)
    {δ : ℝ} (hδ : 0 < δ) (hd : Metric.diam W ≤ δ)
    {f : ℂ → ℝ} (hf : f ∈ zeroSpace W) :
    ∫ z, f z ^ 2 ≤ (2 * δ) ^ 2 * (2 * Real.pi) * dirichletEnergyOn W f := by
  let b : ℂ := ((2 * δ : ℝ) : ℂ)
  have hb : ‖b‖ = 2 * δ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have htrans := Lib.N25_2.integral_sq_translate_le
    (hf.1.of_le (by exact_mod_cast le_top)) hf.2.1 0 b
  have he : ∫ z, ‖fderiv ℝ f z‖ ^ 2 = (2 * Real.pi) * dirichletEnergyOn W f := by
    have hlocal : dirichletEnergyOn W f =
        (2 * Real.pi)⁻¹ * ∫ z, ‖fderiv ℝ f z‖ ^ 2 := by
      unfold dirichletEnergyOn
      congr 1
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
      have hz' : f =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) :=
        notMem_tsupport_iff_eventuallyEq.1 fun hs => hz (hf.2.2 hs)
      rw [hz'.fderiv_eq, fderiv_const_apply, norm_zero, zero_pow two_ne_zero]
    rw [hlocal]
    field_simp
  rw [zero_sub, norm_neg, hb, he] at htrans
  have hcs : HasCompactSupport fun z => (f (z + 0) - f (z + b)) ^ 2 := by
    have h₁ : HasCompactSupport fun z => f (z + 0) := by simpa using hf.2.1
    have h₂ : HasCompactSupport fun z => f (z + b) :=
      hf.2.1.comp_homeomorph (Homeomorph.addRight b)
    exact (h₁.sub h₂).comp_left (g := fun x => x ^ 2) (by simp)
  have hsq : HasCompactSupport fun z => f z ^ 2 :=
    hf.2.1.comp_left (g := fun x => x ^ 2) (by simp)
  have hc : Continuous f := hf.1.continuous
  refine (integral_mono ((hf.1.continuous.pow 2).integrable_of_hasCompactSupport hsq)
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) hcs) ?_).trans
      (htrans.trans_eq (by ring))
  intro z
  change f z ^ 2 ≤ (f (z + 0) - f (z + b)) ^ 2
  rw [add_zero]
  by_cases hz : f z = 0
  · rw [hz]; nlinarith [sq_nonneg (f (z + b))]
  · have hz' : f (z + b) = 0 := by
      by_contra hn
      have hdist := (Metric.dist_le_diam_of_mem hW
        (hf.2.2 (subset_tsupport f hn)) (hf.2.2 (subset_tsupport f hz))).trans hd
      rw [dist_eq_norm, add_sub_cancel_left, hb] at hdist
      linarith
    rw [hz', sub_zero]

theorem green_le_of_diameter {U W : Window}
    (hU : Bornology.IsBounded (points U)) (hW : W ≤ U)
    {δ : ℝ} (hδ : 0 < δ) (hd : Metric.diam (points W) ≤ δ) (φ : Test U) :
    P201.gv (points W) φ ≤
      ((2 * δ) ^ 2 * (2 * Real.pi)) * ∫ z in points W, φ z ^ 2 := by
  let C := (2 * δ) ^ 2 * (2 * Real.pi)
  have hC : 0 < C := by dsimp [C]; positivity
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨f, hf, hg⟩ := P201.dual_ge hU hW φ hε
  have hp := poincare_of_diameter (hU.subset hW) hδ hd hf
  change (∫ z, f z ^ 2) ≤ C * dirichletEnergyOn (points W) f at hp
  have hc : Continuous (φ : ℂ → ℝ) := φ.continuous
  have hcs : HasCompactSupport (φ : ℂ → ℝ) := φ.hasCompactSupport
  generalize (φ : ℂ → ℝ) = q at *
  have hy := P201.young W.isOpen.measurableSet hC
    (P201.sq_int hf.1.continuous hf.2.1) (P201.sq_int hc hcs)
    (P201.zs_int hf hc) (fun z hz => image_eq_zero_of_notMem_tsupport
      (fun hs => hz (hf.2.2 hs)))
  have hi : C⁻¹ * (∫ z, f z ^ 2) ≤ dirichletEnergyOn (W : Set ℂ) f := by
    rw [inv_mul_le_iff₀ hC]
    exact hp
  change P201.gv (W : Set ℂ) φ ≤ C * (∫ z in (W : Set ℂ), q z ^ 2) + ε
  linarith only [hg, hy, hi]

theorem green_union_le_of_diameter {U : Window}
    (hU : Bornology.IsBounded (points U)) {W : ℕ → Window}
    (hW : ∀ i, W i ≤ U)
    (hd : Pairwise fun i j => Disjoint (points (W i)) (points (W j)))
    {δ : ℝ} (hδ : 0 < δ) (hdiam : ∀ i, Metric.diam (points (W i)) ≤ δ)
    (φ : Test U) :
    P201.gv (⋃ i, points (W i)) φ ≤
      ((2 * δ) ^ 2 * (2 * Real.pi)) * ∫ z in points U, φ z ^ 2 := by
  have hφ : Integrable (fun z => φ z ^ 2) := P201.sq_int φ.continuous φ.hasCompactSupport
  have hs := hasSum_integral_iUnion (fun i => (W i).isOpen.measurableSet) hd
    hφ.integrableOn
  have hb := hasSum_le (fun i => green_le_of_diameter hU (hW i) hδ (hdiam i) φ)
    (P38.green_hasSum hU hW hd φ)
    (hs.mul_left ((2 * δ) ^ 2 * (2 * Real.pi)))
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact setIntegral_mono_set hφ.integrableOn (Eventually.of_forall fun z => sq_nonneg (φ z))
    (Eventually.of_forall (iUnion_subset hW))

end CriticalFK.P203
