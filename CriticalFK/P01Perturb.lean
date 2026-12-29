import CriticalFK.P01Internal
import SubcriticalLimit.A17Topology
import SubcriticalLimit.SkelJoinT1

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open AllChargeCovariance (IsStrongMetric)
open HigherDimLQGMetric (IsLGFPlusCont addFun)
open HigherDimLFPP.DGZ (cbox)
open scoped ENNReal
namespace CriticalFK.P01.Internal
variable {d : ℕ}

 theorem Bound.weyl {M N : LSCMetric (Space d)} {ξ θ : ℝ} (hξ : 0 < ξ)
    (hM : IsLocallyRegular M.toExtMetric) (f : C(Space d, ℝ))
    (he : N.toExtMetric = weylMet M.toExtMetric (fun x => Real.exp (ξ * f x)))
    (hb : Bound M θ) : Bound N θ := by
  intro R
  obtain ⟨m₀, C, hm₀, hC, hc⟩ := hb R
  obtain ⟨B, -, hB⟩ := A16.exists_bound f (R + 10)
  refine ⟨m₀, Real.exp (ξ * B) * C, hm₀, mul_nonneg (Real.exp_pos _).le hC, ?_⟩
  intro m hm x hx y hy hxy
  have hf : ∀ w ∈ cbox x (10 * Real.exp (-m)), Real.exp (ξ * f w) ≤ Real.exp (ξ * B) := by
    intro w hw
    have hs : w ∈ cbox (0 : Space d) (R + 10) := fun i => by
      have h1 := hw i
      have h2 := hx i
      have h3 := abs_sub_le (w i) (x i) ((0 : Space d) i)
      have h4 : Real.exp (-(m : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 m.cast_nonneg)
      linarith
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hB w hs) hξ.le)
  rw [he]
  refine (Proofs.intDist_weylMet_le hM (by fun_prop) (fun x => Real.exp_pos _) (Real.exp_pos _) hf x y).trans
    ((mul_le_mul' le_rfl (hc m hm x hx y hy hxy)).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc]

 theorem plus_cont_bound [NeZero d] {ξ θ : ℝ} (hd : 2 ≤ d) (hξ : 0 < ξ)
    {D : Distribution d → LSCMetric (Space d)}
    (hD : IsStrongMetric ξ (SubcriticalLimit.Mx.qd d) D) (hfin : FixedFinite D)
    (hθ : 0 < θ) (hθc : θ < ξ / (2 * SubcriticalLimit.Mx.qd d))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Distribution d) (hh : IsLGFPlusCont h P) :
    ∀ᵐ ω ∂P, Bound (D (h ω)) θ := by
  obtain ⟨g, f, hg, -, he⟩ := Field.exists_normalized hd hh
  filter_upwards [normalized_bound hd hξ hD hfin hθ hθc P g hg,
    A16.weyl_adm hξ hD.strong P g (SubcriticalLimit.ST.isLGFPlusCont hg)] with ω hb hw
  rw [he ω]
  exact hb.weyl hξ hw.1 (f ω) (hw.2 (f ω))

/-- The local logarithmic form, with no measurability assertion required. -/
def LogBound (M : LSCMetric (Space d)) (θ : ℝ) : Prop :=
  ∀ R : ℕ, ∃ C : ℝ, ∀ x y : Space d, ‖x‖ ≤ R → ‖y‖ ≤ R →
    0 < ‖x - y‖ → ‖x - y‖ ≤ 1 / 2 →
      M (x, y) ≤ ENNReal.ofReal (C * Real.log (1 / ‖x - y‖) ^ (-θ))

 theorem Bound.log {M : LSCMetric (Space d)} {θ : ℝ} (hb : Bound M θ)
    (hθ : 0 < θ) : LogBound M θ := by
  intro R
  obtain ⟨m₀, C, hm₀, hC, hc⟩ := hb R
  exact ⟨_, fun x y hx hy h0 h1 => SubcriticalLimit.A16.modulus_of_internal hθ hC hm₀ hc hx hy h0 h1⟩

 theorem LogBound.weaken {M : LSCMetric (Space d)} {θ θ' : ℝ}
    (hb : LogBound M θ') (hθ : θ ≤ θ') : LogBound M θ := by
  intro R
  obtain ⟨C, hc⟩ := hb R
  obtain ⟨c, -, hw⟩ := SubcriticalLimit.Skel.log_weaken hθ
  exact ⟨max C 0 * c, fun x y hx hy h0 h1 =>
    (hc x y hx hy h0 h1).trans (ENNReal.ofReal_le_ofReal (hw _ h0 h1 C))⟩

 theorem LogBound.global_bound {M : LSCMetric (Space d)} {θ : ℝ}
    (hb : LogBound M θ) (hθ : 0 < θ) (R : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ x y : Space d, ‖x‖ ≤ R → ‖y‖ ≤ R → M (x, y) ≤ ENNReal.ofReal B := by
  obtain ⟨C, hc⟩ := hb R
  let b := max C 0 * Real.log 2 ^ (-θ)
  have hb0 : 0 ≤ b := mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (Real.log_pos one_lt_two).le _)
  have hl : ∀ x y : Space d, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖x - y‖ ≤ 1 / 2 → M (x, y) ≤ ENNReal.ofReal b := by
    intro x y hx hy hxy
    rcases eq_or_ne x y with rfl | hne
    · rw [show M (x, x) = 0 from M.toExtMetric.self x]; exact zero_le
    have h0 : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hlog : Real.log 2 ≤ Real.log (1 / ‖x - y‖) :=
      Real.log_le_log two_pos (by rw [le_div_iff₀ h0]; linarith)
    refine (hc x y hx hy h0 hxy).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_nonpos (Real.log_pos one_lt_two) hlog (neg_nonpos.2 hθ.le))
      (Real.rpow_nonneg ((Real.log_pos one_lt_two).le.trans hlog) _) (le_max_right _ _)
  let N : ℕ := 4 * R + 1
  refine ⟨N * b + 1, by positivity, fun x y hx hy => ?_⟩
  have hxy : ‖x - y‖ ≤ (N : ℝ) * (1 / 2) := by
    have h := norm_sub_le x y
    dsimp [N]; push_cast; linarith
  refine (SubcriticalLimit.A16.le_of_subdivision M hl hx hy (by dsimp [N]; omega) hxy).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end CriticalFK.P01.Internal
