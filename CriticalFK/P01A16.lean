import SubcriticalLimit.A16Det
import CriticalFK.P01A15Main
import CriticalFK.P01SkelMeas
import CriticalFK.P01Field
import SubcriticalLimit.Cn2Full
import AllChargeCovariance.SkeAll
import NonposCharge.Proofs.S11SolA

/-! The critical-charge family modulus for the normalized field `h`.
Weyl comparison transfers the fine-field estimate of `P01A15Main` to `h`.
The small-edge-probability hypothesis is discharged for the planar singleton
in `P01Internal` and `P01Plane`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open PositiveQMetric NonposCharge CriticalFK.P01.Skel
open AllChargeCovariance (IsStrongMetric)
open HigherDimLQGMetric (addFun ofCont normLGFLaw)
open HigherDimLFPP.DGZ (latPt cbox obox isOpen_obox convex_obox)
open HigherDimLFPP.Perc (Zd LAdj)
open SubcriticalLimit.A16 (modulus_of_internal)
open scoped NNReal ENNReal

namespace CriticalFK.P01.A16

variable {cmax : ℝ} {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {D : ℝ → Distribution d → LSCMetric (Space d)} {Λ : Set ℝ}

/-- Weyl scaling in the metric realization, valid also in dimension two. -/
theorem weyl_adm {ζ q : ℝ} (hζ : 0 < ζ)
    {M : Distribution d → LSCMetric (Space d)} (hM : NonposCharge.IsStrongExpMetric ζ q M)
    (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → Distribution d)
    (hg : HigherDimLQGMetric.IsLGFPlusCont g P) :
    ∀ᵐ ω ∂P, IsLocallyRegular (M (g ω)).toExtMetric ∧
      ∀ f : C(Space d, ℝ), (M (addFun (g ω) f)).toExtMetric =
        weylMet (M (g ω)).toExtMetric (fun x => Real.exp (ζ * f x)) := by
  filter_upwards [hM.weyl P g hg, GeodesicThickness.Can.ae_locallyRegular hζ hM P g hg] with ω hw hr
  refine ⟨hr, fun f => ExtMetric.ext fun ⟨x, y⟩ => ?_⟩
  exact (hw f x y).trans (hr.weylMet_apply (by fun_prop) (fun x => Real.exp_pos _) (x, y)).symm

/-! ### The Weyl law between `X` and `h` -/

/-- `D_h = e^{ζG} · D_X` and `D_X = e^{-ζG} · D_h`, almost surely for all `ζ ∈ Λ` -/
theorem ae_weyl (hd : 2 ≤ d) (S : Setup K P) (hD : IsFam cmax Λ D) : ∀ᵐ ω ∂P, ∀ ζ ∈ Λ,
    IsLocallyRegular (D ζ (S.Hfine ω)).toExtMetric ∧ IsLocallyRegular (D ζ (S.h ω)).toExtMetric ∧
    (D ζ (S.h ω)).toExtMetric = weylMet (D ζ (S.Hfine ω)).toExtMetric (fun x => Real.exp (ζ * S.G ω x)) ∧
    (D ζ (S.Hfine ω)).toExtMetric = weylMet (D ζ (S.h ω)).toExtMetric (fun x => Real.exp (ζ * (-S.G ω) x)) := by
  have := S.isProbabilityMeasure
  refine (ae_ball_iff hD.countable).2 fun ζ hζ => ?_
  have hZ := (hD.strong ζ hζ).strong
  have h0 := (hD.subset hζ).1
  filter_upwards [weyl_adm h0 hZ P _ (Field.isLGFPlusCont_Hfine hd S),
    weyl_adm h0 hZ P _ (SubcriticalLimit.ST.isLGFPlusCont (Field.normalized_setup hd S))] with ω h1 h2
  refine ⟨h1.1, h2.1, h1.2 (S.G ω), ?_⟩
  have h3 : addFun (S.h ω) (-S.G ω) = S.Hfine ω := by
    change S.Hfine ω + ofCont (S.G ω) + ofCont (-S.G ω) = S.Hfine ω
    rw [add_assoc, ← HigherDimLQGMetric.ofCont_add, add_neg_cancel, HigherDimLQGMetric.ofCont_zero, add_zero]
  rw [← h2.2 (-S.G ω), h3]

omit [NeZero d] in
theorem exists_bound (f : C(Space d, ℝ)) (r : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ cbox (0 : Space d) r, f x ≤ B := by
  obtain ⟨B, hB⟩ := (Skel.isCompact_cbox (0 : Space d) r).bddAbove_image f.continuous.continuousOn
  exact ⟨max B 0, le_max_right _ _, fun x hx => (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩

/-! ### The family -/

/-- events of probability `≥ 1 - ε` for every `ε > 0` -/
theorem ae_of_forall_eps {p : Ω → Prop} (h : ∀ ε : ℝ, 0 < ε → ∃ E : Set Ω, P Eᶜ ≤ ENNReal.ofReal ε ∧ ∀ ω ∈ E, p ω) : ∀ᵐ ω ∂P, p ω := by
  rw [ae_iff]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  obtain ⟨E, hE, hp⟩ := h ε hε
  rw [zero_add]
  refine (measure_mono fun ω (hω : ¬ p ω) hc => hω (hp ω hc)).trans (hE.trans_eq (ENNReal.ofReal_coe_nnreal))

/-- **The modulus for `h`, for a family.** `p₀` depends on `(d, K, cmax)` only; almost surely one constant for all `ζ ∈ Λ`. -/
theorem ae_family (hd : 2 ≤ d) (h15 : StA15 d cmax) (K : NoiseKernel d) : ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
    (Λ : Set ℝ) (D : ℝ → Distribution d → LSCMetric (Space d)), IsFam cmax Λ D → ∀ cm θ : ℝ, 0 < cm → (∀ ζ ∈ Λ, cm ≤ ζ) → 0 < θ → θ < cm / (2 * √(2 * d)) →
      ∀ A : ℝ, 0 < A → pE S D Λ A ≤ ENNReal.ofReal p₀ → ∀ᵐ ω ∂P, ∀ R : ℕ,
        (∃ C : ℝ, ∀ ζ ∈ Λ, ∀ x y : Space d, ‖x‖ ≤ R → ‖y‖ ≤ R → 0 < ‖x - y‖ → ‖x - y‖ ≤ 1 / 2 → D ζ (S.h ω) (x, y) ≤ ENNReal.ofReal (C * Real.log (1 / ‖x - y‖) ^ (-θ))) ∧
        ∃ (m₀ : ℕ) (C : ℝ), 1 ≤ m₀ ∧ 0 ≤ C ∧ ∀ ζ ∈ Λ, ∀ m : ℕ, m₀ ≤ m → ∀ x ∈ cbox (0 : Space d) R, ∀ y ∈ cbox (0 : Space d) R, y ∈ cbox x (Real.exp (-m)) →
          intDist (D ζ (S.h ω)).toExtMetric (cbox x (10 * Real.exp (-m))) x y ≤ ENNReal.ofReal (C * (m : ℝ) ^ (-θ)) := by
  obtain ⟨p₀, hp₀, H⟩ := h15 K
  refine ⟨p₀, hp₀, fun {Ω} _ {P} S Λ D hD cm θ hcm hcmΛ hθ hθ' A hA hpE => ae_all_iff.2 fun R => ?_⟩
  -- the bound for `X`
  have h1 : ∀ᵐ ω ∂P, ∃ (m₀ : ℕ) (C₀ : ℝ), 1 ≤ m₀ ∧ 0 < C₀ ∧ ∀ ζ ∈ Λ, ∀ m : ℕ, m₀ ≤ m → ∀ x ∈ cbox (0 : Space d) R, ∀ y ∈ cbox (0 : Space d) R, y ∈ cbox x (Real.exp (-m)) →
      intDist (D ζ (S.Hfine ω)).toExtMetric (cbox x (10 * Real.exp (-m))) x y ≤ ENNReal.ofReal (C₀ * A * (m : ℝ) ^ (-θ)) := by
    refine ae_of_forall_eps fun ε hε => ?_
    obtain ⟨m₀, C₀, hm₀, hC₀, h⟩ := H S R cm θ ε hcm hθ hθ' hε
    obtain ⟨E, -, hE, hE'⟩ := h Λ D hD hcmΛ A hA hpE
    exact ⟨E, hE, fun ω hω => ⟨m₀, C₀, hm₀, hC₀, hE' ω hω⟩⟩
  filter_upwards [h1, ae_weyl hd S hD] with ω ⟨m₀, C₀, hm₀, hC₀, h2⟩ hW
  obtain ⟨B, hB0, hB⟩ := exists_bound (S.G ω) (R + 10)
  set M : ℝ := Real.exp (cmax * B) with hM
  have hC : 0 ≤ M * (C₀ * A) := by positivity
  have hint : ∀ ζ ∈ Λ, ∀ m : ℕ, m₀ ≤ m → ∀ x ∈ cbox (0 : Space d) R, ∀ y ∈ cbox (0 : Space d) R, y ∈ cbox x (Real.exp (-m)) →
      intDist (D ζ (S.h ω)).toExtMetric (cbox x (10 * Real.exp (-m))) x y ≤ ENNReal.ofReal (M * (C₀ * A) * (m : ℝ) ^ (-θ)) := by
    intro ζ hζ m hm x hx y hy hxy
    obtain ⟨h3, -, h4, -⟩ := hW ζ hζ
    have hsub : ∀ w ∈ cbox x (10 * Real.exp (-m)), Real.exp (ζ * S.G ω w) ≤ M := fun w hw => by
      have h5 : w ∈ cbox (0 : Space d) (R + 10) := fun i => by
        have h6 := hw i
        have h7 := hx i
        have h8 := abs_sub_le (w i) (x i) ((0 : Space d) i)
        have h9 : Real.exp (-(m : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 m.cast_nonneg)
        linarith
      have h10 := hD.subset hζ
      exact Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left (hB w h5) h10.1.le).trans (mul_le_mul_of_nonneg_right h10.2 hB0))
    rw [h4]
    refine (Proofs.intDist_weylMet_le h3 (by fun_prop) (fun x => Real.exp_pos _) (Real.exp_pos _) hsub x y).trans ((mul_le_mul' le_rfl (h2 ζ hζ m hm x hx y hy hxy)).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc]
  exact ⟨⟨_, fun ζ hζ x y hx hy h0 h1 => modulus_of_internal hθ hC hm₀ (hint ζ hζ) hx hy h0 h1⟩, m₀, _, hm₀, hC, hint⟩


end CriticalFK.P01.A16
