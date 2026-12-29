import CriticalFK.P57Circles
import CriticalFK.S32TruthTests

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P57.Boundary
open S31 (brownLaw brownGood brownRho brownQ brownQInf brownAlive)
open S32
abbrev circlePath (x n : ℝ) {U : Window} (h : Fld U) := S31.circlePath (x : ℂ) n h

lemma measurable_circle {U : Window} (x s : ℝ) :
    Measurable (fun h : Fld U => circle h x s) := P57.measurable_circle (x : ℂ) s

def splitting (hA : S31.A2_BrownianSplitting)
    {z r t₀ : ℝ} {K : Set ℝ} (ha : Admissible z r K t₀)
    {n : ℝ} (hn : t₀ ≤ n) := hA (z : ℂ) r _ t₀ (admissible_real_image ha) n hn

lemma real_mem {K : Set ℝ} {x : ℝ} (hx : x ∈ K) :
    (x : ℂ) ∈ (fun x : ℝ => (x : ℂ)) '' K := ⟨x, hx, rfl⟩

lemma real_dist (x y : ℝ) : ‖(x : ℂ) - (y : ℂ)‖ = ‖x - y‖ := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

lemma endpoint_exp_bound {b T δ R : ℝ} (hb : 0 ≤ b) (hT : 0 ≤ T)
    (hδ : δ ∈ Icc (0 : ℝ) gapMax) (hR : 0 ≤ R) :
    Real.exp ((criticalExponent - δ) * (b + criticalExponent * T - R) - (criticalExponent - δ) ^ 2 * T / 2) ≤
      Real.exp (criticalExponent * b + T - 2 * R / 3) := by
  apply Real.exp_le_exp.mpr
  have hc := criticalExponent_sq
  have hl : 2 / 3 ≤ criticalExponent - δ := by
    have hp := criticalExponent_pos
    have hd := hδ.2
    dsimp [gapMax] at hd
    have ha : 4 / 3 ≤ criticalExponent := by nlinarith
    linarith
  have h1 : 0 ≤ δ * b := mul_nonneg hδ.1 hb
  have h2 : 0 ≤ δ ^ 2 * T := mul_nonneg (sq_nonneg δ) hT
  have h3 : 0 ≤ (criticalExponent - δ - 2 / 3) * R := mul_nonneg (by linarith) hR
  have he := congrArg (fun a : ℝ => a * T) (suppression_exponent δ)
  nlinarith

lemma endpoint_weight_bound {b T δ R : ℝ} (hb : 0 ≤ b) (hT : 0 ≤ T)
    (hδ : δ ∈ Icc (0 : ℝ) gapMax) (hR : 0 ≤ R) :
    Real.exp ((criticalExponent - δ) * (b + criticalExponent * T - R) - (criticalExponent - δ) ^ 2 * T / 2) * weight δ R ≤
      12 * Real.exp (criticalExponent * b) * Real.exp (T - R / 2) := by
  have hw := weight_bounds hδ.1 hR
  have hRexp : 2 * R ≤ 12 * Real.exp (R / 6) := by
    linarith [Real.add_one_le_exp (R / 6)]
  calc
    _ ≤ Real.exp (criticalExponent * b + T - 2 * R / 3) * (12 * Real.exp (R / 6)) :=
      mul_le_mul (endpoint_exp_bound hb hT hδ hR) (hw.2.trans hRexp)
        hw.1 (Real.exp_pos _).le
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2 <;> ring

lemma goodDensity_bounds {U : Window} {b n T δ : ℝ} (hb : 0 ≤ b)
    (hT : 0 ≤ T) (hnT : n ≤ T) (hδ : δ ∈ Icc (0 : ℝ) gapMax)
    (h : Fld U) (x : ℝ) :
    0 ≤ goodDensity b n δ T h x ∧
      goodDensity b n δ T h x ≤
        12 * Real.exp (criticalExponent * b) * Real.exp (T - barrier T / 2) := by
  unfold goodDensity S32.Kernel.goodDensity
  split_ifs with hg
  · have hbar : 0 ≤ barrier T := Real.rpow_nonneg hT _
    have hR : barrier T ≤ deficit b h x T := hg T ⟨hnT, le_rfl⟩
    refine ⟨mul_nonneg (Real.exp_pos _).le (weight_bounds hδ.1 (hbar.trans hR)).1, ?_⟩
    have he := endpoint_weight_bound hb hT hδ (hbar.trans hR)
    have hid : b + criticalExponent * T - deficit b h x T = circle h x T := by unfold deficit S32.Kernel.deficit; ring
    rw [hid] at he
    exact he.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) (by positivity))
  · exact ⟨le_rfl, by positivity⟩

lemma goodSHDensity_bounds {U : Window} {b n T : ℝ} (hb : 0 ≤ b)
    (hT : 0 ≤ T) (hnT : n ≤ T) (h : Fld U) (x : ℝ) :
    0 ≤ goodSHDensity b n T h x ∧
      goodSHDensity b n T h x ≤
        12 * Real.exp (criticalExponent * b) * Real.sqrt T * Real.exp (T - barrier T / 2) := by
  unfold goodSHDensity S32.Kernel.goodSHDensity
  split_ifs with hg
  · have hbar : 0 ≤ barrier T := Real.rpow_nonneg hT _
    have hR : barrier T ≤ deficit b h x T := hg T ⟨hnT, le_rfl⟩
    refine ⟨mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le, ?_⟩
    have he : exponential criticalExponent T h x ≤ Real.exp (criticalExponent * b) *
        Real.exp (T - barrier T / 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp [deficit, S32.Kernel.deficit] at hR
      have hc := congrArg (fun a : ℝ => a * T) criticalExponent_sq
      have hl : 1 ≤ criticalExponent := by nlinarith [criticalExponent_pos, criticalExponent_sq]
      have hmul := mul_le_mul_of_nonneg_left hR criticalExponent_pos.le
      nlinarith
    calc
      _ ≤ Real.sqrt T * (Real.exp (criticalExponent * b) * Real.exp (T - barrier T / 2)) :=
        mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)
      _ ≤ _ := by
        have hn : 0 ≤ Real.sqrt T * (Real.exp (criticalExponent * b) *
          Real.exp (T - barrier T / 2)) := by positivity
        nlinarith
  · exact ⟨le_rfl, by positivity⟩

end CriticalFK.P57.Boundary
