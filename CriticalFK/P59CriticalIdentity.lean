import CriticalFK.P59Additive

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P59
open S31

lemma critical_time_tendsto : Tendsto (fun T : ℝ => ((0 : ℝ), T)) atTop criticalFilter := by
  apply Tendsto.prodMk _ tendsto_id
  exact tendsto_const_nhdsWithin (by norm_num)

lemma critical_identity (hA : S31.A3_Masses)
    {z : ℂ} {r : ℝ} {K : Set ℂ} {t₀ b T : ℝ}
    (ha : Admissible z r K t₀) (hb : 0 < b) (hT : t₀ ≤ T)
    (f : C(ℂ, ℝ)) (hf : NonnegTest K f) :
    ∀ᵐ h ∂S01.diskLaw z r, h ∈ ceiling K t₀ b →
      yMass b 0 T f h = 2 * derivMass T f h + 2 * b * addMass 0 T f h := by
  have hmass := ((hA z r K t₀ ha b hb).2 t₀ le_rfl T hT 0 (by norm_num)).2 f hf
  have hd := (hmass (fun h x => (2 * T - circle h x T) * exponential 2 T h x) (by simp)).2.1
  have hx := (hmass (exponential 2 T) (by simp)).2.1
  filter_upwards [hd, hx] with h hd hx hh
  dsimp only [yMass, derivMass, addMass, S31.mass]
  simp only [sub_zero]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hd.const_mul 2) (hx.const_mul (2 * b))]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    by_cases hk : x ∈ K
    · have hdef : 0 ≤ deficit b h x T := by
        have hc := hh x hk T hT
        dsimp [deficit]
        linarith
      simp only [max_eq_right hdef, S31.weight, ite_true]
      dsimp only [deficit]
      ring
    · simp only [test_eq_zero_off hf hk, zero_mul, mul_zero, add_zero]

lemma measurable_yMass {U : Window} (b δ T : ℝ) (f : C(ℂ, ℝ)) :
    Measurable (yMass (U := U) b δ T f) := by
  have hr : Measurable (fun p : Fld U × ℂ => max 0 (deficit b p.1 p.2 T)) :=
    measurable_const.max (measurable_const.sub (measurable_circle_fixed (U := U) T))
  have hw : Measurable (fun p : Fld U × ℂ => weight δ (max 0 (deficit b p.1 p.2 T))) := by
    by_cases hδ : δ = 0
    · simp only [S31.weight, hδ, ite_true]
      exact measurable_const.mul hr
    · simp only [S31.weight, hδ, ite_false]
      exact (measurable_const.sub (measurable_const.mul hr).exp).div_const δ
  exact measurable_mass (U := U) f ((measurable_exponential (U := U) (2 - δ) T).mul hw)

end CriticalFK.P59
