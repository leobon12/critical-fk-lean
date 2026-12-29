import CriticalFK.P59BoundaryAdditive

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P59.Boundary
open S32

lemma critical_time_tendsto : Tendsto (fun T : ℝ => ((0 : ℝ), T)) atTop criticalFilter := by
  apply Tendsto.prodMk _ tendsto_id
  exact tendsto_const_nhdsWithin zero_mem_gap

lemma critical_identity (hA : S32.C0_Masses)
    {z : ℝ} {r : ℝ} {K : Set ℝ} {t₀ b T : ℝ}
    (ha : Admissible z r K t₀) (hb : 0 < b) (hT : t₀ ≤ T)
    (f : C(ℝ, ℝ)) (hf : NonnegTest K f) :
    ∀ᵐ h ∂S01.diskLaw z r, h ∈ ceiling K t₀ b →
      yMass b 0 T f h = 2 * derivMass T f h + 2 * b * addMass 0 T f h := by
  have hmass := ((hA z r K t₀ ha b hb).2 t₀ le_rfl T hT 0 zero_mem_gap).2 f hf
  have hd := (hmass (fun h x => (criticalExponent * T - circle h x T) * exponential criticalExponent T h x) (by simp)).2.1
  have hx := (hmass (exponential criticalExponent T) (by simp)).2.1
  filter_upwards [hd, hx] with h hd hx hh
  dsimp only [S32.yMass, S32.Kernel.yMass, S32.derivMass, S32.Kernel.derivMass, S32.addMass, S32.Kernel.addMass, S32.mass, S32.Kernel.mass]
  simp only [sub_zero]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hd.const_mul 2) (hx.const_mul (2 * b))]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    by_cases hk : x ∈ K
    · have hdef : 0 ≤ deficit b h x T := by
        have hc := hh x hk T hT
        dsimp [S32.deficit, S32.Kernel.deficit]
        linarith
      simp only [max_eq_right hdef, S32.weight, S31.weight, ite_true]
      dsimp only [S32.deficit, S32.Kernel.deficit]
      ring
    · simp only [test_eq_zero_off hf hk, zero_mul, mul_zero, add_zero]

lemma measurable_yMass {U : Window} (b δ T : ℝ) (f : C(ℝ, ℝ)) :
    Measurable (yMass (U := U) b δ T f) := by
  have hr : Measurable (fun p : Fld U × ℝ => max 0 (deficit b p.1 p.2 T)) :=
    measurable_const.max (measurable_const.sub (measurable_circle_fixed (U := U) T))
  have hw : Measurable (fun p : Fld U × ℝ => weight δ (max 0 (deficit b p.1 p.2 T))) := by
    by_cases hδ : δ = 0
    · simp only [S32.weight, S31.weight, hδ, ite_true]
      exact measurable_const.mul hr
    · simp only [S32.weight, S31.weight, hδ, ite_false]
      exact (measurable_const.sub (measurable_const.mul hr).exp).div_const δ
  exact measurable_mass (U := U) f ((measurable_exponential (U := U) (criticalExponent - δ) T).mul hw)

end CriticalFK.P59.Boundary
