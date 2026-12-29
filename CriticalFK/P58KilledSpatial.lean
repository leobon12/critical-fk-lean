import CriticalFK.P58KilledMeans
import CriticalFK.P58Spatial

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P58
open S31

lemma circlePath_simultaneous {z : ℂ} {r : ℝ} {K : Set ℂ} {a u : ℝ}
    (ha : Admissible z r K a) (hu : a ≤ u) :
    ∀ᵐ h ∂S01.diskLaw z r, ∀ x ∈ K, ∀ t : ℝ≥0,
      circlePath x u h t = circle h x (u + t) - circle h x u := by
  filter_upwards [(P56.A3_Regularity_of z r ha.1).2 K a ha] with h hh
  intro x hx t
  apply MoT.S04L1.toC_apply
  have hc : Continuous (fun t : ℝ≥0 => circle h x (u + t)) :=
    hh.comp_continuous (continuous_const.prodMk (continuous_const.add NNReal.continuous_coe))
      (fun t => ⟨hx, hu.trans (le_add_of_nonneg_right t.2)⟩)
  exact continuous_sub.comp (hc.prodMk continuous_const)

lemma fieldKilled_spatial_measurable {z : ℂ} {r : ℝ} {K : Set ℂ} {a : ℝ}
    (ha : Admissible z r K a) {n T : ℝ} (haT : a ≤ T) (han : a ≤ n)
    (bad : Bool) (b γ : ℝ) {q : ℝ → ℝ} (mq : Measurable q)
    {f : C(ℂ, ℝ)} (hf : NonnegTest K f) :
    AEMeasurable (fun p : Fld (S01.diskWindow z r) × ℂ =>
      f p.2 * fieldKilled bad b a n γ T q p.1 p.2) ((S01.diskLaw z r).prod volume) := by
  let g : Fld (S01.diskWindow z r) × ℂ → ℝ × MoT.HalfPath := fun p =>
    (circle p.1 p.2 a, if p.2 ∈ K then circlePath p.2 a p.1 else 0)
  have mg : AEMeasurable g ((S01.diskLaw z r).prod volume) :=
    (measurable_circle_fixed_time _ a).aemeasurable.prodMk
      (circlePath_joint_aemeasurable ha le_rfl)
  have hm := (f.continuous.measurable.comp measurable_snd).aemeasurable.mul
    ((measurable_killedRaw bad b a n γ T mq).comp_aemeasurable mg)
  apply hm.congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (circlePath_simultaneous ha le_rfl)] with p hp
  dsimp only [Pi.mul_apply, Function.comp_def]
  by_cases hx : p.2 ∈ K
  · dsimp only [g]
    rw [if_pos hx, fieldKilled_raw haT han bad γ q p.1 p.2 (hp p.2 hx)]
  · simp only [test_eq_zero hf hx, zero_mul]

lemma fieldKilled_spatial_integrable {z : ℂ} {r : ℝ} {K : Set ℂ} {a : ℝ}
    (ha : Admissible z r K a) {b n T δ L : ℝ} (hb : 0 ≤ b) (haT : a ≤ T)
    (han : a ≤ n) (hδ : δ ∈ Icc (0 : ℝ) 1) (hL : 0 ≤ L)
    (bad : Bool) {q : ℝ → ℝ} (mq : Measurable q)
    (hq : ∀ R > 0, 0 ≤ q R ∧ q R ≤ L * (1 + R))
    {f : C(ℂ, ℝ)} (hf : NonnegTest K f) :
    Integrable (fun p : Fld (S01.diskWindow z r) × ℂ =>
      f p.2 * fieldKilled bad b a n (2 - δ) T q p.1 p.2) ((S01.diskLaw z r).prod volume) := by
  apply spatial_integrable_of_bound ha.2.1 hf
    (fieldKilled_spatial_measurable ha haT han bad b (2 - δ) mq hf).aestronglyMeasurable
    (mul_nonneg hL (Real.exp_pos _).le)
  intro h x _
  exact fieldKilled_bounds hb (by linarith [ha.2.2.2.1]) haT hδ hL hq bad n h x

lemma killed_mass_estimate (hA : S31.A2_BrownianSplitting)
    {z : ℂ} {r : ℝ} {K : Set ℂ} {a : ℝ} (ha : Admissible z r K a)
    {b n T δ L A : ℝ} (hb : 0 ≤ b) (haT : a ≤ T) (han : a ≤ n)
    (hδ : δ ∈ Icc (0 : ℝ) 1) (hL : 0 ≤ L) (hA0 : 0 ≤ A)
    (bad : Bool) {q : ℝ → ℝ} (mq : Measurable q)
    (hq : ∀ R > 0, 0 ≤ q R ∧ q R ≤ L * (1 + R))
    (hmean : ∀ R > 0, (∫ w in killedEvent bad δ a n T R,
      q (brownRho δ a R w T) ∂brownLaw) ≤ A * (1 + R))
    {f : C(ℂ, ℝ)} (hf : NonnegTest K f) :
    (∫ h, S31.mass f (fieldKilled bad b a n (2 - δ) T q) h ∂S01.diskLaw z r) ≤
      Real.exp (2 * b + 2 * a) * A * (∫ x, f x) := by
  let := diskLaw_probability z r
  have hi := fieldKilled_spatial_integrable ha hb haT han hδ hL bad mq hq hf
  change (∫ h, (∫ x, f x * fieldKilled bad b a n (2 - δ) T q h x) ∂S01.diskLaw z r) ≤ _
  rw [integral_integral_swap hi]
  calc
    _ ≤ ∫ x, f x * (Real.exp (2 * b + 2 * a) * A) := by
      apply integral_mono hi.integral_prod_right ((test_integrable ha.2.1 hf).mul_const _)
      intro x
      dsimp only
      rw [integral_const_mul]
      by_cases hx : x ∈ K
      · exact mul_le_mul_of_nonneg_left
          (fieldKilled_mean_bound hA ha hb haT han hδ hL hA0 bad mq hq hmean hx) (hf.2 x)
      · simp [test_eq_zero hf hx]
    _ = _ := by rw [integral_mul_const]; ring

end CriticalFK.P58
