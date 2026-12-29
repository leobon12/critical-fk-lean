import CriticalFK.P58BoundaryKilledSpatial
import CriticalFK.P61BoundaryDensity

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P61.Boundary
open S32
open S31 (brownLaw brownAlive)

lemma measurable_weight_zero : Measurable (S31.weight 0) := by
  have he : S31.weight 0 = fun R => 2 * R := by funext R; simp [S31.weight]
  rw [he]
  fun_prop

lemma weight_zero_growth : ∀ R > 0, 0 ≤ S31.weight 0 R ∧ S31.weight 0 R ≤ 2*(1+R) := by
  intro R hR
  simp only [S31.weight, ite_true]
  constructor <;> linarith

lemma truncated_eq_field {U : Window} (b a T : ℝ) :
    (truncatedDensity (U := U) b a 0 T) =
      P58.Boundary.fieldKilled false b a a (criticalExponent-0) T (S31.weight 0) := by
  funext h x
  simp [truncatedDensity, S32.Kernel.truncatedDensity, P58.Boundary.fieldKilled]

lemma truncated_nonneg {U : Window} {a T : ℝ} (hT : a ≤ T) (b : ℝ)
    (h : Fld U) (x : ℝ) : 0 ≤ truncatedDensity b a 0 T h x := by
  unfold truncatedDensity S32.Kernel.truncatedDensity
  split_ifs with hh
  · exact mul_nonneg (Real.exp_pos _).le (by
      simp only [S31.weight, ite_true]
      exact mul_nonneg (by norm_num) (hh T ⟨hT, le_rfl⟩).le)
  · exact le_rfl

lemma truncated_initial {U : Window} (b a : ℝ) (h : Fld U) (x : ℝ) :
    truncatedDensity b a 0 a h x = exponential criticalExponent a h x * (2 * max 0 (deficit b h x a)) := by
  have he : aliveEvent b a a h x ↔ 0 < deficit b h x a := by
    simp [aliveEvent, S32.Kernel.aliveEvent]
  simp only [truncatedDensity, S32.Kernel.truncatedDensity, sub_zero, he, S31.weight, ite_true]
  split_ifs with hp
  · rw [max_eq_right hp.le]
  · rw [max_eq_left (le_of_not_gt hp), mul_zero, mul_zero]

lemma truncated_spatial_integrable {z : ℝ} {r : ℝ} {K : Set ℝ} {a b T : ℝ}
    (hA : Admissible z r K a) (hb : 0 ≤ b) (hT : a ≤ T)
    {f : C(ℝ, ℝ)} (hf : NonnegTest K f) :
    Integrable (fun p : Fld (S01.diskWindow z r) × ℝ =>
      f p.2 * truncatedDensity b a 0 T p.1 p.2) ((S01.diskLaw z r).prod volume) := by
  rw [truncated_eq_field]
  exact P58.Boundary.fieldKilled_spatial_integrable hA hb hT le_rfl ⟨le_rfl, gapMax_mem.1.le⟩
    (by norm_num) false measurable_weight_zero weight_zero_growth hf

lemma killed_raw_mean (hB : S31.B1_Harmonic) {a T : ℝ} (ha : 0 ≤ a) (hT : a ≤ T)
    (b β : ℝ) :
    (∫ w, P58.Boundary.killedRaw false b a a criticalExponent T (S31.weight 0) (β,w) ∂brownLaw) =
      Real.exp (criticalExponent*β-criticalExponent^2*a/2) * (2 * max 0 (b+criticalExponent*a-β)) := by
  rw [P58.Boundary.killedRaw_integral hT le_rfl false b criticalExponent β measurable_weight_zero]
  simp only [sub_self]
  by_cases hR : 0 < b+criticalExponent*a-β
  · rw [show P58.killedEvent false 0 a a T (b+criticalExponent*a-β) = brownAlive 0 a T (b+criticalExponent*a-β) from rfl,
      hB 0 ⟨le_rfl, zero_le_one⟩ a ha T hT _ hR, max_eq_right hR.le]
    simp only [S31.weight, ite_true]
  · rw [Measure.restrict_eq_zero.mpr (P58.killedEvent_null hT (le_of_not_gt hR) false 0 a),
      integral_zero_measure, max_eq_left (le_of_not_gt hR), mul_zero, mul_zero, mul_zero]

lemma truncated_point_mean (hA2 : S31.A2_BrownianSplitting) (hB : S31.B1_Harmonic)
    {z : ℝ} {r : ℝ} {K : Set ℝ} {a b T : ℝ}
    (hA : Admissible z r K a) (hb : 0 ≤ b) (hT : a ≤ T) {x : ℝ} (hx : x ∈ K) :
    (∫ h, truncatedDensity b a 0 T h x ∂S01.diskLaw z r) =
      ∫ h, truncatedDensity b a 0 a h x ∂S01.diskLaw z r := by
  letI := diskLaw_probability z r
  obtain ⟨hm, _, _, hp⟩ := (hA2 z r _ a (admissible_real_image hA) a le_rfl).1 (x : ℂ) ⟨x, hx, rfl⟩
  have mX : AEMeasurable (fun h => circle h x a) (S01.diskLaw z r) :=
    (P58.Boundary.measurable_circle (U := S01.diskWindow z r) x a).aemeasurable
  have h0 : 0 ≤ a := by linarith [hA.2.2.2.1]
  let Q := ((S01.diskLaw z r).map (fun h => circle h x a)).prod brownLaw
  have hc (t : ℝ) (ht : a ≤ t) :
      (∫ h, truncatedDensity b a 0 t h x ∂S01.diskLaw z r) =
        ∫ β, Real.exp (criticalExponent*β-criticalExponent^2*a/2) * (2 * max 0 (b+criticalExponent*a-β))
          ∂(S01.diskLaw z r).map (fun h => circle h x a) := by
    have hi : Integrable (P58.Boundary.killedRaw false b a a (criticalExponent-0) t (S31.weight 0)) Q :=
      P58.Boundary.integrable_killedRaw Q measurable_id.aemeasurable hb (h0.trans ht) ht
        ⟨le_rfl, gapMax_mem.1.le⟩ (by norm_num) measurable_weight_zero weight_zero_growth false a
    rw [truncated_eq_field]
    calc
      _ = ∫ h, P58.Boundary.killedRaw false b a a (criticalExponent-0) t (S31.weight 0)
          (circle h x a, P58.Boundary.circlePath x a h) ∂S01.diskLaw z r :=
        integral_congr_ae (hp.mono fun h hh => P58.Boundary.fieldKilled_raw ht le_rfl false _ _ h x hh)
      _ = ∫ p, P58.Boundary.killedRaw false b a a (criticalExponent-0) t (S31.weight 0) p ∂Q := by
        dsimp only [Q]
        rw [← P58.Boundary.starting_future_law hA2 hA hx]
        exact (integral_map (mX.prodMk hm)
          (P58.Boundary.measurable_killedRaw false b a a (criticalExponent-0) t measurable_weight_zero).aestronglyMeasurable).symm
      _ = _ := by
        rw [integral_prod _ hi]
        simp only [sub_zero, killed_raw_mean hB h0 ht]
  exact (hc T hT).trans (hc a le_rfl).symm

lemma truncated_mass_mean (hA2 : S31.A2_BrownianSplitting) (hB : S31.B1_Harmonic)
    {z : ℝ} {r : ℝ} {K : Set ℝ} {a b T : ℝ}
    (hA : Admissible z r K a) (hb : 0 ≤ b) (hT : a ≤ T)
    {f : C(ℝ, ℝ)} (hf : NonnegTest K f) :
    (∫ h, mass f (truncatedDensity b a 0 T) h ∂S01.diskLaw z r) =
      ∫ h, mass f (truncatedDensity b a 0 a) h ∂S01.diskLaw z r := by
  letI := diskLaw_probability z r
  unfold S32.mass S32.Kernel.mass
  conv_lhs => rw [integral_integral_swap (truncated_spatial_integrable hA hb hT hf)]
  conv_rhs => rw [integral_integral_swap (truncated_spatial_integrable hA hb le_rfl hf)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    dsimp only
    rw [integral_const_mul, integral_const_mul]
    by_cases hx : x ∈ K
    · rw [truncated_point_mean hA2 hB hA hb hT hx]
    · simp only [P58.Boundary.test_eq_zero hf hx, zero_mul]

end CriticalFK.P61.Boundary
