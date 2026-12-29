import CriticalFK.P58BoundaryGoodSpatial
import CriticalFK.P58BoundaryKilledSpatial

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P58.Boundary
open S31 (brownLaw brownRho brownAlive brownBad brownGood)
open S32

lemma badDensity_field {U : Window} (b a n δ T : ℝ) :
    badDensity (U := U) b a n δ T = fieldKilled true b a n (criticalExponent - δ) T (weight δ) := by
  funext h x
  simp only [fieldKilled, S32.Kernel.badDensity, true_implies]

lemma badSHDensity_field {U : Window} (b a n T : ℝ) :
    badSHDensity (U := U) b a n T = fieldKilled true b a n (criticalExponent - 0) T (fun _ => Real.sqrt T) := by
  funext h x
  simp only [fieldKilled, S32.Kernel.badSHDensity, true_implies, sub_zero, mul_comm]

lemma ceiling_alive {U : Window} {K : Set ℝ} {a b T : ℝ} {h : Fld U}
    (hh : h ∈ ceiling K a b) {x : ℝ} (hx : x ∈ K) : aliveEvent b a T h x := by
  intro s hs
  have he := hh x hx s hs.1
  dsimp [S32.deficit, S32.Kernel.deficit]
  linarith

lemma bad_decomposition {z : ℝ} {r : ℝ} {K : Set ℝ} {a : ℝ}
    (ha : Admissible z r K a) {b n T δ : ℝ} (hb : 0 ≤ b) (hn : a ≤ n) (hT : n ≤ T)
    (hδ : δ ∈ Icc (0 : ℝ) gapMax) {f : C(ℝ, ℝ)} (hf : NonnegTest K f) :
    ∀ᵐ h ∂S01.diskLaw z r, h ∈ ceiling K a b →
      yMass b δ T f h = S32.mass f (goodDensity b n δ T) h + S32.mass f (badDensity b a n δ T) h ∧
      Real.sqrt T * addMass 0 T f h =
        S32.mass f (goodSHDensity b n T) h + S32.mass f (badSHDensity b a n T) h := by
  letI := diskLaw_probability z r
  have hT0 : 0 ≤ T := le_trans (by linarith [ha.2.2.2.1]) (hn.trans hT)
  have hqw : ∀ R > (0 : ℝ), 0 ≤ weight δ R ∧ weight δ R ≤ 2 * (1 + R) := by
    intro R hR
    have hw := P57.weight_bounds hδ.1 hR.le
    exact ⟨hw.1, hw.2.trans (by linarith)⟩
  have hqs : ∀ R > (0 : ℝ), 0 ≤ Real.sqrt T ∧ Real.sqrt T ≤ Real.sqrt T * (1 + R) := by
    intro R hR
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    nlinarith [mul_nonneg (Real.sqrt_nonneg T) hR.le]
  have hw := fieldKilled_spatial_integrable ha hb (hn.trans hT) hn hδ
    (by norm_num : (0 : ℝ) ≤ 2) true (P57.continuous_weight δ).measurable hqw hf
  have hs := fieldKilled_spatial_integrable ha hb (hn.trans hT) hn (show (0 : ℝ) ∈ Icc 0 gapMax from ⟨le_rfl, gapMax_mem.1.le⟩)
    (Real.sqrt_nonneg T) true measurable_const hqs hf
  rw [← badDensity_field] at hw
  rw [← badSHDensity_field] at hs
  have hgw := good_spatial_integrable ha hb hn hT (k := some δ)
    (fun d hd => by cases hd; exact hδ) hf
  have hgs := good_spatial_integrable ha hb hn hT (k := none) (fun d hd => by cases hd) hf
  filter_upwards [hw.prod_right_ae, hs.prod_right_ae, hgw.prod_right_ae, hgs.prod_right_ae]
    with h hbw hbs hgw hgs
  intro hceil
  constructor
  · change (∫ x, f x * (exponential (criticalExponent - δ) T h x * weight δ (max 0 (deficit b h x T)))) =
      (∫ x, f x * goodDensity b n δ T h x) + ∫ x, f x * badDensity b a n δ T h x
    change Integrable (fun x => f x * goodDensity b n δ T h x) volume at hgw
    rw [← integral_add hgw hbw]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      dsimp only
      by_cases hx : x ∈ K
      · have hA := ceiling_alive (T := T) hceil hx
        have hR := hA T ⟨hn.trans hT, le_rfl⟩
        rw [max_eq_right hR.le]
        by_cases hg : goodEvent b n T h x <;>
          simp [S32.Kernel.goodDensity, S32.Kernel.badDensity, hg, hA]
      · simp [test_eq_zero hf hx]
  · change Real.sqrt T * (∫ x, f x * exponential (criticalExponent - 0) T h x) =
      (∫ x, f x * goodSHDensity b n T h x) + ∫ x, f x * badSHDensity b a n T h x
    change Integrable (fun x => f x * goodSHDensity b n T h x) volume at hgs
    rw [← integral_const_mul, ← integral_add hgs hbs]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      dsimp only
      by_cases hx : x ∈ K
      · have hA := ceiling_alive (T := T) hceil hx
        by_cases hg : goodEvent b n T h x <;>
          simp [S32.Kernel.goodSHDensity, S32.Kernel.badSHDensity, hg, hA, mul_left_comm]
      · simp [test_eq_zero hf hx]

/-- The bad means have one constant before all cutoff and test parameters. -/
theorem badMass_of_splitting_lateVisits (hA : S31.A2_BrownianSplitting)
    (hB : S31.B2_LateVisits) (hS : S31.B4_LateVisits) : S32.D2_BadMass := by
  intro z r K a ha b hb
  obtain ⟨Cw, hCw, hw⟩ := hB
  obtain ⟨Cs, hCs, hs⟩ := hS
  let E := startBound b a
  let V := (volume K).toReal
  refine ⟨E * (Cw + Cs) * (V + 1), mul_pos (mul_pos (startBound_pos _ _) (by linarith))
    (by dsimp [V]; positivity), ?_⟩
  intro n hn T hT δ hδ f hf M hM hfM
  have ha0 : 0 ≤ a := by linarith [ha.2.2.2.1]
  have han : a ≤ n := by linarith
  have hnT : n ≤ T := by linarith
  have haT := han.trans hnT
  have hn0 : 0 ≤ n := ha0.trans han
  have hT0 : 0 ≤ T := hn0.trans hnT
  have hqw : ∀ R > (0 : ℝ), 0 ≤ weight δ R ∧ weight δ R ≤ 2 * (1 + R) := by
    intro R hR
    have h := P57.weight_bounds hδ.1 hR.le
    exact ⟨h.1, h.2.trans (by linarith)⟩
  have hqs : ∀ R > (0 : ℝ), 0 ≤ Real.sqrt T ∧ Real.sqrt T ≤ Real.sqrt T * (1 + R) := by
    intro R hR
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    nlinarith [mul_nonneg (Real.sqrt_nonneg T) hR.le]
  have hpow : 0 ≤ n ^ (-1 / 8 : ℝ) := Real.rpow_nonneg hn0 _
  have hpows : 0 ≤ n ^ (-1 / 8 : ℝ) + T ^ (-1 / 8 : ℝ) :=
    add_nonneg hpow (Real.rpow_nonneg hT0 _)
  have hfac (D g : ℝ) (hD : 0 ≤ D) (hD' : D ≤ Cw + Cs) (hg : 0 ≤ g) :
      E * (D * g) * (∫ x, f x) ≤ E * (Cw + Cs) * (V + 1) * M * g := by
    calc
      _ ≤ E * (D * g) * (M * V) := mul_le_mul_of_nonneg_left
        (test_integral_bound ha.2.1 hf hM hfM) (by dsimp [E, startBound]; positivity)
      _ ≤ E * ((Cw + Cs) * g) * (M * V) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD' hg) (startBound_pos _ _).le)
        (mul_nonneg hM ENNReal.toReal_nonneg)
      _ ≤ E * ((Cw + Cs) * g) * (M * (V + 1)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith : V ≤ V + 1) hM) (by dsimp [E, startBound]; positivity)
      _ = _ := by ring
  have hmeanw (R : ℝ) (hR : 0 < R) :
      (∫ w in killedEvent true δ a n T R, weight δ (brownRho δ a R w T) ∂brownLaw) ≤
        (Cw * n ^ (-1 / 8 : ℝ)) * (1 + R) := by
    simpa only [killedEvent, ite_true, mul_right_comm] using hw a ha0 n hn T hnT δ (gapRange_subset hδ) R hR
  have hmeans (R : ℝ) (hR : 0 < R) :
      (∫ _ in killedEvent true 0 a n T R, Real.sqrt T ∂brownLaw) ≤
        (Cs * (n ^ (-1 / 8 : ℝ) + T ^ (-1 / 8 : ℝ))) * (1 + R) := by
    simpa [killedEvent, integral_const, measureReal_def, mul_comm, mul_left_comm, mul_assoc]
      using hs a ha0 n hn T hnT R hR
  have hmw := killed_mass_estimate hA ha hb.le haT han hδ (by norm_num : (0 : ℝ) ≤ 2)
    (mul_nonneg hCw.le hpow) true (P57.continuous_weight δ).measurable hqw hmeanw hf
  have hms := killed_mass_estimate hA ha hb.le haT han (show (0 : ℝ) ∈ Icc 0 gapMax from ⟨le_rfl, gapMax_mem.1.le⟩)
    (Real.sqrt_nonneg T) (mul_nonneg hCs.le hpows) true measurable_const hqs hmeans hf
  rw [← badDensity_field] at hmw
  rw [← badSHDensity_field] at hms
  refine ⟨bad_decomposition ha hb.le han hnT hδ hf, ?_,
    hmw.trans (hfac Cw _ hCw.le (by linarith) hpow), ?_,
    hms.trans (hfac Cs _ hCs.le (by linarith) hpows)⟩
  · apply integral_nonneg
    intro h
    apply integral_nonneg
    intro x
    apply mul_nonneg (hf.2 x)
    rw [badDensity_field]
    exact (fieldKilled_bounds hb.le hT0 haT hδ (by norm_num : (0 : ℝ) ≤ 2) hqw true n h x).1
  · apply integral_nonneg
    intro h
    apply integral_nonneg
    intro x
    apply mul_nonneg (hf.2 x)
    rw [badSHDensity_field]
    exact (fieldKilled_bounds hb.le hT0 haT (show (0 : ℝ) ∈ Icc 0 gapMax from ⟨le_rfl, gapMax_mem.1.le⟩)
      (Real.sqrt_nonneg T) hqs true n h x).1

end CriticalFK.P58.Boundary
