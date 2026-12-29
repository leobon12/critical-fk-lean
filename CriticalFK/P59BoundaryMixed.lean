import CriticalFK.P59BoundaryScalar

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P59.Boundary
open S32

lemma badSHMass_nonneg {U : Window} {K : Set ℝ} {f : C(ℝ, ℝ)}
    (hf : NonnegTest K f) (b t₀ n T : ℝ) (h : Fld U) :
    0 ≤ mass f (badSHDensity b t₀ n T) h := by
  apply integral_nonneg
  intro x
  dsimp only [S32.badSHDensity, S32.Kernel.badSHDensity]
  split_ifs
  · exact mul_nonneg (hf.2 x) (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
  · simp

lemma localized_mixed_cauchy (hA : S32.C0_Masses) (hC : S32.C4_L2Cauchy)
    (hD : S32.D2_BadMass) {z : ℝ} {r : ℝ} {K : Set ℝ} {t₀ b : ℝ}
    (ha : Admissible z r K t₀) (hb : 0 < b) (f : C(ℝ, ℝ)) (hf : NonnegTest K f) :
    TendstoInMeasure (S01.diskLaw z r)
      (fun p : ℝ × ℝ => (ceiling K t₀ b).indicator
        (fun h => Real.sqrt p.1 * addMass 0 p.1 f h - yMass b 0 p.2 f h / Real.sqrt (2 * Real.pi)))
      (atTop ×ˢ atTop) (fun _ => 0) := by
  letI := diskLaw_probability z r
  obtain ⟨M, hM, hfM⟩ := test_bound ha.2.1 hf
  obtain ⟨ε, hε, hgood⟩ := hC z r K t₀ ha b hb
  obtain ⟨C, hCpos, hbad⟩ := hD z r K t₀ ha b hb
  let q : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hq : 0 ≤ q := by dsimp [q]; positivity
  apply inMeasure_of_L2_L1_approx (2 * t₀ + 2)
    (a := fun n => (2 + q) * C * M * n ^ (-1 / 8 : ℝ))
    (b := fun n => 4 * M ^ 2 * ε n) (rpow_error_tendsto _)
    (by simpa using hε.const_mul (4 * M ^ 2))
  intro n hn
  have hnt : t₀ ≤ n := by linarith [ha.2.2.2.1]
  have hn0 : 0 < n := by linarith [ha.2.2.2.1]
  let G := fun p : ℝ × ℝ => fun h : Fld (S01.diskWindow z r) =>
    mass (U := S01.diskWindow z r) f (goodSHDensity b n p.1) h -
      q * mass (U := S01.diskWindow z r) f (goodDensity b n 0 p.2) h
  let Z := fun p : ℝ × ℝ => fun h : Fld (S01.diskWindow z r) =>
    mass (U := S01.diskWindow z r) f (badSHDensity b t₀ n p.1) h +
      q * mass (U := S01.diskWindow z r) f (badDensity b t₀ n 0 p.2) h
  refine ⟨G, Z, ?_, ?_⟩
  · filter_upwards [(eventually_ge_atTop (2 * n)).prod_mk (eventually_ge_atTop (2 * n))] with p hp
    have ht1 : n ≤ p.1 := by linarith [hp.1]
    have ht2 : n ≤ p.2 := by linarith [hp.2]
    have hn1 := badSHMass_nonneg (U := S01.diskWindow z r) hf b t₀ n p.1
    have hn2 := badMass_nonneg (U := S01.diskWindow z r) hf b t₀ n 0 p.2 (hnt.trans ht2) le_rfl
    have hi1 := (((hA z r K t₀ ha b hb).2 n hnt p.1 ht1 0 zero_mem_gap).2 f hf
      (badSHDensity b t₀ n p.1) (by simp)).2.2
    have hi2 := (((hA z r K t₀ ha b hb).2 n hnt p.2 ht2 0 zero_mem_gap).2 f hf
      (badDensity b t₀ n 0 p.2) (by simp)).2.2
    have hg1 := ((hgood n hn).2 f hf M hM hfM).1 none (by simp [KindOK]) p.1 hp.1
    have hg2 := ((hgood n hn).2 f hf M hM hfM).1 (some 0)
      (by intro δ he; cases he; exact zero_mem_gap) p.2 hp.2
    have hb1 := hbad n hn p.1 hp.1 0 zero_mem_gap f hf M hM hfM
    have hb2 := hbad n hn p.2 hp.2 0 zero_mem_gap f hf M hM hfM
    refine ⟨ae_of_all _ fun h => add_nonneg (hn1 h) (mul_nonneg hq (hn2 h)),
      hi1.add (hi2.const_mul q), (hg1.sub (hg2.const_mul q)).integrable_sq, ?_, ?_⟩
    · filter_upwards [hb1.1, hb2.1] with h hh1 hh2
      by_cases hh : h ∈ ceiling K t₀ b
      · rw [indicator_of_mem hh]
        apply abs_difference_decomposed (hh1 hh).2 (by rw [(hh2 hh).1]; dsimp [q]; ring)
          (hn1 h) (mul_nonneg hq (hn2 h))
      · rw [indicator_of_notMem hh, abs_zero]
        exact add_nonneg (abs_nonneg _) (add_nonneg (hn1 h) (mul_nonneg hq (hn2 h)))
    · have hpw : p.1 ^ (-1 / 8 : ℝ) ≤ n ^ (-1 / 8 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hn0 ht1 (by norm_num)
      dsimp only [Z]
      rw [integral_add hi1 (hi2.const_mul q), integral_const_mul]
      have hx := mul_le_mul_of_nonneg_left hb2.2.2.1 hq
      have hy := hb1.2.2.2.2.trans (mul_le_mul_of_nonneg_left
        (add_le_add_right hpw _) (mul_nonneg hCpos.le hM))
      nlinarith only [hx, hy]
  · intro ζ hζ
    simpa only [G, q, div_eq_mul_inv, mul_comm] using
      ((hgood n hn).2 f hf M hM hfM).2.2 ζ hζ

lemma sh_constant : 2 / Real.sqrt (2 * Real.pi) = Real.sqrt (2 / Real.pi) := by
  rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num)]
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hp : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.2 Real.pi_pos)
  have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  field_simp
  nlinarith only [h]

lemma sh_limit_of_derivative (hA : S32.C0_Masses) (hC : S32.C4_L2Cauchy)
    (hD1 : S32.D1_Ceilings) (hD2 : S32.D2_BadMass) (hE0 : S32.E0_JointAdditiveZero)
    {z : ℝ} {r : ℝ} (hr : 0 < r) {K : Set ℝ} (hK : IsCompact K)
    (hKD : K ⊆ edgeInterval z r) (f : C(ℝ, ℝ)) (hf : NonnegTest K f)
    {L : Fld (S01.diskWindow z r) → ℝ}
    (hL : TendstoInMeasure (S01.diskLaw z r) (fun T => derivMass T f) atTop L) :
    TendstoInMeasure (S01.diskLaw z r) (fun T h => Real.sqrt T * addMass 0 T f h)
      atTop (fun h => Real.sqrt (2 / Real.pi) * L h) := by
  letI := diskLaw_probability z r
  obtain ⟨t₀, ha, hceil⟩ := hD1 z r hr K hK hKD
  have hz := (hE0 z r hr K hK hKD f hf).comp critical_time_tendsto
  apply inMeasure_localize
  intro η hη
  have hcompl : Tendsto (fun b => 1 - S01.diskLaw z r (ceiling K t₀ b)) atTop (𝓝 0) := by
    simpa only [tsub_self] using ENNReal.Tendsto.sub
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ≥0∞)) atTop (𝓝 1)) hceil
      (Or.inl (by simp))
  obtain ⟨b, hb, hsmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hcompl.eventually (gt_mem_nhds hη))).exists
  let A := ceiling (U := S01.diskWindow z r) K t₀ b
  have hl : TendstoInMeasure (S01.diskLaw z r)
      (fun T => A.indicator (fun h => Real.sqrt T * addMass 0 T f h)) atTop
      (A.indicator (fun h => Real.sqrt (2 / Real.pi) * L h)) := by
    have hcl := inMeasure_const_mul (localized_critical_limit hA ha hb f hf hL hz)
      (Real.sqrt (2 * Real.pi))⁻¹
    have he : (fun h => (Real.sqrt (2 * Real.pi))⁻¹ * A.indicator (fun h => 2 * L h) h) =
        A.indicator (fun h => Real.sqrt (2 / Real.pi) * L h) := by
      funext h
      by_cases hh : h ∈ A
      · simp only [indicator_of_mem hh]
        rw [show (Real.sqrt (2 * Real.pi))⁻¹ * (2 * L h) =
          (2 / Real.sqrt (2 * Real.pi)) * L h by ring, sh_constant]
      · simp only [indicator_of_notMem hh, mul_zero]
    rw [he] at hcl
    apply inMeasure_of_product (k := (atTop : Filter ℝ)) ?_ hcl
    convert localized_mixed_cauchy hA hC hD2 ha hb f hf using 1
    funext p h
    dsimp only [A]
    by_cases hh : h ∈ ceiling (U := S01.diskWindow z r) K t₀ b
    · simp only [indicator_of_mem hh]; ring
    · simp only [indicator_of_notMem hh, sub_zero, mul_zero]
  refine ⟨A, fun T h => A.indicator (fun h => Real.sqrt T * addMass 0 T f h) h +
    Aᶜ.indicator (fun h => Real.sqrt (2 / Real.pi) * L h) h, ?_, ?_, ?_⟩
  · rw [measure_compl₀ (hA z r K t₀ ha b hb).1 (measure_ne_top _ _), measure_univ]
    exact hsmall.le
  · simpa only [indicator_add_compl_apply] using inMeasure_add hl
      (inMeasure_const (l := (atTop : Filter ℝ)) (Aᶜ.indicator (fun h => Real.sqrt (2 / Real.pi) * L h)))
  · exact Eventually.of_forall fun T => ae_of_all _ fun h hh => by
      simp only [indicator_of_mem hh, indicator_of_notMem (notMem_compl_iff.2 hh), add_zero]

end CriticalFK.P59.Boundary
