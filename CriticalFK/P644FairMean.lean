import CriticalFK.P644FairImage2

/-! P644, sixth part: the mean of two preliminary couplings with the same law of the loops. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open IGBlueprint hiding Wall
open IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P644.Fair
open S10

/-- The mean of two measures. -/
def half {X : Type} [MeasurableSpace X] (μ ν : Measure X) : Measure X := (2⁻¹ : ℝ≥0∞) • μ + (2⁻¹ : ℝ≥0∞) • ν

section
variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]

theorem half_self (μ : Measure X) : half μ μ = μ := by
  unfold half; rw [← add_smul, ENNReal.inv_two_add_inv_two, one_smul]

theorem half_map (μ ν : Measure X) {f : X → Z} (hf : Measurable f) : (half μ ν).map f = half (μ.map f) (ν.map f) := by
  unfold half; rw [Measure.map_add _ _ hf, Measure.map_smul (hf := hf.aemeasurable), Measure.map_smul (hf := hf.aemeasurable)]

theorem ae_half {μ ν : Measure X} {P : X → Prop} (h1 : ∀ᵐ x ∂μ, P x) (h2 : ∀ᵐ x ∂ν, P x) : ∀ᵐ x ∂half μ ν, P x :=
  ae_add_measure_iff.2 ⟨Measure.ae_smul_measure h1 _, Measure.ae_smul_measure h2 _⟩

theorem half_le (μ ν : Measure X) : half μ ν ≤ μ + ν := by
  have h : ∀ ρ : Measure X, (2⁻¹ : ℝ≥0∞) • ρ ≤ ρ := fun ρ => Measure.le_iff'.2 fun s => by
    rw [Measure.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left' (ENNReal.inv_le_one.2 one_le_two)
  exact add_le_add (h μ) (h ν)

theorem half_ge (μ ν : Measure X) {s : Set X} (h : half μ ν s < ∞) : μ s < ∞ ∧ ν s < ∞ := by
  have e : half μ ν s = 2⁻¹ * μ s + 2⁻¹ * ν s := rfl
  rw [e, ENNReal.add_lt_top] at h
  have h0 : (2⁻¹ : ℝ≥0∞) ≠ 0 := by simp
  exact ⟨ENNReal.lt_top_of_mul_ne_top_right h.1.ne h0, ENNReal.lt_top_of_mul_ne_top_right h.2.ne h0⟩

theorem half_integral {μ ν : Measure X} {s : Set X} {f g : X → ℂ} (h1 : IntegrableOn f s μ) (h2 : IntegrableOn f s ν)
    (h3 : IntegrableOn g s μ) (h4 : IntegrableOn g s ν) (h5 : ∫ x in s, f x ∂μ = ∫ x in s, g x ∂μ)
    (h6 : ∫ x in s, f x ∂ν = ∫ x in s, g x ∂ν) : ∫ x in s, f x ∂half μ ν = ∫ x in s, g x ∂half μ ν := by
  have h0 : (2⁻¹ : ℝ≥0∞) ≠ ∞ := by simp
  have k : ∀ q : X → ℂ, IntegrableOn q s μ → IntegrableOn q s ν → ∫ x in s, q x ∂half μ ν =
      (2⁻¹ : ℝ≥0∞).toReal • ∫ x in s, q x ∂μ + (2⁻¹ : ℝ≥0∞).toReal • ∫ x in s, q x ∂ν := fun q a b => by
    unfold half
    rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
      integral_add_measure (Integrable.smul_measure a h0) (Integrable.smul_measure b h0),
      integral_smul_measure, integral_smul_measure]
  rw [k f h1 h2, k g h3 h4, h5, h6]
end

theorem campbell_half (Q Q' : Measure WallSample) :
    wallCampbell (half Q Q') = half (wallCampbell Q) (wallCampbell Q') := by
  have hq : ∀ n, Measurable fun x : WallSample => ((x, selectedWall x.2 n) : PalmSample) :=
    fun n => measurable_id.prodMk ((P203.measurable_selectedWall n).comp measurable_snd)
  refine Measure.ext fun s hs => ?_
  have e : half (wallCampbell Q) (wallCampbell Q') s = 2⁻¹ * wallCampbell Q s + 2⁻¹ * wallCampbell Q' s := rfl
  rw [e]
  unfold wallCampbell
  rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs, Measure.sum_apply _ hs, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine tsum_congr fun n => ?_
  have e2 : (half Q Q').restrict {x | (x.2 n).isSome} =
      half (Q.restrict {x | (x.2 n).isSome}) (Q'.restrict {x | (x.2 n).isSome}) := by
    unfold half; rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul]
  rw [e2, half_map _ _ (hq n)]
  rfl

theorem int_lhs {p : Bool} {Q : Measure WallSample} (hQ : PreliminaryCoupling p Q) (φ ψ : PlaneTest) {E : Set PalmSample}
    (hfin : wallCampbell Q E < ∞) :
    IntegrableOn (fun x : PalmSample => cis (liftAtWall x.1.1 x.2 φ + liftAtWall x.1.1 x.2 ψ)) E (wallCampbell Q) := by
  have hfr : IsFiniteMeasure ((wallCampbell Q).restrict E) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have h1 : Measurable fun T : PlaneField => cis (T φ + T ψ) := Lib.N27_1Fin.cis_cont.measurable.comp
    ((measurable_distOn_apply φ).add (measurable_distOn_apply ψ))
  exact Integrable.of_bound (h1.comp_aemeasurable
    (P205.lift_aem hQ.2.2.2.2.2 (P1013.ae_counted_valid hQ))).aestronglyMeasurable.restrict 1
    (ae_of_all _ fun x => (Lib.N27_1Fin.norm_cis_one _).le)

theorem int_rhs {p : Bool} {Q : Measure WallSample} (hQ : PreliminaryCoupling p Q) (φ ψ : PlaneTest) {B : Set Wall}
    (hB : MeasurableSet B) (hfin : wallCampbell Q (Prod.snd ⁻¹' B) < ∞)
    (hs : ∀ W ∈ B, tsupport φ ⊆ points (sideWindow W .left) ∧ tsupport ψ ⊆ points (sideWindow W .right)) :
    IntegrableOn (fun x : PalmSample => charGaussian (x.2.datum .left * mass φ + x.2.datum .right * mass ψ)
      (greenCov (points (sideWindow x.2 .left)) φ φ + greenCov (points (sideWindow x.2 .right)) ψ ψ))
      (Prod.snd ⁻¹' B) (wallCampbell Q) := by
  have hfr : IsFiniteMeasure ((wallCampbell Q).restrict (Prod.snd ⁻¹' B)) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hv := P1013.ae_counted_valid hQ
  have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by unfold charGaussian; fun_prop
  have h1 : Measurable fun W : Wall => charGaussian (W.datum .left * mass φ + W.datum .right * mass ψ)
      (greenCov (points (P202.sw .left W)) φ φ + greenCov (points (P202.sw .right W)) ψ ψ) := hcc.measurable.comp
    ((((P202.measurable_datum .left).mul_const _).add ((P202.measurable_datum .right).mul_const _)).prodMk
      ((P202.measurable_green_sw .left φ).add (P202.measurable_green_sw .right ψ)))
  refine Integrable.of_bound (((h1.comp measurable_snd).aestronglyMeasurable.congr ?_).restrict) 1
    ((ae_restrict_iff' (measurable_snd hB)).2 ?_)
  · filter_upwards [hv] with y hy
    simp only [Function.comp, P202.sw_eq hy]
  · filter_upwards [hv] with y hy hyB
    exact P202.norm_charGaussian_le _ (add_nonneg (P209.var_nonneg hy (hs _ hyB).1) (P209.var_nonneg hy (hs _ hyB).2))

/-- **The mean of two couplings.** -/
theorem mean {p : Bool} {Q Q' : Measure WallSample} (hQ : PreliminaryCoupling p Q) (hQ' : PreliminaryCoupling p Q')
    (hl : Q'.map (fun x => unmarked x.2) = Q.map fun x => unmarked x.2) : PreliminaryCoupling p (half Q Q') := by
  have hP := hQ.1
  have hP' := hQ'.1
  have hH : IsProbabilityMeasure (half Q Q') := ⟨by
    show 2⁻¹ * Q univ + 2⁻¹ * Q' univ = 1
    rw [measure_univ, measure_univ, mul_one, ENNReal.inv_two_add_inv_two]⟩
  have hv := ae_half hQ.2.2.1 hQ'.2.2.1
  refine ⟨hH, ?_, hv, hQ.2.2.2.1, ?_, P203.wallCampbell_sigmaFinite (hv.mono fun _ h => h.1), ?_⟩
  · rw [half_map _ _ measurable_fst, hQ.2.1, hQ'.2.1, half_self]
  · obtain ⟨ν, h1, h2⟩ := hQ.2.2.2.2.1
    exact ⟨ν, h1, by rw [half_map _ _ hQ.2.2.2.1, hl, half_self, h2]⟩
  rw [campbell_half]
  refine ⟨ae_half hQ.2.2.2.2.2.2.1 hQ'.2.2.2.2.2.2.1, fun B hB hfin φ ψ hs => ?_,
    ae_half hQ.2.2.2.2.2.2.2.2.1 hQ'.2.2.2.2.2.2.2.2.1, ?_⟩
  · obtain ⟨h1, h2⟩ := half_ge _ _ hfin
    exact half_integral (int_lhs hQ φ ψ h1) (int_lhs hQ' φ ψ h2) (int_rhs hQ φ ψ hB h1 hs) (int_rhs hQ' φ ψ hB h2 hs)
      (hQ.2.2.2.2.2.2.2.1 B hB h1 φ ψ hs) (hQ'.2.2.2.2.2.2.2.1 B hB h2 φ ψ hs)
  · have h1 : SigmaFinite ((wallCampbell Q).map Prod.snd) := hQ.2.2.2.2.2.2.2.2.2
    have h2 : SigmaFinite ((wallCampbell Q').map Prod.snd) := hQ'.2.2.2.2.2.2.2.2.2
    rw [half_map _ _ measurable_snd]
    exact Measure.sigmaFinite_of_le _ (half_le _ _)

end CriticalFK.P644.Fair
