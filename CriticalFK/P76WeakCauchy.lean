import CriticalFK.P76CauchyPairing

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology BigOperators

namespace CriticalFK.P76

lemma deletedCauchy_measurable (μ : Measure ℝ) [SFinite μ]
    {ρ : ℝ → ℝ} (hρ : Measurable ρ) (ε : ℝ) :
    Measurable (fun y => deletedCauchy μ ρ y ε) := by
  have hm : Measurable (fun z : ℝ × ℝ =>
      if ε < |z.1-z.2| then ρ z.2/(z.1-z.2) else 0) := by
    exact Measurable.ite (by measurability)
      ((hρ.comp measurable_snd).div (by fun_prop)) measurable_const
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

lemma cauchyPair_integrable (μ : Measure ℝ) [SFinite μ] {φ ρ : ℝ → ℝ}
    (hi : Integrable (fun y => φ y*ρ y) μ) (hρ : Integrable ρ μ)
    {ε : ℝ} (hε : 0 < ε) : Integrable (cauchyPair φ ρ ε) (μ.prod μ) := by
  let K : ℝ × ℝ → ℝ := fun z => if ε < |z.1-z.2| then 1/(z.1-z.2) else 0
  have hm : Measurable K := by
    exact Measurable.ite (by measurability) (by fun_prop) measurable_const
  have hb : ∀ z, ‖K z‖ ≤ 1/ε := by
    intro z
    exact deletedKernel_bound (ρ := fun _ => 1) (M := 1) (by simp) hε z.1 z.2
  have h := (hi.mul_prod hρ).mul_bdd hm.aestronglyMeasurable (Eventually.of_forall hb)
  apply h.congr
  exact Eventually.of_forall (fun z => by
    dsimp [K, cauchyPair]
    split_ifs <;> ring)

lemma powerPair_integrable (μ : Measure ℝ) [SFinite μ] (ρ : ℝ → ℝ) (p : ℕ)
    (hi : ∀ i : ℕ, Integrable (fun y => y^i*ρ y) μ) :
    Integrable (fun z : ℝ × ℝ => powerDifference p z.1 z.2*ρ z.1*ρ z.2) (μ.prod μ) := by
  have h : Integrable (fun z : ℝ × ℝ => ∑ i ∈ Finset.range p,
      (z.1^i*ρ z.1)*(z.2^(p-1-i)*ρ z.2)) (μ.prod μ) :=
    integrable_finsetSum _ (fun i _ => (hi i).mul_prod (hi (p-1-i)))
  apply h.congr
  exact Eventually.of_forall (fun z => by
    simp only [powerDifference, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring)

lemma powerPair_integral (μ : Measure ℝ) [SFinite μ] (ρ : ℝ → ℝ) (p : ℕ)
    (hi : ∀ i : ℕ, Integrable (fun y => y^i*ρ y) μ) :
    (∫ z : ℝ × ℝ, powerDifference p z.1 z.2*ρ z.1*ρ z.2 ∂μ.prod μ) =
      ∑ i ∈ Finset.range p, (∫ y, y^i*ρ y ∂μ)*(∫ y, y^(p-1-i)*ρ y ∂μ) := by
  have he : (fun z : ℝ × ℝ => powerDifference p z.1 z.2*ρ z.1*ρ z.2) =
      (fun z => ∑ i ∈ Finset.range p, (z.1^i*ρ z.1)*(z.2^(p-1-i)*ρ z.2)) := by
    funext z
    simp only [powerDifference, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he, integral_finsetSum _ (fun i _ => (hi i).mul_prod (hi (p-1-i)))]
  apply Finset.sum_congr rfl
  intro i _
  exact integral_prod_mul (fun y => y^i*ρ y) (fun y => y^(p-1-i)*ρ y)

/-- Integrated symmetric principal values give the finite convolution of moments. -/
theorem weakCauchy_polynomial {a b C M : ℝ} {ρ H : ℝ → ℝ}
    (hab : a < b) (hρ : Continuous ρ) (hs : Function.support ρ ⊆ Ioo a b)
    (hM : ∀ w, ‖ρ w‖ ≤ M) (hC : 0 ≤ C)
    (hh : ∀ v w, |ρ v-ρ w| ≤ C*sqrt |v-w|)
    (hPV : ∀ y ∈ Ioo a b,
      Tendsto (deletedCauchy (volume.restrict (Icc a b)) ρ y) (𝓝[>] 0) (𝓝 (H y)))
    (p : ℕ) :
    2*(∫ y in Icc a b, y^p*ρ y*H y) =
      ∑ i ∈ Finset.range p, (∫ y in Icc a b, y^i*ρ y)*
        (∫ y in Icc a b, y^(p-1-i)*ρ y) := by
  let μ := volume.restrict (Icc a b)
  let K := ∫ u in 0..b-a, C*sqrt 2/sqrt u
  have hi (i : ℕ) : Integrable (fun y => y^i*ρ y) μ :=
    ((continuous_id.pow i).mul hρ).integrableOn_Icc
  have hρi : Integrable ρ μ := hρ.integrableOn_Icc
  have hlim : Tendsto (fun ε => ∫ y, y^p*ρ y*deletedCauchy μ ρ y ε ∂μ)
      (𝓝[>] 0) (𝓝 (∫ y, y^p*ρ y*H y ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖y^p*ρ y‖*K)
    · exact Eventually.of_forall (fun ε =>
        (((continuous_id.pow p).mul hρ).measurable.mul
          (deletedCauchy_measurable μ hρ.measurable ε)).aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds (sub_pos.mpr hab)).filter_mono nhdsWithin_le_nhds]
        with ε hε hεL
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [deletedCauchy_pairing hρ hM hs hab hy hε hεL.le]
      exact pairedCauchy_integral_bound hC hε.le hεL.le hh y
    · exact (hi p).norm.mul_const K
    · filter_upwards [ae_restrict_mem measurableSet_Icc, μ.ae_ne a, μ.ae_ne b] with y hy hya hyb
      have hy' : y ∈ Ioo a b := ⟨lt_of_le_of_ne hy.1 hya.symm, lt_of_le_of_ne hy.2 hyb⟩
      exact (hPV y hy').const_mul (y^p*ρ y)
  have hpoly := powerPair_integrable μ ρ p hi
  have hlim' := deleted_polynomial_integral_tendsto μ ρ p hpoly
  have he : (fun ε : ℝ => 2*(∫ y, y^p*ρ y*deletedCauchy μ ρ y ε ∂μ)) =ᶠ[𝓝[>] 0]
      (fun ε => ∫ z : ℝ × ℝ, if ε < |z.1-z.2| then
        ((z.1^p-z.2^p)/(z.1-z.2))*ρ z.1*ρ z.2 else 0 ∂μ.prod μ) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [deletedCauchy_symmetrize μ (fun y => y^p) ρ ε (cauchyPair_integrable μ (hi p) hρi hε)]
    apply integral_integral
    have hind := hpoly.indicator (s := {z : ℝ × ℝ | ε < |z.1-z.2|})
      (isOpen_lt continuous_const ((continuous_fst.sub continuous_snd).abs)).measurableSet
    apply hind.congr
    filter_upwards [ae_pair_ne μ] with z hz
    simp only [Set.indicator_apply, mem_ofPred_eq, powerDifference_eq hz, Function.uncurry_def]
  have heq := tendsto_nhds_unique ((hlim.const_mul 2).congr' he) hlim'
  exact heq.trans (powerPair_integral μ ρ p hi)

end CriticalFK.P76
