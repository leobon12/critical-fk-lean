import CriticalFK.P31PowerIntegrals

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

section General
variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} {M : Measure S} [SigmaFinite M] {N : Ω → Measure S}

/-- Finite activity implies a finite sum of finite marks; integrability of
the mark under the intensity is not required. -/
lemma poisson_finite_sum (hN : MoT.Lev.IsPoisson N M P)
    {A : Set S} (hA : MeasurableSet A) (hM : M A ≠ ⊤)
    {f : S → ℝ≥0∞} (hf : Measurable f) (hfin : ∀ x, f x ≠ ⊤) :
    ∀ᵐ ω ∂P, ∫⁻ x in A, f x ∂N ω ≠ ⊤ := by
  have hi : ∫⁻ x, (1 - MoT.POIA.nexp (A.indicator f x)) ∂M ≤ M A := by
    calc
      _ ≤ ∫⁻ x, A.indicator (fun _ => (1 : ℝ≥0∞)) x ∂M := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ A
        · simp only [indicator_of_mem hx]
          exact tsub_le_self
        · simp [hx, MoT.POIA.nexp]
      _ = M A := by rw [lintegral_indicator hA, setLIntegral_one]
  have h := MoT.POIA.ae_lintegral_lt_top hN (hf.indicator hA)
    (fun x => by by_cases hx : x ∈ A <;> simp [hx, hfin x])
    (ne_top_of_le_ne_top hM hi)
  simp only [lintegral_indicator hA] at h
  exact h.mono fun _ h => h.ne

lemma poisson_zero_on (hN : MoT.Lev.IsPoisson N M P)
    (hm : Measurable N) {A : Set S} (hA : MeasurableSet A) (hM : M A = 0) :
    ∀ᵐ ω ∂P, N ω A = 0 := by
  have h := MoT.POIA.lintegral_lintegral hN (measurable_const.indicator hA :
    Measurable (A.indicator (fun _ => (1 : ℝ≥0∞))))
  simp only [lintegral_indicator hA, setLIntegral_one, hM] at h
  exact (lintegral_eq_zero_iff ((Measure.measurable_coe hA).comp hm)).mp h

end General

lemma half_intensity_tail_finite {κ r δ : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r)
    (hδ : 0 < δ) (T : ℝ≥0) :
    (MoT.Lev.leb.prod (halfMeasure κ r)) (Iic T ×ˢ Ioi δ) ≠ ⊤ := by
  rw [Measure.prod_prod, MoT.Pf.S27_F1.leb_Iic, half_tail_mass hκ hr hδ]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top

lemma half_poisson_finite {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {κ r : ℝ}
    (hN : MoT.Lev.IsPoisson N (MoT.Lev.leb.prod (halfMeasure κ r)) P)
    (hκ : 0 ≤ κ) (hr : 0 < r) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ T : ℝ≥0,
      ∫⁻ z in Iic T ×ˢ Ioi (cutoff n), ENNReal.ofReal z.2 ∂N ω ≠ ⊤ := by
  have hcut : ∀ n, 0 < cutoff n := by intro n; unfold cutoff; positivity
  have h : ∀ᵐ ω ∂P, ∀ n k : ℕ,
      ∫⁻ z in Iic (k : ℝ≥0) ×ˢ Ioi (cutoff n), ENNReal.ofReal z.2 ∂N ω ≠ ⊤ := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro k
    exact poisson_finite_sum hN (measurableSet_Iic.prod measurableSet_Ioi)
      (half_intensity_tail_finite hκ hr (hcut n) k)
      measurable_snd.ennreal_ofReal (fun _ => ENNReal.ofReal_ne_top)
  filter_upwards [h] with ω hω n T
  obtain ⟨k, hk⟩ := exists_nat_ge T
  exact ne_top_of_le_ne_top (hω n k) (lintegral_mono'
    (Measure.restrict_mono (prod_mono (Iic_subset_Iic.mpr hk) subset_rfl) le_rfl) le_rfl)

lemma half_poisson_zero_time {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {κ r : ℝ}
    (hN : MoT.Lev.IsPoisson N (MoT.Lev.leb.prod (halfMeasure κ r)) P)
    (hm : Measurable N) : ∀ᵐ ω ∂P, N ω ({0} ×ˢ univ) = 0 := by
  apply poisson_zero_on hN hm ((measurableSet_singleton _).prod .univ)
  rw [Measure.prod_prod, MoT.Pf.S27_F1.leb_singleton_zero, zero_mul]

end CriticalFK.P31
