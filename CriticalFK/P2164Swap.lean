import CriticalFK.P1688Law

/-! P2164: many seeds drawn again at the same time. The law does not change; so an integral over a set is the integral of the conditional
averages over the new seeds. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace CriticalFK.P2164
open I01 P562

section
variable {Z V : Type*} [MeasurableSpace Z] [MeasurableSpace V] {μ : Measure Z} [SFinite μ] {π : Measure V} [IsProbabilityMeasure π] {Φ : Z × V → Z}

/-- **Averaging** over a new draw which gives a point of E again. -/
theorem average (hΦ : MeasurePreserving Φ (μ.prod π) μ) (idem : ∀ z v v', Φ (Φ (z,v),v') = Φ (z,v')) {E : Set Z} (hE : MeasurableSet E)
    (hfin : μ E ≠ ∞) {F : Z → ℝ} (hF : Measurable F) (hb : ∀ z, |F z| ≤ 1) :
    ∫ z in E, F z ∂μ = ∫ z in E, (∫ v, F (Φ (z,v)) ∂π[|{v | Φ (z,v) ∈ E}]) ∂μ := by
  have hf : IsFiniteMeasure (μ.restrict E) := ⟨by simpa using hfin.lt_top⟩
  have hV : ∀ z, MeasurableSet {v | Φ (z,v) ∈ E} := fun z => (hΦ.measurable.comp measurable_prodMk_left) hE
  set A : Z → ℝ := fun z => ∫ v, F (Φ (z,v)) ∂π[|{v | Φ (z,v) ∈ E}] with hA
  set B : Z → ℝ := fun z => ∫ v, E.indicator F (Φ (z,v)) ∂π with hB
  set p : Z → ℝ := fun z => ∫ v, E.indicator (fun _ => (1:ℝ)) (Φ (z,v)) ∂π with hp
  have p_eq : ∀ z, p z = (π {v | Φ (z,v) ∈ E}).toReal := fun z => by
    have : (fun v => E.indicator (fun _ => (1:ℝ)) (Φ (z,v))) = {v | Φ (z,v) ∈ E}.indicator 1 := rfl
    simp only [hp, this, integral_indicator_one (hV z)]; rfl
  have B_eq : ∀ z, B z = ∫ v in {v | Φ (z,v) ∈ E}, F (Φ (z,v)) ∂π := fun z => by
    rw [← integral_indicator (hV z)]; rfl
  have A_eq : ∀ z, A z = (p z)⁻¹ * B z := fun z => by
    simp only [hA, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, p_eq, B_eq, smul_eq_mul]
  have mB : Measurable B := (((hF.indicator hE).comp hΦ.measurable).stronglyMeasurable.integral_prod_right').measurable
  have mp : Measurable p := (((measurable_const.indicator hE).comp hΦ.measurable).stronglyMeasurable.integral_prod_right').measurable
  have mA : Measurable A := by
    have : A = fun z => (p z)⁻¹ * B z := funext A_eq
    rw [this]; exact mp.inv.mul mB
  have B_le : ∀ z, |B z| ≤ p z := fun z => by
    rw [B_eq, p_eq]
    have := norm_setIntegral_le_of_norm_le_const (μ := π) (s := {v | Φ (z,v) ∈ E}) (f := fun v => F (Φ (z,v))) (C := 1) (measure_lt_top _ _)
      fun v _ => hb _
    simpa [Measure.real] using this
  have A_le : ∀ z, |A z| ≤ 1 := fun z => by
    rw [A_eq, abs_mul, abs_inv, abs_of_nonneg (show 0 ≤ p z by rw [p_eq]; exact ENNReal.toReal_nonneg)]
    exact inv_mul_le_one_of_le₀ (B_le z) (by rw [p_eq]; exact ENNReal.toReal_nonneg)
  have A_inv : ∀ z v, A (Φ (z,v)) = A z := fun z v => by simp only [hA, idem]
  have pA : ∀ z, p z * A z = B z := fun z => by
    rw [A_eq]
    by_cases h : p z = 0
    · have := B_le z
      rw [h] at this
      rw [h, abs_nonpos_iff.1 this]; simp
    · rw [mul_inv_cancel_left₀ h]
  have int : ∀ G : Z → ℝ, Measurable G → (∀ z, |G z| ≤ 1) → Integrable (E.indicator G) μ := fun G hG hG1 =>
    (integrable_indicator_iff hE).2 (Integrable.of_bound hG.aestronglyMeasurable 1 (.of_forall hG1))
  have move : ∀ G : Z → ℝ, Measurable G → (∀ z, |G z| ≤ 1) → ∫ z in E, G z ∂μ = ∫ z, ∫ v, E.indicator G (Φ (z,v)) ∂π ∂μ := fun G hG hG1 => by
    rw [← integral_indicator hE]
    have h1 : ∫ z, E.indicator G z ∂μ = ∫ w, E.indicator G (Φ w) ∂μ.prod π := by
      conv_lhs => rw [← hΦ.map_eq]
      exact integral_map hΦ.measurable.aemeasurable (hG.indicator hE).aestronglyMeasurable
    rw [h1]
    exact integral_prod _ ((hΦ.integrable_comp (hG.indicator hE).aestronglyMeasurable).2 (int G hG hG1))
  rw [move F hF hb, move A mA A_le]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change B z = _
  rw [← pA z, mul_comm, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun v => ?_)
  by_cases h : Φ (z,v) ∈ E <;> simp [h, A_inv]

end

/-- The tape u with the seeds of v on the set A. -/
def mix (A : Set SeedKey) (u v : Seeds) : Seeds := fun q => if q ∈ A then v q else u q

theorem mix_measurable (A : Set SeedKey) : Measurable fun z : Seeds × Seeds => mix A z.1 z.2 := by
  refine measurable_pi_iff.2 fun q => ?_
  by_cases h : q ∈ A
  · simp only [mix, h, ite_true]; exact (measurable_pi_apply q).comp measurable_snd
  · simp only [mix, h, ite_false]; exact (measurable_pi_apply q).comp measurable_fst

theorem mix_law (A : Set SeedKey) : (seedsLaw.prod seedsLaw).map (fun z : Seeds × Seeds => mix A z.1 z.2) = seedsLaw := by
  have := P657.seeds_probability
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply (mix_measurable A) (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have e : (fun z : Seeds × Seeds => mix A z.1 z.2) ⁻¹' (s : Set _).pi t =
      ((s.filter fun q => ¬ q ∈ A : Finset SeedKey) : Set SeedKey).pi t ×ˢ ((s.filter fun q => q ∈ A : Finset SeedKey) : Set SeedKey).pi t := by
    ext ⟨u, v⟩
    simp only [mem_preimage, Set.mem_pi, mem_prod, Finset.mem_coe, Finset.mem_filter, mix]
    constructor
    · exact fun h => ⟨fun i hi => by simpa [hi.2] using h i hi.1, fun i hi => by simpa [hi.2] using h i hi.1⟩
    · rintro ⟨h1, h2⟩ i hi
      by_cases hk : i ∈ A
      · simpa [hk] using h2 i ⟨hi, hk⟩
      · simpa [hk] using h1 i ⟨hi, hk⟩
  rw [e, Measure.prod_prod, seedsLaw, Measure.infinitePi_pi _ (fun i _ => ht i), Measure.infinitePi_pi _ (fun i _ => ht i), mul_comm]
  exact Finset.prod_filter_mul_prod_filter_not s (fun q => q ∈ A) fun q => seedLaw (t q)

/-- The sample with new seeds on A. -/
def swap (A : Set SeedKey) (x : PalmSample) (v : Seeds) : PalmSample := P1302.setTape x (mix A (palmTape x) v)

theorem swap_swap (A : Set SeedKey) (x : PalmSample) (v w : Seeds) : swap A (swap A x v) w = swap A x w := by
  have h : mix A (mix A (palmTape x) v) w = mix A (palmTape x) w := by
    funext q; by_cases h : q ∈ A <;> simp [mix, h]
  change P1302.setTape x (mix A (mix A (palmTape x) v) w) = _
  rw [h]; rfl

theorem swap_measurable (A : Set SeedKey) : Measurable fun z : PalmSample × Seeds => swap A z.1 z.2 :=
  P1302.setTape_measurable.comp (measurable_fst.prodMk
    ((mix_measurable A).comp ((palmTape_measurable.comp measurable_fst).prodMk measurable_snd)))

/-- The law does not change if the seeds on A are drawn again. -/
def Even (ν : Measure PalmSample) : Prop :=
  ∀ (A : Set SeedKey) (F : PalmSample → ℝ≥0∞), Measurable F → ∫⁻ x, ∫⁻ v, F (swap A x v) ∂seedsLaw ∂ν = ∫⁻ x, F x ∂ν

theorem even_size (k : ℕ) : Even (((finiteLaw k).prod Measure.count).map (Sigma.mk k)) := by
  intro A F hF
  have := P657.seeds_probability
  have hk : Measurable fun z : FiniteSample k × ST1.Flag (ST4.size k) => (⟨k, z⟩ : PalmSample) :=
    P191.measurable_sigma_in (E := fun k => FiniteSample k × ST1.Flag (ST4.size k)) k
  have : SFinite (finiteLaw k) := by unfold finiteLaw; infer_instance
  have key : ∀ G : PalmSample → ℝ≥0∞, Measurable G → ∫⁻ x, G x ∂(((finiteLaw k).prod Measure.count).map (Sigma.mk k)) =
      ∫⁻ t, ∫⁻ s, ∫⁻ u, G ⟨k, ((s, u), t)⟩ ∂seedsLaw ∂(ST1.sampleMeasure (ST4.size k)) ∂Measure.count := by
    intro G hG
    rw [lintegral_map hG hk]
    refine (lintegral_prod_symm _ (hG.comp hk).aemeasurable).trans (lintegral_congr fun t => ?_)
    have hj : Measurable fun y : FiniteSample k => (y, t) := by fun_prop
    rw [finiteLaw]
    exact lintegral_prod _ ((hG.comp hk).comp hj).aemeasurable
  have hG : Measurable fun z : PalmSample × Seeds => F (swap A z.1 z.2) := hF.comp (swap_measurable A)
  rw [key _ hG.lintegral_prod_right', key _ hF]
  refine lintegral_congr fun t => lintegral_congr fun s => ?_
  have hs : Measurable fun u : Seeds => F ⟨k, ((s, u), t)⟩ := by
    refine hF.comp (hk.comp ?_); fun_prop
  have hm := mix_measurable A
  conv_rhs => rw [← mix_law A, lintegral_map hs hm]
  exact (lintegral_prod _ (hs.comp hm).aemeasurable).symm

theorem Even.weight {ν : Measure PalmSample} (h : Even ν) (P : ℝ) : Even (S15.weightedPrototype ν (palmWeight P)) := by
  intro A F hF
  have hw := P659.palmWeight_measurable P
  have hG : Measurable fun z : PalmSample × Seeds => F (swap A z.1 z.2) := hF.comp (swap_measurable A)
  have := P657.seeds_probability
  unfold S15.weightedPrototype
  rw [lintegral_smul_measure, lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hw hG.lintegral_prod_right',
    lintegral_withDensity_eq_lintegral_mul _ hw hF, ← h A _ (hw.mul hF)]
  congr 1
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  exact (lintegral_const_mul (palmWeight P x) (hG.comp measurable_prodMk_left)).symm

theorem even_pair (P : ℝ) : Even (pairLaw P) := by
  have h : Even palmSource := by
    intro A F hF
    rw [palmSource, lintegral_sum_measure, lintegral_sum_measure]
    exact tsum_congr fun k => even_size k A F hF
  exact h.weight P

/-- The same with the marks beside, which stay. -/
theorem even_marks {ν : Measure PalmSample} [SFinite ν] (h : Even ν) {R : Type*} [MeasurableSpace R] (ρ : Measure R) [SFinite ρ] (A : Set SeedKey) :
    MeasurePreserving (fun w : (PalmSample × R) × Seeds => (swap A w.1.1 w.2,w.1.2)) ((ν.prod ρ).prod seedsLaw) (ν.prod ρ) := by
  have := P657.seeds_probability
  have hm : Measurable fun w : (PalmSample × R) × Seeds => (swap A w.1.1 w.2,w.1.2) :=
    ((swap_measurable A).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk (measurable_snd.comp measurable_fst)
  refine ⟨hm, Measure.ext_of_lintegral _ fun G hG => ?_⟩
  have hc : Measurable fun w : (PalmSample × R) × Seeds => G (swap A w.1.1 w.2,w.1.2) := hG.comp hm
  rw [lintegral_map hG hm, lintegral_prod _ hc.aemeasurable, lintegral_prod_symm _ hc.lintegral_prod_right'.aemeasurable,
    lintegral_prod_symm _ hG.aemeasurable]
  exact lintegral_congr fun m => h A (fun x => G (x,m)) (hG.comp measurable_prodMk_right)

end CriticalFK.P2164
