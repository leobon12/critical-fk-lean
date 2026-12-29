import CriticalFK.P557Kernels
import CriticalFK.P326Common
import CriticalFK.P316

/-! P557: general measure theory for the assembly: a product integral, small means under an absolutely continuous
law, and the mean of the union bound over a finite list. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P557

theorem lintegral_pi_prod {ι E : Type} [Fintype ι] [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (f : ι → E → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ p, ∏ i, f i (p i) ∂(Measure.pi fun _ : ι => μ) = ∏ i, ∫⁻ y, f i y ∂μ := by
  have hi : iIndepFun (fun i (p : ι → E) => p i) (Measure.pi fun _ : ι => μ) :=
    iIndepFun_pi fun i => aemeasurable_id
  have h1 := lintegral_prod_eq_prod_lintegral_of_indepFun (μ := Measure.pi fun _ : ι => μ) Finset.univ
    (fun i p => f i (p i)) (hi.comp f hf) (fun i => (hf i).comp (measurable_pi_apply i))
  rw [h1]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h2 := measurePreserving_eval (fun _ : ι => μ) i
  exact h2.lintegral_comp (hf i)

/-- A small mean under ρ is a small mean under every law which is absolutely continuous to it, of mass at most one. -/
theorem small_mean {L : Type} [MeasurableSpace L] {γ ρ : Measure L} [IsFiniteMeasure γ] [IsFiniteMeasure ρ]
    (hγ : γ univ ≤ 1) (h : γ ≪ ρ) {q : ℝ≥0∞} (hq : 0 < q) (hq' : q ≠ ∞) :
    ∃ η : ℝ≥0∞, 0 < η ∧ ∀ g : L → ℝ≥0∞, Measurable g → (∀ l, g l ≤ 1) → ∫⁻ l, g l ∂ρ ≤ η → ∫⁻ l, g l ∂γ ≤ q := by
  have hq2 : q / 2 ≠ 0 := (ENNReal.half_pos hq.ne').ne'
  have hq3 : q / 2 ≠ ∞ := ENNReal.div_ne_top hq' (by norm_num)
  obtain ⟨δ, hδ, hs⟩ := exists_pos_setLIntegral_lt_of_measure_lt (μ := ρ) (f := γ.rnDeriv ρ)
    (Measure.lintegral_rnDeriv_lt_top γ ρ).ne hq2
  obtain ⟨δ', hδ0, hδ1⟩ := exists_between hδ
  have hδt : δ' ≠ ∞ := (hδ1.trans_le le_top).ne
  refine ⟨q / 2 * δ', ENNReal.mul_pos hq2 hδ0.ne', fun g hg h1 hm => ?_⟩
  let S := {l | q / 2 ≤ g l}
  have hS : MeasurableSet S := measurableSet_le measurable_const hg
  have h2 : ρ S ≤ δ' := by
    have h3 := (mul_meas_ge_le_lintegral hg (q / 2)).trans hm
    exact (ENNReal.mul_le_mul_iff_right hq2 hq3).1 h3
  have h4 := hs S (h2.trans_lt hδ1)
  rw [Measure.setLIntegral_rnDeriv h] at h4
  calc ∫⁻ l, g l ∂γ ≤ ∫⁻ l, (S.indicator 1 l + q / 2) ∂γ := by
        refine lintegral_mono fun l => ?_
        by_cases hl : l ∈ S
        · rw [indicator_of_mem hl]; exact (h1 l).trans le_self_add
        · rw [indicator_of_notMem hl, zero_add]; exact (not_le.1 hl).le
    _ = γ S + q / 2 * γ univ := by
        rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hS, lintegral_const]
    _ ≤ q / 2 + q / 2 * 1 := by gcongr
    _ = q := by rw [mul_one, ENNReal.add_halves]

section List
variable {L W : Type} [MeasurableSpace L] [MeasurableSpace W]

/-- Union bound over the list: probability of D under some entry e of the vectors in the list. -/
def listBad (C : S14.AtomCatalogue L (ℕ → ProbabilityMeasure W)) (D : Set W) (e : ℕ) (l : L) : ℝ≥0∞ :=
  min 1 (∑ k ∈ Finset.range (C.count l), (C.value l k e : Measure W) D)

theorem measurable_entry {C : S14.AtomCatalogue L (ℕ → ProbabilityMeasure W)} (hC : C.IsMeasurable) {D : Set W}
    (hD : MeasurableSet D) (e k : ℕ) : Measurable fun l => (C.value l k e : Measure W) D :=
  (Measure.measurable_coe hD).comp (measurable_subtype_coe.comp ((measurable_pi_apply e).comp (hC.2.1 k)))

theorem measurable_range_sum {n : L → ℕ} (hn : Measurable n) {f : ℕ → L → ℝ≥0∞} (hf : ∀ k, Measurable (f k)) :
    Measurable fun l => ∑ k ∈ Finset.range (n l), f k l := by
  have h : ∀ m : ℕ, Measurable fun l => ∑ k ∈ Finset.range m, f k l := fun m =>
    Finset.measurable_fun_sum _ fun k _ => hf k
  exact (measurable_from_prod_countable_right (f := fun p : ℕ × L => ∑ k ∈ Finset.range p.1, f k p.2) h).comp
    (hn.prodMk measurable_id)

theorem measurable_listBad {C : S14.AtomCatalogue L (ℕ → ProbabilityMeasure W)} (hC : C.IsMeasurable) {D : Set W}
    (hD : MeasurableSet D) (e : ℕ) : Measurable (listBad C D e) :=
  measurable_const.min (measurable_range_sum hC.1 fun k => measurable_entry hC hD e k)

omit [MeasurableSpace L] in
theorem le_listBad {C : S14.AtomCatalogue L (ℕ → ProbabilityMeasure W)} {D : Set W} {e : ℕ} {l : L} {k : ℕ}
    (hk : k < C.count l) : (C.value l k e : Measure W) D ≤ listBad C D e l :=
  le_min prob_le_one (Finset.single_le_sum (f := fun k => (C.value l k e : Measure W) D) (fun _ _ => zero_le)
    (Finset.mem_range.2 hk))

/-- Mean of the weighted list = mean of the vector. -/
theorem weighted_mean {V : Type} [MeasurableSpace V] {μ : Measure V} {l : V → L} {y : V → ℕ → ProbabilityMeasure W}
    {C : S14.AtomCatalogue L (ℕ → ProbabilityMeasure W)} (h : I01.IsAtomLaw μ l y C) (hl : AEMeasurable l μ)
    (hy : AEMeasurable y μ) {D : Set W} (hD : MeasurableSet D) (e : ℕ) :
    ∫⁻ v, ∑ k ∈ Finset.range (C.count (l v)), C.weight (l v) k * (C.value (l v) k e : Measure W) D ∂μ =
      ∫⁻ v, (y v e : Measure W) D ∂μ := by
  obtain ⟨hC, -, hA⟩ := h
  let G : L × (ℕ → ProbabilityMeasure W) → ℝ≥0∞ := fun p => (p.2 e : Measure W) D
  have hG : Measurable G := (Measure.measurable_coe hD).comp
    (measurable_subtype_coe.comp ((measurable_pi_apply e).comp measurable_snd))
  let w : ℕ → L → ℝ≥0∞ := fun k l => if k < C.count l then C.weight l k else 0
  have hw : ∀ k, Measurable (w k) := fun k =>
    Measurable.ite (measurableSet_lt measurable_const hC.1) (hC.2.2 k) measurable_const
  have hg : ∀ k, Measurable fun l => (l, C.value l k) := fun k => measurable_id.prodMk (hC.2.1 k)
  have hsum : ∀ (l : L) (f : ℕ → ℝ≥0∞), ∑' k, w k l * f k = ∑ k ∈ Finset.range (C.count l), C.weight l k * f k := by
    intro l f
    rw [tsum_eq_sum (s := Finset.range (C.count l)) fun k hk => by
      simp [w, show ¬ k < C.count l from fun h => hk (Finset.mem_range.2 h)]]
    exact Finset.sum_congr rfl fun k hk => by simp [w, Finset.mem_range.1 hk]
  let m : Measure (L × (ℕ → ProbabilityMeasure W)) :=
    Measure.sum fun k => (((μ.map l).withDensity (w k)).map fun l => (l, C.value l k))
  have hm : μ.map (fun v => (l v, y v)) = m := by
    ext A hAm
    have h1 : ∀ k, MeasurableSet {z | (z, C.value z k) ∈ A} := fun k => hg k hAm
    rw [Measure.map_apply_of_aemeasurable (hl.prodMk hy) hAm, Measure.sum_apply _ hAm]
    refine (hA A hAm).trans ?_
    have h2 : ∀ k, ((((μ.map l).withDensity (w k)).map fun l => (l, C.value l k)) A) =
        ∫⁻ v, w k (l v) * ({z | (z, C.value z k) ∈ A}.indicator 1 (l v)) ∂μ := by
      intro k
      rw [Measure.map_apply (hg k) hAm, withDensity_apply _ (hg k hAm), ← lintegral_indicator (hg k hAm),
        lintegral_map' ((hw k).indicator (hg k hAm)).aemeasurable hl]
      refine lintegral_congr fun v => ?_
      by_cases hv : (l v, C.value (l v) k) ∈ A <;> simp [indicator, hv]
    simp_rw [h2]
    have h8 : ∀ k, AEMeasurable (fun v => w k (l v) * ({z | (z, C.value z k) ∈ A}.indicator 1 (l v) : ℝ≥0∞)) μ :=
      fun k => ((hw k).mul (measurable_one.indicator (h1 k))).comp_aemeasurable hl
    rw [← lintegral_tsum h8]
    refine lintegral_congr fun v => ?_
    rw [hsum (l v) fun k => {z | (z, C.value z k) ∈ A}.indicator 1 (l v)]
    rw [S14.AtomCatalogue.law, Measure.finsetSum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h3 : MeasurableSet {z | (l v, z) ∈ A} := measurable_prodMk_left hAm
    rw [Measure.smul_apply, Measure.dirac_apply' _ h3, smul_eq_mul]
    rfl
  have h5 : ∫⁻ v, (y v e : Measure W) D ∂μ = ∫⁻ p, G p ∂m := by
    rw [← hm, lintegral_map' hG.aemeasurable (hl.prodMk hy)]
  rw [h5, lintegral_sum_measure]
  have h6 : ∀ k, ∫⁻ p, G p ∂(((μ.map l).withDensity (w k)).map fun l => (l, C.value l k)) =
      ∫⁻ v, w k (l v) * (C.value (l v) k e : Measure W) D ∂μ := by
    intro k
    have h7 := measurable_entry hC hD e k
    have h9 := lintegral_withDensity_eq_lintegral_mul (μ.map l) (hw k) (hG.comp (hg k))
    rw [lintegral_map hG (hg k)]
    refine h9.trans ?_
    rw [lintegral_map' ((hw k).mul (hG.comp (hg k))).aemeasurable hl]
    rfl
  simp_rw [h6]
  have h10 : ∀ k, AEMeasurable (fun v => w k (l v) * (C.value (l v) k e : Measure W) D) μ :=
    fun k => ((hw k).mul (measurable_entry hC hD e k)).comp_aemeasurable hl
  rw [← lintegral_tsum h10]
  exact lintegral_congr fun v => (hsum (l v) _).symm

/-- Mean of the union bound: exceptional probability of the truncation plus the mean of the vector over δ. -/
theorem mean_listBad {V : Type} [MeasurableSpace V] {μ : Measure V} {l : V → L} {y : V → ℕ → ProbabilityMeasure W}
    {C : S14.AtomCatalogue L (ℕ → ProbabilityMeasure W)} (h : I01.IsAtomLaw μ l y C) (hl : AEMeasurable l μ)
    (hy : AEMeasurable y μ) {D : Set W} (hD : MeasurableSet D) (e N : ℕ) {δ : ℝ≥0∞} (h0 : 0 < δ) (ht : δ < ∞) :
    ∫⁻ v, listBad C D e (l v) ∂μ ≤ μ.map l (C.truncationBad N δ) + δ⁻¹ * ∫⁻ v, (y v e : Measure W) D ∂μ := by
  have hb := P316.measurableSet_bad C h.1.1 h.1.2.2 N δ
  rw [← weighted_mean h hl hy hD e, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 h0.ne'),
    ← lintegral_indicator_one hb, lintegral_map' (measurable_one.indicator hb).aemeasurable hl]
  have h9 : AEMeasurable (fun v => ((C.truncationBad N δ).indicator 1 (l v) : ℝ≥0∞)) μ :=
    (measurable_one.indicator hb).comp_aemeasurable hl
  rw [← lintegral_add_left' h9]
  refine lintegral_mono fun v => ?_
  by_cases hv : l v ∈ C.truncationBad N δ
  · rw [indicator_of_mem hv]; exact (min_le_left _ _).trans le_self_add
  · rw [indicator_of_notMem hv, zero_add]
    exact (min_le_right _ _).trans (P316.sum_le C (l v) h0 ht (not_lt.1 fun h => hv (Or.inr h)) _)

end List
end CriticalFK.P557
