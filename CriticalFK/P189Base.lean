import CriticalFK.P189Limit
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Function.Floor

/-! P189, page 83: the Riemann sum over the base rings, `S09.U5_18a`. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Classical ENNReal
namespace CriticalFK.P189
open S03 P82

variable {E : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]

lemma window_pos {a b : ℝ} (ha : 0 < a) {n k : ℕ} (h : scaleWindow a b n k) : 0 < k ∧ 0 < B n := by
  have h1 : 0 < (k : ℝ) / B n := ha.trans_le h.1
  have hk : (k : ℝ) ≠ 0 := fun e => by rw [e, zero_div] at h1; exact lt_irrefl _ h1
  have hk' : (0 : ℝ) < k := lt_of_le_of_ne (Nat.cast_nonneg k) hk.symm
  exact ⟨by exact_mod_cast hk', (div_pos_iff_of_pos_left hk').1 h1⟩

lemma window_top {a b : ℝ} (ha : 0 < a) {n k : ℕ} (h : scaleWindow a b n k) : k < ⌈b * B n⌉₊ + 1 := by
  have := (div_le_iff₀ (window_pos ha h).2).1 h.2
  have h2 : (k : ℝ) ≤ ⌈b * B n⌉₊ := this.trans (Nat.le_ceil _)
  exact Nat.lt_succ_of_le (by exact_mod_cast h2)

omit [TopologicalSpace E] [BorelSpace E] in
lemma mixture_finite (hd : U3_criticalDisk) (hr : U3_ringConcentration) {a b : ℝ} (ha : 0 < a)
    (Q : ℕ → ℕ → ℕ → Measure E) (hQ : ∀ n k l, IsProbabilityMeasure (Q n k l)) (n : ℕ) :
    IsFiniteMeasure (S09.baseMixture a b Q n) := by
  obtain ⟨F, hF⟩ := hd.2.2.2
  have hF0 : 0 < F := (hd.1 0).2.2.trans_le (hF 0)
  refine ⟨?_⟩
  unfold S09.baseMixture
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_eq_sum (s := Finset.range (⌈b * B n⌉₊ + 1))]
  · refine ENNReal.sum_lt_top.2 fun k _ => ?_
    rw [Measure.sum_apply _ MeasurableSet.univ]
    by_cases hk : scaleWindow a b n k
    · have hk0 := (window_pos ha hk).1
      refine lt_of_le_of_lt (ENNReal.tsum_le_tsum
        (g := fun l => ENNReal.ofReal (ringKernel k l * (4 * F * F * |1 / normalizedZ n|))) fun l => ?_) ?_
      · simp only [hk, ite_true, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have hfk := (hd.1 k).2.2
        have hfl := (hd.1 l).2.2
        have hk1 : (1:ℝ) ≤ (k + l : ℕ) := by exact_mod_cast (show 1 ≤ k + l by omega)
        have h4 : 4 / ((k + l : ℕ) : ℝ) ≤ 4 := div_le_self (by norm_num) hk1
        have hK := ringKernel_nonneg k l
        have h5 : 1 / normalizedZ n ≤ |1 / normalizedZ n| := le_abs_self _
        calc S09.basePairWeight n k l = ringKernel k l * (4 / (k + l : ℕ) * f k * f l * (1 / normalizedZ n)) := by
              unfold S09.basePairWeight; ring
          _ ≤ ringKernel k l * (4 / (k + l : ℕ) * f k * f l * |1 / normalizedZ n|) := by gcongr
          _ ≤ _ := by
              gcongr
              · exact hF k
              · exact hF l
      · rw [← ENNReal.ofReal_tsum_of_nonneg (fun l => mul_nonneg (ringKernel_nonneg k l) (by positivity))
          ((hr.1 k).summable.mul_right _)]
        exact ENNReal.ofReal_lt_top
    · simp [hk]
  · intro k hk
    have : ¬ scaleWindow a b n k := fun h => hk (Finset.mem_range.2 (window_top ha h))
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp [this]

omit [TopologicalSpace E] [BorelSpace E] in
/-- The integral over the mixture, as an integral over the scale. -/
lemma mixture_integral {a b : ℝ} (ha : 0 < a)
    (Q : ℕ → ℕ → ℕ → Measure E) {n : ℕ} [IsFiniteMeasure (S09.baseMixture a b Q n)] (hB : 0 < B n)
    (h0 : ∀ k l, 0 < k → 0 ≤ S09.basePairWeight n k l) {φ : E → ℝ} (hφ : Measurable φ) {M : ℝ} (hM : ∀ x, |φ x| ≤ M) :
    ∫ x, φ x ∂S09.baseMixture a b Q n = ∫ s : ℝ, if scaleWindow a b n ⌊s * B n⌋₊ then
      ∑' l, ringKernel ⌊s * B n⌋₊ l * rho n ⌊s * B n⌋₊ l * ∫ x, φ x ∂Q n ⌊s * B n⌋₊ l else 0 := by
  have hi : Integrable φ (S09.baseMixture a b Q n) :=
    Integrable.of_bound hφ.aestronglyMeasurable M (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hM x))
  have e1 : ∫ x, φ x ∂S09.baseMixture a b Q n = ∑' k, if scaleWindow a b n k then
      ∑' l, S09.basePairWeight n k l * ∫ x, φ x ∂Q n k l else 0 := by
    unfold S09.baseMixture at hi ⊢
    rw [integral_sum_measure hi]
    refine tsum_congr fun k => ?_
    rw [integral_sum_measure (hi.mono_measure (Measure.le_sum (fun k => Measure.sum fun l =>
      if scaleWindow a b n k then ENNReal.ofReal (S09.basePairWeight n k l) • Q n k l else 0) k))]
    by_cases hk : scaleWindow a b n k
    · simp only [hk, ite_true]
      refine tsum_congr fun l => ?_
      rw [integral_smul_measure, ENNReal.toReal_ofReal (h0 k l (window_pos ha hk).1), smul_eq_mul]
    · simp [hk]
  rw [e1, ← step_integral _ (⌈b * B n⌉₊ + 1) ?_ ?_ hB]
  · refine integral_congr_ae (ae_of_all _ fun s => ?_)
    dsimp only
    split_ifs with hk
    · rw [← tsum_mul_left]
      refine tsum_congr fun l => ?_
      rw [← mul_assoc, base_eq]
    · rw [mul_zero]
  · exact ite_eq_right fun h => lt_irrefl _ (window_pos ha h).1
  · intro k hk
    exact ite_eq_right fun h => absurd (window_top ha h) (not_lt.2 hk)

lemma floor_scale (s : ℝ) (hs : 0 ≤ s) : Tendsto (fun n => (⌊s * B n⌋₊ : ℝ) / B n) atTop (𝓝 s) :=
  (tendsto_nat_floor_mul_div_atTop hs).comp P70.B_tendsto

omit [TopologicalSpace E] [BorelSpace E] in
theorem perimeter_integral {a b : ℝ} (ha : 0 < a) {K : ℝ → Measure E} (hK : ∀ s > 0, IsProbabilityMeasure (K s))
    (hm : Measurable K) :
    IsFiniteMeasure (S09.perimeterMixture a b K) ∧ ∀ (φ : E → ℝ), Measurable φ → ∀ M : ℝ, (∀ x, |φ x| ≤ M) →
      ∫ x, φ x ∂S09.perimeterMixture a b K =
        ∫ s, (Icc a b).indicator (fun s => 1 / (2 * π ^ 2) * s ^ (-5 : ℤ) * ∫ x, φ x ∂K s) s := by
  let K' : Kernel ℝ E := ⟨fun s => if 0 < s then K s else K 1, Measurable.ite measurableSet_Ioi hm measurable_const⟩
  have hK' : IsMarkovKernel K' := ⟨fun s => by
    change IsProbabilityMeasure (if 0 < s then K s else K 1)
    split_ifs with h
    · exact hK s h
    · exact hK 1 one_pos⟩
  let w : ℝ → ℝ := fun s => (1 / (2 * π ^ 2)) * s ^ (-5 : ℤ)
  have hw : Measurable w := by fun_prop
  let m := (volume.restrict (Icc a b)).withDensity (fun s => ENNReal.ofReal (w s))
  have hw0 : ∀ s ∈ Icc a b, 0 ≤ w s ∧ w s ≤ 1 / (2 * π ^ 2) * a ^ (-5 : ℤ) := fun s hs => by
    have hs0 : 0 < s := ha.trans_le hs.1
    refine ⟨by simp only [w]; positivity, mul_le_mul_of_nonneg_left ?_ (by positivity)⟩
    rw [zpow_neg, zpow_neg]
    have : a ^ (5:ℤ) ≤ s ^ (5:ℤ) := by exact zpow_le_zpow_left₀ (by norm_num) ha.le hs.1
    exact inv_anti₀ (by positivity) this
  have hmf : IsFiniteMeasure m := by
    refine isFiniteMeasure_withDensity_ofReal ?_
    refine Integrable.hasFiniteIntegral ?_
    refine Integrable.of_bound hw.aestronglyMeasurable (1 / (2 * π ^ 2) * a ^ (-5 : ℤ)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (hw0 s hs).1]; exact (hw0 s hs).2
  have hae : ∀ᵐ s ∂volume.restrict (Icc a b), K s = K' s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (ite_eq_left (ha.trans_le hs.1)).symm
  have e : S09.perimeterMixture a b K = (K' ∘ₖ Kernel.const Unit m) () := by
    rw [Kernel.comp_apply, Kernel.const_apply]
    exact Measure.bind_congr_right ((withDensity_absolutelyContinuous _ _).ae_le hae)
  rw [e]
  refine ⟨inferInstance, fun φ hφ M hM => ?_⟩
  have hi : Integrable φ ((K' ∘ₖ Kernel.const Unit m) ()) :=
    Integrable.of_bound hφ.aestronglyMeasurable M (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hM x))
  rw [Kernel.integral_comp hi, Kernel.const_apply, integral_indicator measurableSet_Icc]
  change ∫ s, ∫ x, φ x ∂K' s ∂(volume.restrict (Icc a b)).withDensity (fun s => ENNReal.ofReal (w s)) = _
  rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hae] with s hs h2
  rw [ENNReal.toReal_ofReal (hw0 s hs).1, smul_eq_mul, ← h2]

theorem U5_18a_of (h1 : CriticalFK.S03.U3_criticalDisk) (h2 : CriticalFK.S03.U3_ringConcentration)
    (h3 : CriticalFK.S03.E3_1a) : CriticalFK.S09.U5_18a := by
  intro E _ _ _ Q K hQ hK hm hlim a b ha hab
  have hfin := mixture_finite (a := a) (b := b) h1 h2 ha Q hQ
  obtain ⟨hpf, hpi⟩ := perimeter_integral (b := b) ha hK hm
  refine ⟨hfin, hpf, fun φ hφc hφb => ?_⟩
  obtain ⟨M, hM⟩ := hφb.exists_norm_le
  have hM' : ∀ x, |φ x| ≤ M := fun x => hM _ ⟨x, rfl⟩
  have hφ : Measurable φ := hφc.measurable
  have hq : ∀ n k l, |∫ x, φ x ∂Q n k l| ≤ M := fun n k l => by
    have := norm_integral_le_of_norm_le_const (μ := Q n k l) (ae_of_all _ fun x => hM _ ⟨x, rfl⟩)
    simpa using this
  have : Nonempty E := @nonempty_of_isProbabilityMeasure _ _ (K 1) (hK 1 one_pos)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' (Classical.arbitrary E))
  obtain ⟨D, hD, N, hN, hrow⟩ := row_bound h1 h2 h3 ha hab
  obtain ⟨C, hC, N₁, hN₁, hcr⟩ := rho_crude h1 h3
  rw [hpi φ hφ M hM']
  let G : ℕ → ℝ → ℝ := fun n s => if scaleWindow a b n ⌊s * B n⌋₊ then
      ∑' l, ringKernel ⌊s * B n⌋₊ l * rho n ⌊s * B n⌋₊ l * ∫ x, φ x ∂Q n ⌊s * B n⌋₊ l else 0
  have hG : ∀ᶠ n in atTop, ∫ s, G n s = ∫ x, φ x ∂S09.baseMixture a b Q n := by
    filter_upwards [eventually_ge_atTop N₁] with n hn
    have hB := (P70.units_positive n (hN₁.trans hn)).1
    refine (mixture_integral ha Q hB (fun k l hk => ?_) hφ hM').symm
    have e := base_eq n k l
    have : 0 ≤ B n * S09.basePairWeight n k l := by
      rw [e]; exact mul_nonneg (ringKernel_nonneg k l) (hcr n k l hn hk).1
    exact nonneg_of_mul_nonneg_right this hB
  refine Tendsto.congr' hG ?_
  refine tendsto_integral_filter_of_dominated_convergence ((Icc a (b + 1)).indicator fun _ => D * M) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun n => Measurable.aestronglyMeasurable ?_
    exact (measurable_from_top (f := fun k : ℕ => if scaleWindow a b n k then
      ∑' l, ringKernel k l * rho n k l * ∫ x, φ x ∂Q n k l else 0)).comp
      ((Nat.measurable_floor (R := ℝ)).comp (measurable_id.mul_const (B n)))
  · filter_upwards [eventually_ge_atTop N, P70.B_tendsto.eventually (eventually_ge_atTop 1)] with n hn hB1
    refine ae_of_all _ fun s => ?_
    have hB : 0 < B n := by linarith
    by_cases hk : scaleWindow a b n ⌊s * B n⌋₊
    · have hpos := (window_pos ha hk).1
      have hs0 : 0 ≤ s * B n := by
        by_contra hc
        rw [Nat.floor_of_nonpos (not_le.1 hc).le] at hpos
        exact lt_irrefl _ hpos
      have g1 := (le_div_iff₀ hB).1 hk.1
      have g2 := (div_le_iff₀ hB).1 hk.2
      have g3 := Nat.floor_le hs0
      have g4 := Nat.lt_floor_add_one (s * B n)
      have hs : s ∈ Icc a (b + 1) := by
        constructor
        · exact le_of_mul_le_mul_right (g1.trans g3) hB
        · refine le_of_mul_le_mul_right ?_ hB
          nlinarith
      rw [indicator_of_mem hs]
      simp only [G, hk, ite_true]
      rw [Real.norm_eq_abs]
      exact hrow n _ hn hk _ M hM0 (hq n _)
    · simp only [G, hk, ite_false, norm_zero]
      exact indicator_nonneg (fun _ _ => by positivity) s
  · exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  · have hne : ∀ c : ℝ, ∀ᵐ s : ℝ, s ≠ c := fun c => by
      simp [ae_iff]
    filter_upwards [hne a, hne b] with s hsa hsb
    by_cases hs : s ∈ Icc a b
    · have hs1 : a < s := lt_of_le_of_ne hs.1 hsa.symm
      have hs2 : s < b := lt_of_le_of_ne hs.2 hsb
      have hs0 : 0 < s := ha.trans hs1
      have hks := floor_scale s hs0.le
      have hw : ∀ᶠ n in atTop, scaleWindow a b n ⌊s * B n⌋₊ :=
        hks.eventually (Icc_mem_nhds hs1 hs2)
      rw [indicator_of_mem hs]
      have hrl := row_limit h1 h2 h3 ha hab hs0 hw hks (fun n l => ∫ x, φ x ∂Q n ⌊s * B n⌋₊ l) (Ψ := ∫ x, φ x ∂K s) (M := M)
        (fun n l => hq n _ l) (fun l hl => (hlim _ l s hs0 hks hl).2.2 φ hφc hφb)
      refine hrl.congr' ?_
      filter_upwards [hw] with n hn
      simp only [G, hn, ite_true]
    · rw [indicator_of_notMem hs]
      refine tendsto_const_nhds.congr' ?_
      have hev : ∀ᶠ n in atTop, ¬ scaleWindow a b n ⌊s * B n⌋₊ := by
        rcases lt_or_ge s 0 with h0 | h0
        · filter_upwards [P70.B_tendsto.eventually (eventually_ge_atTop 1)] with n hB1 hc
          have hpos := (window_pos ha hc).1
          rw [Nat.floor_of_nonpos (by nlinarith)] at hpos
          exact lt_irrefl _ hpos
        · have hks := floor_scale s h0
          exact hks.eventually (isClosed_Icc.isOpen_compl.mem_nhds hs)
      filter_upwards [hev] with n hn
      simp only [G, hn, ite_false]

end CriticalFK.P189
