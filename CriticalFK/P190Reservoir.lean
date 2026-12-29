import CriticalFK.S09StatementsReservoir

/-! P190: integration of the fresh filling, for a joint measurable readout of
the outside data and the reservoir area. No hypotheses in this file. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace CriticalFK.P190
open CriticalFK.S09

/-- The critical disk law has mass at most one, whatever its partition function is. -/
theorem criticalDisk_univ_le (p : ℕ) : S03.criticalDisk p univ ≤ 1 := by
  rw [S03.criticalDisk, S03.boltzmannDisk, Measure.smul_apply,
    Measure.sum_apply _ .univ, smul_eq_mul]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.inv_mul_le_one _

instance criticalDisk_finite (p : ℕ) : IsFiniteMeasure (S03.criticalDisk p) :=
  ⟨(criticalDisk_univ_le p).trans_lt ENNReal.one_lt_top⟩

/-- Joint measurability of the sections, for any countable family of finite measures. -/
theorem measurable_section {O : Type*} [MeasurableSpace O] {β : ℕ → Type*}
    [∀ k, MeasurableSpace (β k)] (κ : ∀ k, Measure (β k)) [∀ k, SFinite (κ k)]
    {S : Set (O × (Σ k, β k))} (hS : MeasurableSet S) :
    Measurable (fun x : ℕ × O => κ x.1 {D | (x.2, (⟨x.1, D⟩ : Σ k, β k)) ∈ S}) := by
  refine measurable_from_prod_countable_right fun k => ?_
  have hk : Measurable (fun D : β k => (⟨k, D⟩ : Σ k, β k)) := fun s hs =>
    MeasurableSpace.measurableSet_iInf.1 hs k
  have hm : Measurable (fun x : O × β k => (x.1, (⟨k, x.2⟩ : Σ k, β k))) :=
    measurable_fst.prodMk (hk.comp measurable_snd)
  exact measurable_measure_prodMk_left (ν := κ k) (hm hS)

theorem measurable_filling {O : Type*} [MeasurableSpace O] {p : O → ℕ} (hp : Measurable p) :
    Measurable (fun o => (S03.criticalDisk (p o)).map
      (fun D => (o, (⟨p o, D⟩ : Σ k, S03.Disk k)))) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have h : (fun o => (S03.criticalDisk (p o)).map
      (fun D => (o, (⟨p o, D⟩ : Σ k, S03.Disk k))) S) =
      (fun x : ℕ × O => S03.criticalDisk x.1
        {D | (x.2, (⟨x.1, D⟩ : Σ k, S03.Disk k)) ∈ S}) ∘ fun o => (p o, o) := by
    funext o
    rw [Measure.map_apply (.of_discrete) hS]
    simp only [Function.comp_apply]
    congr 1
  rw [h]
  exact (measurable_section S03.criticalDisk hS).comp (hp.prodMk measurable_id)

theorem measurable_volume {O : Type*} [MeasurableSpace O] :
    Measurable (fun x : O × (Σ k, S03.Disk k) => S03.diskVolume x.2.2) := by
  have : Measurable (fun D : Σ k, S03.Disk k => S03.diskVolume D.2) :=
    fun s _ => MeasurableSpace.measurableSet_iInf.2 fun k => MeasurableSpace.measurableSet_top
  exact this.comp measurable_snd

theorem lintegral_filling {O : Type*} [MeasurableSpace O] (ρ : Measure O) {p : O → ℕ}
    (hp : Measurable p) {G : O × (Σ k, S03.Disk k) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G x ∂outsideFillings ρ p = ∫⁻ o, ∫⁻ D, G (o, ⟨p o, D⟩) ∂S03.criticalDisk (p o) ∂ρ := by
  rw [outsideFillings, Measure.lintegral_bind (measurable_filling hp).aemeasurable
    hG.aemeasurable]
  exact lintegral_congr fun o => lintegral_map hG .of_discrete

theorem outsideFillings_finite {O : Type*} [MeasurableSpace O] (ρ : Measure O)
    [IsFiniteMeasure ρ] {p : O → ℕ} (hp : Measurable p) :
    IsFiniteMeasure (outsideFillings ρ p) := by
  refine ⟨?_⟩
  rw [← lintegral_one, lintegral_filling ρ hp measurable_const]
  refine lt_of_le_of_lt (lintegral_mono fun o => ?_) (?_ : ∫⁻ _, 1 ∂ρ < ∞)
  · rw [lintegral_one]
    exact criticalDisk_univ_le _
  · rw [lintegral_one]
    exact measure_lt_top _ _

theorem measurable_multiplier {O : Type*} [MeasurableSpace O] {N : O → ℕ}
    (hN : Measurable N) (n : ℕ) : Measurable (exactVolumeMultiplier (outsideTotal N) n) := by
  have h : Measurable (outsideTotal N) := (hN.comp measurable_fst).add measurable_volume
  exact Measurable.ite (h (measurableSet_singleton _)) measurable_const measurable_const

theorem intensity_finite {O : Type*} [MeasurableSpace O] (ρ : Measure O)
    [IsFiniteMeasure ρ] {p : O → ℕ} (hp : Measurable p) (N : O → ℕ) (n : ℕ) :
    IsFiniteMeasure (exactVolumeIntensity (outsideFillings ρ p) (outsideTotal N) n) := by
  have := outsideFillings_finite ρ hp
  refine isFiniteMeasure_withDensity (ne_of_lt ?_)
  refine lt_of_le_of_lt (lintegral_mono fun x => (?_ : _ ≤ (n : ℝ≥0∞))) ?_
  · unfold exactVolumeMultiplier
    split_ifs <;> simp
  · rw [lintegral_const]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) (measure_lt_top _ _)

theorem measurable_outsideDensity {O : Type*} [MeasurableSpace O] {p N : O → ℕ}
    (hp : Measurable p) (hN : Measurable N) (n : ℕ) : Measurable (outsideDensity n p N) := by
  have h : outsideDensity n p N =
      (fun x : ℕ × ℕ => (n : ℝ≥0∞) * S03.volumeLaw x.1 {2 * (n : ℤ) - x.2}) ∘
        fun o => (p o, N o) := rfl
  rw [h]
  exact (Measurable.of_discrete).comp (hp.prodMk hN)

/-- On the exact-size event the scaled reservoir area is `1 - N/(2n)`. -/
theorem lintegral_exact {O : Type*} [MeasurableSpace O] (ρ : Measure O) {p N : O → ℕ}
    (hp : Measurable p) (hN : Measurable N) {n : ℕ} (hn : 0 < n)
    {H : O × ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x, H (x.1, (S03.diskVolume x.2.2 : ℝ) / (2 * n))
        ∂exactVolumeIntensity (outsideFillings ρ p) (outsideTotal N) n =
      ∫⁻ o, outsideDensity n p N o * H (o, 1 - (N o : ℝ) / (2 * n)) ∂ρ := by
  have hv : Measurable (fun x : O × (Σ k, S03.Disk k) =>
      H (x.1, (S03.diskVolume x.2.2 : ℝ) / (2 * n))) :=
    hH.comp (measurable_fst.prodMk
      (((measurable_from_nat (f := fun k : ℕ => (k : ℝ))).comp measurable_volume).div_const _))
  rw [exactVolumeIntensity, lintegral_withDensity_eq_lintegral_mul _
    (measurable_multiplier hN n) hv, lintegral_filling ρ hp ((measurable_multiplier hN n).mul hv)]
  refine lintegral_congr fun o => ?_
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpt : ∀ D : S03.Disk (p o),
      (exactVolumeMultiplier (outsideTotal N) n * fun x : O × (Σ k, S03.Disk k) =>
        H (x.1, (S03.diskVolume x.2.2 : ℝ) / (2 * n))) (o, ⟨p o, D⟩) =
      {D : S03.Disk (p o) | (S03.diskVolume D : ℤ) = 2 * (n : ℤ) - N o}.indicator
        (fun _ => n * H (o, 1 - (N o : ℝ) / (2 * n))) D := by
    intro D
    by_cases h : N o + S03.diskVolume D = 2 * n
    · have h' : (S03.diskVolume D : ℤ) = 2 * (n : ℤ) - N o := by omega
      have h2 : (S03.diskVolume D : ℝ) / (2 * n) = 1 - (N o : ℝ) / (2 * n) := by
        have : (N o : ℝ) + S03.diskVolume D = 2 * n := by exact_mod_cast h
        field_simp
        linarith
      simp [exactVolumeMultiplier, outsideTotal, h, h', h2]
    · have h' : ¬ (S03.diskVolume D : ℤ) = 2 * (n : ℤ) - N o := by omega
      simp [exactVolumeMultiplier, outsideTotal, h, h']
  rw [lintegral_congr hpt, lintegral_indicator_const .of_discrete, outsideDensity,
    S03.volumeLaw, Measure.map_apply .of_discrete (measurableSet_singleton _)]
  rw [mul_right_comm]
  rfl

/-- The density of the outside data in real numbers. -/
theorem outsideDensity_eq {O : Type*} (n : ℕ) (p N : O → ℕ) (o : O) :
    outsideDensity n p N o =
      ENNReal.ofReal ((n : ℝ) * S03.volumeMass (p o) (2 * (n : ℤ) - N o)) := by
  have hf : S03.volumeLaw (p o) {2 * (n : ℤ) - N o} ≠ ∞ := by
    rw [S03.volumeLaw]
    exact measure_ne_top _ _
  rw [outsideDensity, S03.volumeMass, ENNReal.ofReal_mul (Nat.cast_nonneg n),
    ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hf]

/-- Joint image form: `T` may read the reservoir area together with all outside data. -/
theorem map_exact {O Y : Type*} [MeasurableSpace O] [MeasurableSpace Y] (ρ : Measure O)
    {p N : O → ℕ} (hp : Measurable p) (hN : Measurable N) {n : ℕ} (hn : 0 < n)
    {T : O × ℝ → Y} (hT : Measurable T) :
    (exactVolumeIntensity (outsideFillings ρ p) (outsideTotal N) n).map
        (fun x => T (x.1, (S03.diskVolume x.2.2 : ℝ) / (2 * n))) =
      (ρ.withDensity (outsideDensity n p N)).map
        (fun o => T (o, 1 - (N o : ℝ) / (2 * n))) := by
  have h1 : Measurable (fun x : O × (Σ k, S03.Disk k) =>
      T (x.1, (S03.diskVolume x.2.2 : ℝ) / (2 * n))) :=
    hT.comp (measurable_fst.prodMk
      (((measurable_from_nat (f := fun k : ℕ => (k : ℝ))).comp measurable_volume).div_const _))
  have h2 : Measurable (fun o => T (o, 1 - (N o : ℝ) / (2 * n))) :=
    hT.comp (measurable_id.prodMk
      ((((measurable_from_nat (f := fun k : ℕ => (k : ℝ))).comp hN).div_const _).const_sub 1))
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg h1, lintegral_map hg h2]
  exact (lintegral_exact ρ hp hN hn (H := fun y => g (T y)) (hg.comp hT)).trans
    (lintegral_withDensity_eq_lintegral_mul _
      (measurable_outsideDensity hp hN n) (hg.comp h2)).symm

end CriticalFK.P190
