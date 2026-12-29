import CriticalFK.P1490

/-! P1491, law of the disk in use, fifth part: the disk of an ordinary sphere has at most a constant times the law of critical disks, for functions
whose average over the critical disk is bounded uniformly in the perimeter. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1491
open I01 S03 P579 H19 P1490

theorem fill_le (red : Bool) (k l : ℕ) (F : S08.Filling → ℝ≥0∞) {M : ℝ≥0∞} (hM : ∀ p, ∫⁻ D, F ⟨p, D⟩ ∂criticalDisk p ≤ M) :
    ∫⁻ q, F (codeDisk red ⟨(k,l), q⟩) ∂ringFillings k l ≤ M := by
  have h1 := P484.volume_limit.1 k
  have h2 := P484.volume_limit.1 l
  have h3 : IsProbabilityMeasure (ringFillings k l) := (P505.ring_law.2.2.2 k l).2.2
  have h4 : IsProbabilityMeasure (independentDisks k l) := by unfold independentDisks; infer_instance
  have h5 : SFinite (ringWordLaw k l) := by unfold ringWordLaw; infer_instance
  have h6 : ringWordLaw k l univ = 1 := by
    have := h3.measure_univ
    rwa [ringFillings, ← univ_prod_univ, Measure.prod_prod, measure_univ (μ := independentDisks k l), mul_one] at this
  have h7 : ∫⁻ z : Disk k × Disk l, F (bif red then ⟨l, z.2⟩ else ⟨k, z.1⟩) ∂independentDisks k l ≤ M := by
    cases red
    · have := lintegral_prod_mul (μ := criticalDisk k) (ν := criticalDisk l) (f := fun D => F ⟨k, D⟩) (g := fun _ => 1)
        (Measurable.of_discrete).aemeasurable (Measurable.of_discrete).aemeasurable
      simp only [mul_one, lintegral_const, measure_univ] at this
      exact (le_of_eq this).trans (hM k)
    · have := lintegral_prod_mul (μ := criticalDisk k) (ν := criticalDisk l) (f := fun _ => 1) (g := fun E => F ⟨l, E⟩)
        (Measurable.of_discrete).aemeasurable (Measurable.of_discrete).aemeasurable
      simp only [one_mul, lintegral_const, measure_univ] at this
      exact (le_of_eq this).trans (hM l)
  calc _ = ∫⁻ _w, ∫⁻ z : Disk k × Disk l, F (bif red then ⟨l, z.2⟩ else ⟨k, z.1⟩) ∂independentDisks k l ∂ringWordLaw k l := by
        rw [ringFillings, lintegral_prod _ (Measurable.of_discrete).aemeasurable]
        rfl
    _ ≤ ∫⁻ _w, M ∂ringWordLaw k l := lintegral_mono fun _ => h7
    _ = M := by rw [lintegral_const, h6, mul_one]

theorem intensity_le {Q : ℝ} (hQ : 1 ≤ Q) (red : Bool) (F : S08.Filling → ℝ≥0∞) {M : ℝ≥0∞} (hM : ∀ p, ∫⁻ D, F ⟨p, D⟩ ∂criticalDisk p ≤ M) :
    ∫⁻ c, F (codeDisk red c) ∂P659.codeIntensity Q ≤ 4 * M := by
  rw [code_integral]
  have h1 : ∀ k l : ℕ, (if 0 < k ∧ centralWindow k l then
      ENNReal.ofReal (perimeterDensity Q k * ringKernel k l) * ∫⁻ q, F (codeDisk red ⟨(k,l), q⟩) ∂ringFillings k l else 0) ≤
      ENNReal.ofReal (perimeterDensity Q k) * ENNReal.ofReal (ringKernel k l) * M := by
    intro k l
    split_ifs
    · rw [← ENNReal.ofReal_mul (P659.density_nonneg Q k)]
      exact mul_le_mul_right (fill_le red k l F hM) _
    · exact zero_le
  refine (ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun l => h1 k l).trans ?_
  simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, P659.ring_mass, ENNReal.tsum_mul_right]
  gcongr
  calc _ ≤ (2:ℝ≥0∞) * 2 := mul_le_mul_left ((ENNReal.tsum_le_tsum fun k => P1817.density_le (by linarith) le_rfl).trans (P1817.geo_sum hQ)) _
    _ = 4 := by norm_num

/-- **The disk of an ordinary sphere against critical disks.** -/
theorem ordinary_fill : ∃ C : ℝ≥0, ∀ᶠ Q : ℝ in atTop, ∀ (red : Bool) (F : S08.Filling → ℝ≥0∞) (M : ℝ≥0∞),
    (∀ p, ∫⁻ D, F ⟨p, D⟩ ∂criticalDisk p ≤ M) → ∫⁻ z, F (zDisk red z) ∂ordinaryLaw Q ≤ C * M := by
  obtain ⟨c, hc, h⟩ := weight_floor
  have hfin : (ENNReal.ofReal c)⁻¹ * 4 ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne') (by norm_num)
  refine ⟨((ENNReal.ofReal c)⁻¹ * 4).toNNReal, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with Q h1 hQ red F M hM
  rw [ENNReal.coe_toNNReal hfin]
  have hf : Measurable fun z => F (zDisk red z) := (Measurable.of_discrete (f := F)).comp (zDisk_measurable red)
  have hg : Measurable fun x => F (codeDisk red (P659.readCode x)) :=
    (Measurable.of_discrete (f := fun c : P191.CutCode => F (codeDisk red c))).comp P659.readCode_measurable
  rw [ordinary_integral Q hf, mul_assoc]
  refine mul_le_mul' (ENNReal.inv_le_inv.2 h1) ?_
  calc _ ≤ ∫⁻ x, palmWeight Q x * F (codeDisk red (P659.readCode x)) ∂palmSource := by
        refine lintegral_mono fun x => ?_
        by_cases h : palmWeight Q x = 0
        · have : ordinaryWeight Q x = 0 := le_antisymm ((P514.ordinaryWeight_le Q x).trans h.le) bot_le
          simp only [this, zero_mul]; exact bot_le
        · simp only [zDisk_code red h]
          exact mul_le_mul_left (P514.ordinaryWeight_le Q x) _
    _ = ∫⁻ c, F (codeDisk red c) ∂P659.codeIntensity Q := by
        rw [← P659.weighted_readCode P505.ring_law, lintegral_map .of_discrete P659.readCode_measurable,
          lintegral_withDensity_eq_lintegral_mul _ (P659.palmWeight_measurable Q) hg]
        rfl
    _ ≤ _ := intensity_le hQ red F hM

end CriticalFK.P1491
