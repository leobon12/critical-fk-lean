import CriticalFK.S41DefsCut
import CriticalFK.P88Fields
import CriticalFK.P110Mark
import MoT.S13KG

/-! P282: the canonical chart of ONE field: when the length obeys the rule for dilations, the median radius is positive and the
canonical field is the same for all dilations. Measurability of the median radius and of the canonical field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical Pointwise

namespace CriticalFK.P282
open CriticalFK.S41

/-- The rule of the length for all dilations at once. -/
def Dil (γ : ℝ) (h : HField) : Prop :=
  ∀ a : ℝ, 0 < a → lenM γ (chg γ hWin (mulChart a) h) = (lenM γ h).map fun x => a⁻¹ * x

/-- Positive finite total length. -/
def Mass (γ : ℝ) (h : HField) : Prop := 0 < lenM γ h univ ∧ lenM γ h univ < ⊤

/-- The admissible radii. -/
def radii (γ : ℝ) (h : HField) : Set ℝ := {a | 0 < a ∧ lenM γ h univ ≤ 2 * lenM γ h (Icc (-a) a)}

variable {γ : ℝ} {h : HField}

theorem radii_up {a b : ℝ} (ha : a ∈ radii γ h) (hab : a ≤ b) : b ∈ radii γ h :=
  ⟨ha.1.trans_le hab, ha.2.trans (by gcongr)⟩

theorem radii_nonempty (H : Mass γ h) : (radii γ h).Nonempty := by
  have hU : ⋃ n : ℕ, Icc (-(n : ℝ)) n = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact mem_iUnion.2 ⟨n, abs_le.1 hn⟩
  have hm : Monotone fun n : ℕ => Icc (-(n : ℝ)) n := fun m n h => by
    have : (m : ℝ) ≤ n := by exact_mod_cast h
    exact Icc_subset_Icc (neg_le_neg this) this
  have ht := tendsto_measure_iUnion_atTop (μ := lenM γ h) hm
  rw [hU] at ht
  have h2 : lenM γ h univ / 2 < lenM γ h univ := ENNReal.half_lt_self H.1.ne' H.2.ne
  obtain ⟨n, hn, h1⟩ := ((ht.eventually (lt_mem_nhds h2)).and (eventually_ge_atTop 1)).exists
  refine ⟨n, by exact_mod_cast h1, ?_⟩
  have h3 : lenM γ h univ / 2 ≤ lenM γ h (Icc (-(n : ℝ)) n) := hn.le
  calc lenM γ h univ = 2 * (lenM γ h univ / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ _ := by gcongr

theorem median_pos (hγ : γ ≤ 2) (H : Mass γ h) : 0 < medianRadius γ h := by
  have h0 : lenM γ h {0} = 0 := P110.half_zero hγ h
  have hI : ⋂ n : ℕ, Icc (-((1 : ℝ) / (n + 1))) (1 / (n + 1)) = {0} := by
    ext x
    simp only [mem_iInter, mem_singleton_iff]
    constructor
    · intro hx
      have h1 : ∀ n : ℕ, |x| ≤ 1 / ((n : ℝ) + 1) := fun n => abs_le.2 (hx n)
      exact abs_eq_zero.1 (le_antisymm (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat h1) (abs_nonneg x))
    · rintro rfl n
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨by linarith, this.le⟩
  have hm : Antitone fun n : ℕ => Icc (-((1 : ℝ) / (n + 1))) (1 / (n + 1)) := fun m n h => by
    have : (1 : ℝ) / (n + 1) ≤ 1 / (m + 1) := by
      apply one_div_le_one_div_of_le (by positivity); exact_mod_cast Nat.succ_le_succ h
    exact Icc_subset_Icc (neg_le_neg this) this
  have ht := tendsto_measure_iInter_atTop (μ := lenM γ h) (fun n => measurableSet_Icc.nullMeasurableSet) hm
    ⟨0, ne_top_of_le_ne_top H.2.ne (measure_mono (subset_univ _))⟩
  rw [hI, h0] at ht
  have h2 : 0 < lenM γ h univ / 2 := ENNReal.half_pos H.1.ne'
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds h2)).exists
  have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  refine hp.trans_le (le_csInf (radii_nonempty H) fun a ha => ?_)
  by_contra hlt
  have h3 := (radii_up ha (not_le.1 hlt).le).2
  have h4 : 2 * lenM γ h (Icc (-((1 : ℝ) / (n + 1))) (1 / (n + 1))) < 2 * (lenM γ h univ / 2) :=
    (ENNReal.mul_lt_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).2 hn
  rw [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top] at h4
  exact absurd h3 (not_le.2 h4)

theorem median_dil (H : Dil γ h) {a : ℝ} (ha : 0 < a) :
    medianRadius γ (chg γ hWin (mulChart a) h) = a⁻¹ * medianRadius γ h := by
  have hu : lenM γ (chg γ hWin (mulChart a) h) univ = lenM γ h univ := by
    rw [H a ha, Measure.map_apply (measurable_const_mul _) MeasurableSet.univ, preimage_univ]
  have hi : ∀ r : ℝ, lenM γ (chg γ hWin (mulChart a) h) (Icc (-r) r) = lenM γ h (Icc (-(a * r)) (a * r)) := fun r => by
    rw [H a ha, Measure.map_apply (measurable_const_mul _) measurableSet_Icc]
    congr 1
    ext x
    simp only [mem_preimage, mem_Icc]
    rw [inv_mul_eq_div, le_div_iff₀ ha, div_le_iff₀ ha]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have e : radii γ (chg γ hWin (mulChart a) h) = a⁻¹ • radii γ h := by
    ext r
    rw [mem_inv_smul_set_iff₀ ha.ne']
    show (0 < r ∧ _) ↔ (0 < a • r ∧ _)
    rw [hu, hi, smul_eq_mul]
    exact and_congr_left fun _ => (mul_pos_iff_of_pos_left ha).symm
  show sInf (radii γ _) = a⁻¹ * sInf (radii γ h)
  rw [e, Real.sInf_smul_of_nonneg (inv_pos.2 ha).le, smul_eq_mul]

/-- **One field for all charts.** -/
theorem canon_dil (hγ : γ ≤ 2) (H : Dil γ h) (hM : Mass γ h) {a : ℝ} (ha : 0 < a) :
    canon γ (chg γ hWin (mulChart a) h) = canon γ h := by
  have hr := median_pos hγ hM
  have hr' : 0 < a⁻¹ * medianRadius γ h := mul_pos (inv_pos.2 ha) hr
  unfold canon
  rw [median_dil H ha, chg_comp γ (conf_mul_half ha) (conf_mul_half hr')]
  congr 1
  funext z
  show (a : ℂ) * (((a⁻¹ * medianRadius γ h : ℝ) : ℂ) * z) = _
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel_left₀ ha.ne']; rfl

/-- The canonical field is a chart of the same surface. -/
theorem canon_bead (hγ : γ ≤ 2) (hM : Mass γ h) : Bead.of γ (canon γ h) = Bead.of γ h := by
  refine (Quot.sound ⟨medianRadius γ h, median_pos hγ hM, ?_⟩).symm
  exact Prod.ext rfl (funext fun i => i.elim0)

/-! ## Measurability -/

theorem measurableSet_mass (γ : ℝ) : MeasurableSet {h | Mass γ h} := by
  have m : Measurable fun h => lenM γ h univ := (Measure.measurable_coe MeasurableSet.univ).comp (P88.measurable_halfLength γ)
  exact (measurableSet_lt measurable_const m).inter (measurableSet_lt m measurable_const)

theorem measurable_median (γ : ℝ) : Measurable fun h => if Mass γ h then medianRadius γ h else 1 := by
  have mI : ∀ S : Set ℝ, MeasurableSet S → Measurable fun h => lenM γ h S := fun S hS =>
    (Measure.measurable_coe hS).comp (P88.measurable_halfLength γ)
  refine measurable_of_Iio fun t => ?_
  have e : (fun h => if Mass γ h then medianRadius γ h else 1) ⁻¹' Iio t =
      ({h | Mass γ h} ∩ ⋃ q : ℚ, {h | (0 < (q : ℝ) ∧ (q : ℝ) < t) ∧ lenM γ h univ ≤ 2 * lenM γ h (Icc (-(q : ℝ)) q)}) ∪
        ({h | Mass γ h}ᶜ ∩ {_h | (1 : ℝ) < t}) := by
    ext h
    simp only [mem_preimage, mem_Iio, mem_union, mem_inter_iff, mem_iUnion, mem_ofPred_eq, mem_compl_iff]
    by_cases hM : Mass γ h
    · simp only [hM, ite_true, true_and, not_true, false_and, or_false]
      constructor
      · intro hlt
        obtain ⟨a, ha, hat⟩ := exists_lt_of_csInf_lt (radii_nonempty hM) hlt
        obtain ⟨q, h1, h2⟩ := exists_rat_btwn hat
        have := radii_up ha h1.le
        exact ⟨q, ⟨this.1, h2⟩, this.2⟩
      · rintro ⟨q, ⟨h1, h2⟩, h3⟩
        exact (csInf_le ⟨0, fun a ha => ha.1.le⟩ (show (q : ℝ) ∈ radii γ h from ⟨h1, h3⟩)).trans_lt h2
    · simp only [hM, ite_false, false_and, not_false_iff, true_and, false_or]
  rw [e]
  refine ((measurableSet_mass γ).inter (MeasurableSet.iUnion fun q => ?_)).union
    ((measurableSet_mass γ).compl.inter (MeasurableSet.const _))
  exact (MeasurableSet.const _).inter (measurableSet_le (mI _ MeasurableSet.univ) ((mI _ measurableSet_Icc).const_mul 2))

theorem aemeasurable_canon (hγ : γ ≤ 2) {μ : Measure HField} (H : ∀ᵐ h ∂μ, Mass γ h) : AEMeasurable (canon γ) μ := by
  have m1 : Measurable fun h : HField => (h, Real.log (if Mass γ h then medianRadius γ h else 1)) :=
    measurable_id.prodMk (Real.measurable_log.comp (measurable_median γ))
  have m2 := (S13K.measurable_dil γ).comp m1
  refine ⟨_, m2, ?_⟩
  filter_upwards [H] with h hM
  have e : Real.exp (Real.log (if Mass γ h then medianRadius γ h else 1)) = medianRadius γ h := by
    rw [ite_eq_left hM, Real.exp_log (median_pos hγ hM)]
  unfold canon
  rw [← e]
  rfl

end CriticalFK.P282
