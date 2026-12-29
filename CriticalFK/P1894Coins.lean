import CriticalFK.P1759Law

/-! P1894: a seed which shows a coin is again a seed. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1894
open CriticalFK.I01 P1759

/-- Lower half if P, upper half if Q, else the seed itself. -/
def tilt (P Q : Prop) (s : ℝ) : ℝ := if P then s / 2 else if Q then (s + 1) / 2 else s

theorem tilt_measurable {A : Type*} [MeasurableSpace A] {P Q : A → Prop} {s : A → ℝ} (hP : MeasurableSet {a | P a}) (hQ : MeasurableSet {a | Q a})
    (hs : Measurable s) : Measurable fun a => tilt (P a) (Q a) (s a) :=
  Measurable.ite hP (hs.div_const 2) (Measurable.ite hQ ((hs.add_const 1).div_const 2) hs)

theorem half_law {A : Set ℝ} (hA : MeasurableSet A) : seedLaw {s | s / 2 ∈ A} = 2 * volume (A ∩ Ico 0 (1/2)) := by
  have hm : MeasurableSet {s : ℝ | s / 2 ∈ A} := (measurable_id.div_const 2) hA
  rw [seedLaw, Measure.restrict_apply hm]
  have e : {s : ℝ | s / 2 ∈ A} ∩ Ico 0 1 = (fun s => (1/2 : ℝ) * s) ⁻¹' (A ∩ Ico 0 (1/2)) := by
    ext s
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ico, mem_preimage, show (1/2:ℝ) * s = s / 2 by ring]
    refine and_congr_right fun _ => ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩, fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  rw [e, Real.volume_preimage_mul_left (by norm_num)]
  norm_num

theorem upper_law {A : Set ℝ} (hA : MeasurableSet A) : seedLaw {s | (s + 1) / 2 ∈ A} = 2 * volume (A ∩ Ico (1/2) 1) := by
  have hm : MeasurableSet {s : ℝ | (s + 1) / 2 ∈ A} := ((measurable_id.add_const 1).div_const 2) hA
  rw [seedLaw, Measure.restrict_apply hm]
  have e : {s : ℝ | (s + 1) / 2 ∈ A} ∩ Ico 0 1 = (fun s => (1/2 : ℝ) * s) ⁻¹' ((fun s => s + 1/2) ⁻¹' (A ∩ Ico (1/2) 1)) := by
    ext s
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ico, mem_preimage, show (1/2:ℝ) * s + 1/2 = (s + 1) / 2 by ring]
    refine and_congr_right fun _ => ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩, fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  rw [e, Real.volume_preimage_mul_left (by norm_num), measure_preimage_add_right]
  norm_num

theorem halves {A : Set ℝ} (hA : MeasurableSet A) : volume (A ∩ Ico 0 (1/2)) + volume (A ∩ Ico (1/2) 1) = seedLaw A := by
  rw [seedLaw, Measure.restrict_apply hA, ← Ico_union_Ico_eq_Ico (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ) ≤ 1 by norm_num), inter_union_distrib_left,
    measure_union _ (hA.inter measurableSet_Ico)]
  exact (Ico_disjoint_Ico_same).mono inter_subset_right inter_subset_right

theorem low_half : seedLaw (Iio (1/2 : ℝ)) = 2⁻¹ := by
  rw [seedLaw, Measure.restrict_apply measurableSet_Iio, show Iio (1/2:ℝ) ∩ Ico 0 1 = Ico 0 (1/2) by
    ext s; simp only [mem_inter_iff, mem_Iio, mem_Ico]; exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, by linarith [h.2]⟩⟩, Real.volume_Ico,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

/-- The coin which is read from a seed. -/
def flip (c : ℝ) : Bool := decide (c < 1/2)

theorem flip_true : flip ⁻¹' {true} = Iio (1/2) := by ext c; simp [flip]

theorem flip_measurable : Measurable flip := measurable_to_bool (by rw [flip_true]; exact measurableSet_Iio)

theorem flip_law : seedLaw.map flip = (PMF.uniformOfFintype Bool).toMeasure := by
  have : IsProbabilityMeasure (seedLaw.map flip) := (Measure.isProbabilityMeasure_map_iff flip_measurable.aemeasurable).2 inferInstance
  have ht : (seedLaw.map flip) {true} = 2⁻¹ := by
    rw [Measure.map_apply flip_measurable (measurableSet_singleton _), flip_true, low_half]
  have hf : (seedLaw.map flip) {false} = 2⁻¹ := by
    have h := prob_compl_eq_one_sub (μ := seedLaw.map flip) (measurableSet_singleton true)
    rw [show ({true} : Set Bool)ᶜ = {false} by ext b; cases b <;> simp, ht] at h
    rw [h]; exact ENNReal.one_sub_inv_two
  refine Measure.ext_of_singleton fun b => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  cases b
  · rw [hf]; simp
  · rw [ht]; simp

/-- **One seed which shows one coin.** -/
theorem show_law (r : Bool) : (seedLaw.prod seedLaw).map (fun y => tilt (flip y.1 = r) (flip y.1 ≠ r) y.2) = seedLaw := by
  have hE : MeasurableSet {c : ℝ | flip c = r} := flip_measurable (measurableSet_singleton r)
  have hm : Measurable fun y : ℝ × ℝ => tilt (flip y.1 = r) (flip y.1 ≠ r) y.2 :=
    tilt_measurable (measurable_fst hE) (measurable_fst hE.compl) measurable_snd
  ext A hA
  rw [Measure.map_apply hm hA, Measure.prod_apply (hm hA)]
  have e : ∀ c, seedLaw (Prod.mk c ⁻¹' ((fun y : ℝ × ℝ => tilt (flip y.1 = r) (flip y.1 ≠ r) y.2) ⁻¹' A)) =
      {c | flip c = r}.indicator (fun _ => 2 * volume (A ∩ Ico 0 (1/2))) c + {c | flip c = r}ᶜ.indicator (fun _ => 2 * volume (A ∩ Ico (1/2) 1)) c := by
    intro c
    by_cases h : flip c = r
    · rw [indicator_of_mem (show c ∈ {c | flip c = r} from h), indicator_of_notMem (show c ∉ {c | flip c = r}ᶜ from not_not.2 h), add_zero, ← half_law hA]
      congr 1; ext s; simp [tilt, h]
    · rw [indicator_of_notMem (show c ∉ {c | flip c = r} from h), indicator_of_mem (show c ∈ {c | flip c = r}ᶜ from h), zero_add, ← upper_law hA]
      congr 1; ext s; simp [tilt, h]
  have hr : seedLaw {c | flip c = r} = 2⁻¹ := by
    have h : (seedLaw.map flip) {r} = 2⁻¹ := by
      rw [flip_law, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]; simp
    rwa [Measure.map_apply flip_measurable (measurableSet_singleton _)] at h
  have hr' : seedLaw {c | flip c = r}ᶜ = 2⁻¹ := by rw [prob_compl_eq_one_sub hE, hr]; exact ENNReal.one_sub_inv_two
  rw [lintegral_congr e, lintegral_add_left (measurable_const.indicator hE), lintegral_indicator_const hE, lintegral_indicator_const hE.compl, hr, hr',
    ← add_mul, ← mul_add, halves hA, mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

end CriticalFK.P1894
