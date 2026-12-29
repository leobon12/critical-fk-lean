import CriticalFK.S41StatementsBeads
import CriticalFK.P130Length
import CriticalFK.P88Fields

/-! P285, 1: a constant added to a bead: lengths and median radius, for every field and every `γ`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P285
open CriticalFK.S41

/-! ## Lengths -/

theorem lenM_shift (γ : ℝ) (h : HField) (c : ℝ) :
    lenM γ (shift h c) = ENNReal.ofReal (Real.exp (γ / 2 * c)) • lenM γ h := by
  unfold lenM S04.halfLength S04.boundaryInitial
  by_cases hγ : γ = 2
  · subst hγ
    simp only [ite_eq_left]
    rw [P130.critical_shift, smul_comm]; norm_num
  · simp only [ite_eq_right hγ]
    rw [P130.below_shift, smul_comm]

theorem lenM_zero (γ : ℝ) (h : HField) : lenM γ h {0} = 0 := by
  unfold lenM S04.halfLength S04.boundaryInitial
  rw [Measure.smul_apply, smul_eq_mul]
  refine mul_eq_zero_of_right _ ?_
  split_ifs with hγ
  · unfold S04.boundaryCritical
    split_ifs with H
    · have h1 := H.choose_spec.1; rwa [compl_compl] at h1
    · rfl
  · unfold S04.boundaryBelow
    rw [Measure.smul_apply, smul_eq_mul]
    refine mul_eq_zero_of_right _ ?_
    unfold Anc.edgeLen
    split_ifs with H
    · have h1 := H.choose_spec.1; rwa [compl_compl] at h1
    · rfl

theorem len_shift (γ : ℝ) (s : Side) (h : HField) (c : ℝ) :
    len γ s (shift h c) = ENNReal.ofReal (Real.exp (γ / 2 * c)) * len γ s h := by
  unfold len; rw [lenM_shift, Measure.smul_apply, smul_eq_mul]

theorem ray_left : Side.left.ray = Iio 0 := by ext x; simp [Side.ray, Side.sign]
theorem ray_right : Side.right.ray = Ioi 0 := by ext x; simp [Side.ray, Side.sign]

theorem meas_ray (s : Side) : MeasurableSet s.ray := by
  cases s
  · rw [ray_left]; exact measurableSet_Iio
  · rw [ray_right]; exact measurableSet_Ioi

theorem measurable_lenM (γ : ℝ) : Measurable (lenM γ) := P88.measurable_halfLength γ

theorem measurable_len (γ : ℝ) (s : Side) : Measurable (len γ s) :=
  (Measure.measurable_coe (meas_ray s)).comp (measurable_lenM γ)

/-- Both lengths positive and finite. -/
def Good (γ : ℝ) (h : HField) : Prop := ∀ s, 0 < len γ s h ∧ len γ s h < ⊤

theorem Good.shift {γ : ℝ} {h : HField} (H : Good γ h) (c : ℝ) : Good γ (shift h c) := fun s => by
  rw [len_shift]
  exact ⟨ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' (H s).1.ne',
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (H s).2⟩

theorem lenM_univ (γ : ℝ) (h : HField) : lenM γ h univ = len γ .left h + len γ .right h := by
  have e : (univ : Set ℝ) = (Iio 0 ∪ Ioi 0) ∪ {0} := by
    ext x; rcases lt_trichotomy x 0 with h | h | h <;> simp [h, eq_or_ne]
  have h1 : lenM γ h univ = lenM γ h (Iio 0 ∪ Ioi 0) := by
    refine le_antisymm ?_ (measure_mono (subset_univ _))
    rw [e]; refine (measure_union_le _ _).trans ?_
    rw [lenM_zero, add_zero]
  have hd : Disjoint (Iio (0 : ℝ)) (Ioi 0) := Set.disjoint_left.2 fun x h h' => lt_asymm (mem_Iio.1 h) (mem_Ioi.1 h')
  rw [h1, measure_union hd measurableSet_Ioi, len, len, ray_left, ray_right]

/-! ## The median radius -/

/-- The radii which are large enough. -/
def Big (γ : ℝ) (h : HField) (a : ℝ) : Prop := 0 < a ∧ lenM γ h univ ≤ 2 * lenM γ h (Icc (-a) a)

theorem Big.mono {γ : ℝ} {h : HField} {a b : ℝ} (H : Big γ h a) (hab : a ≤ b) : Big γ h b :=
  ⟨H.1.trans_le hab, H.2.trans (by gcongr)⟩

theorem med_shift (γ : ℝ) (h : HField) (c : ℝ) : medianRadius γ (shift h c) = medianRadius γ h := by
  unfold medianRadius
  congr 1; ext a
  simp only [mem_ofPred_eq, lenM_shift, Measure.smul_apply, smul_eq_mul]
  refine and_congr_right fun _ => ?_
  rw [mul_left_comm]
  exact ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top

theorem measurable_med (γ : ℝ) : Measurable (medianRadius γ) := by
  refine measurable_of_Iio fun r => ?_
  have hB : ∀ q : ℚ, MeasurableSet {h : HField | Big γ h q} := fun q =>
    (MeasurableSet.const _).inter (measurableSet_le ((Measure.measurable_coe MeasurableSet.univ).comp (measurable_lenM γ))
      (((Measure.measurable_coe measurableSet_Icc).comp (measurable_lenM γ)).const_mul 2))
  have e : medianRadius γ ⁻¹' Iio r = (⋃ q : ℚ, {h | (q : ℝ) < r ∧ Big γ h q}) ∪
      ({_h | 0 < r} ∩ (⋃ q : ℚ, {h | Big γ h q})ᶜ) := by
    ext h
    have hbd : BddBelow {a | Big γ h a} := ⟨0, fun a ha => ha.1.le⟩
    simp only [mem_preimage, mem_Iio, mem_union, mem_iUnion, mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
    change sInf {a | Big γ h a} < r ↔ _
    constructor
    · intro H
      by_cases hne : {a | Big γ h a}.Nonempty
      · obtain ⟨a, ha, har⟩ := (csInf_lt_iff hbd hne).1 H
        obtain ⟨q, h1, h2⟩ := exists_rat_btwn har
        exact Or.inl ⟨q, h2, Big.mono ha h1.le⟩
      · rw [not_nonempty_iff_eq_empty] at hne
        rw [hne, Real.sInf_empty] at H
        refine Or.inr ⟨H, ?_⟩
        rintro ⟨q, hq⟩
        exact (hne ▸ (show (q : ℝ) ∈ {a | Big γ h a} from hq) : (q : ℝ) ∈ (∅ : Set ℝ))
    · rintro (⟨q, h1, h2⟩ | ⟨h1, h2⟩)
      · exact (csInf_le hbd h2).trans_lt h1
      · have : {a | Big γ h a} = ∅ := by
          refine eq_empty_of_forall_notMem fun a ha => h2 ?_
          obtain ⟨q, hq⟩ := exists_rat_gt a
          exact ⟨q, Big.mono ha hq.le⟩
        rw [this, Real.sInf_empty]; exact h1
  rw [e]
  refine (MeasurableSet.iUnion fun q => (MeasurableSet.const _).inter (hB q)).union
    ((MeasurableSet.const _).inter (MeasurableSet.iUnion hB).compl)

theorem med_pos {γ : ℝ} {h : HField} (H : Good γ h) : 0 < medianRadius γ h := by
  have hfin : lenM γ h univ ≠ ⊤ := by
    rw [lenM_univ]; exact ENNReal.add_ne_top.2 ⟨(H _).2.ne, (H _).2.ne⟩
  have hpos : 0 < lenM γ h univ := by rw [lenM_univ]; exact (H _).1.trans_le le_self_add
  have hF : IsFiniteMeasure (lenM γ h) := ⟨hfin.lt_top⟩
  -- the radii `a → ∞` are large enough
  have hne : ∃ a, Big γ h a := by
    have ht : Tendsto (fun n : ℕ => 2 * lenM γ h (Icc (-(n : ℝ)) n)) atTop (𝓝 (2 * lenM γ h univ)) := by
      refine ENNReal.Tendsto.const_mul ?_ (Or.inr (by simp))
      have hU : (⋃ n : ℕ, Icc (-(n : ℝ)) n) = univ := by
        refine eq_univ_of_forall fun x => ?_
        obtain ⟨n, hn⟩ := exists_nat_ge |x|
        exact mem_iUnion.2 ⟨n, abs_le.1 hn⟩
      rw [← hU]
      exact tendsto_measure_iUnion_atTop fun m n hmn => Icc_subset_Icc (by simpa using hmn) (by simpa using hmn)
    have h2 : lenM γ h univ < 2 * lenM γ h univ := by
      rw [two_mul]; exact ENNReal.lt_add_right hfin hpos.ne'
    obtain ⟨n, h3, h4⟩ := ((ht.eventually (lt_mem_nhds h2)).and (eventually_ge_atTop 1)).exists
    exact ⟨n, by exact_mod_cast h4, h3.le⟩
  -- small radii are not
  have ht : Tendsto (fun n : ℕ => 2 * lenM γ h (Icc (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1)))) atTop (𝓝 (2 * 0)) := by
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr (by simp))
    have hI : (⋂ n : ℕ, Icc (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1))) = {0} := by
      ext x
      simp only [mem_iInter, mem_singleton_iff]
      refine ⟨fun hx => ?_, fun hx n => by subst hx; exact ⟨by simp; positivity, by positivity⟩⟩
      by_contra h0
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 h0)
      exact absurd (abs_le.2 (hx n)) (not_le.2 hn)
    rw [← lenM_zero γ h, ← hI]
    refine tendsto_measure_iInter_atTop (fun _ => measurableSet_Icc.nullMeasurableSet) (fun m n hmn => ?_)
      ⟨0, measure_ne_top _ _⟩
    have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity); gcongr
    exact Icc_subset_Icc (neg_le_neg this) this
  rw [mul_zero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hpos)).exists
  refine (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity).trans_le (le_csInf hne fun a ha => ?_)
  by_contra hlt
  exact absurd (Big.mono (b := 1 / ((n : ℝ) + 1)) ha (not_le.1 hlt).le).2 (not_le.2 hn)

end CriticalFK.P285
