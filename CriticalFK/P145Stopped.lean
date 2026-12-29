import CriticalFK.P145Selection
import CriticalFK.S07DefsLimitLaws

/-! Measurability of the complete observation at a selected jump. In
particular, the fallback in `stoppedCadlag` is never used. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P145
open S07

/-- Deterministic stopping preserves the càdlàg property, also at time zero.
The argument is the same one as `P162.cadlag_stop`, without importing S08. -/
theorem cadlag_stoppedPrefix {E : Type*} [TopologicalSpace E]
    {x : ℝ≥0 → E} (hx : IsCadlag x) (h : ℝ≥0) :
    IsCadlag (fun t => x (min t h)) where
  isRightContinuous t := by
    show Tendsto _ (𝓝[>] t) (𝓝 (x (min t h)))
    rcases lt_or_ge t h with ht | ht
    · rw [min_eq_left ht.le]
      refine (hx.isRightContinuous t).tendsto.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT ht] with s hs
      rw [min_eq_left hs.2.le]
    · rw [min_eq_right ht]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [min_eq_right (ht.trans hs.le)]
  tendsto_nhdsLT t := by
    rcases le_or_gt t h with ht | ht
    · obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT t
      refine ⟨l, hl.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [min_eq_left (hs.le.trans ht)]
    · refine ⟨x h, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT ht] with s hs
      rw [min_eq_right hs.1.le]

theorem stoppedCadlag_val (v : CornerPath) (t s : ℝ≥0) :
    (stoppedCadlag v t).val s = v.2.val (min s t) := by
  have h : IsCadlag (F04.stoppedPrefix t v.2.val) := cadlag_stoppedPrefix v.2.property t
  simp only [stoppedCadlag, dite_eq_left h, F04.stoppedPrefix]

theorem measurable_stoppedCadlag :
    Measurable (fun p : CornerPath × ℝ≥0 => stoppedCadlag p.1 p.2) := by
  suffices h : Measurable (fun p : CornerPath × ℝ≥0 => (stoppedCadlag p.1 p.2).val) from
    h.subtype_mk
  apply Measurable.of_eval
  intro s
  simp only [stoppedCadlag_val]
  exact measurable_path_joint.comp (measurable_fst.prodMk
    (measurable_const.min measurable_snd))

theorem measurable_selectedValue (q : JumpTest) (hq : AdmissibleTest q)
    {F : ℝ≥0 × RawPath → ℝ} (hF : Measurable F) :
    Measurable (selectedValue q F) := by
  have hs := measurable_selectedStop q hq
  have ht := hs.ennreal_toNNReal
  have hw := measurable_stoppedCadlag.comp (measurable_id.prodMk ht)
  exact Measurable.ite (measurableSet_lt hs measurable_fst)
    (hF.comp (ht.prodMk hw)) measurable_const

theorem measurable_selectedSmall (q : JumpTest) (hq : AdmissibleTest q) (δ : ℝ) :
    MeasurableSet {v | selectedStop q v < v.1 ∧
      perimeter v (selectedStop q v).toNNReal < δ} := by
  have hs := measurable_selectedStop q hq
  have hv := measurable_path_joint.comp (measurable_id.prodMk hs.ennreal_toNNReal)
  exact (measurableSet_lt hs measurable_fst).inter
    (measurableSet_lt (hv.fst.add hv.snd) measurable_const)

theorem selectedValue_eq_zero_of_empty (q : JumpTest) (v : CornerPath)
    (h : ¬ ∃ t, Selected q v t) (F : ℝ≥0 × RawPath → ℝ) :
    selectedValue q F v = 0 := by
  simp [selectedValue, (selectedStop_eq_top_iff q v).2 h]

theorem selectedStop_horizon_zero (q : JumpTest) (h : q.horizon = 0) (v : CornerPath) :
    selectedStop q v = ⊤ := by
  apply (selectedStop_eq_top_iff q v).2
  rintro ⟨t, ht⟩
  exact (not_lt_of_ge (h ▸ ht.1)) ht.2.1.1

theorem selectedStop_constant (q : JumpTest) (T : ℝ≥0∞) (z : ℝ × ℝ) :
    selectedStop q (T, S05.constantLengths z) = ⊤ := by
  apply (selectedStop_eq_top_iff q _).2
  rintro ⟨t, ht⟩
  have h : sideJump (T, S05.constantLengths z) q.side t = 0 := by
    have hl : Function.leftLim (sidePath (T, S05.constantLengths z) q.side) t =
        coordinate q.side z := by
      change Function.leftLim (fun _ : ℝ≥0 => coordinate q.side z) t = coordinate q.side z
      exact (continuousWithinAt_const (b := coordinate q.side z)).leftLim_eq
    simp only [sideJump, sideLeft, hl]
    cases q.side <;> simp [sidePath, coordinate, S05.constantLengths]
  exact ht.2.1.2.2 h

#print axioms measurable_selectedValue
#print axioms selectedStop_constant

end CriticalFK.P145
