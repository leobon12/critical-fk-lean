import CriticalFK.P564Along

/-! P1192: `P564.Gap4` and the active slot. After a designated right bridge which swallows old slots the
new active slot is an OLD slot. A terminal which starts there has it at place 0, but the arc of the
other old slots begins only behind the new slots of the left side. So one of the labels is 0, the
lower end in the first text of `P564.entryExtra` (`firstExtra`) is 0, and `RegularEntry` asks for labels in a gap. The corrected
reading leaves the active slot out. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P1192
open I01 P564

/-- An example of the step: old slots 0 to 9, target 5; new slots 20, 21 on the left and 30, 31 on the
right, active slot 31. A right bridge which detaches 30 and 9 (paired slot 8) makes the OLD slot 7 active;
the next slots of the survivor are the new ones 21, 20 and then the old ones 2, 3, 4, 5, 6. -/
example : S08.applySlot ⟨5,31,[4,3,2,20,21],[6,7,8,9,30]⟩ (.bridge .right 2 8) =
    some ⟨5,7,[4,3,2,20,21],[6]⟩ := by decide

/-- The first text of `P564.entryExtra`, before a repair. -/
def firstExtra (m : EntryMode) : EntryExtra :=
  (fun k => insideLabel (m.2.2.1 k),⨅ k, labelOr 1 (m.2.2.1 k),⨆ k, labelOr 0 (m.2.2.1 k))

/-- One label on the active slot makes the lower end 0 in the first text. -/
theorem lower_end_zero {m : EntryMode} (h0 : ∃ k, m.2.2.1 k = .inr 0)
    (h : ∀ k r, m.2.2.1 k = .inr r → 0 ≤ r) : (firstExtra m).2.1 = 0 := by
  obtain ⟨k,hk⟩ := h0
  have hb : ∀ k, 0 ≤ labelOr 1 (m.2.2.1 k) := by
    intro k
    cases hl : m.2.2.1 k with
    | inl u => exact zero_le_one
    | inr r =>
      simp only [labelOr]
      split_ifs
      · exact h k r hl
      · exact zero_le_one
  refine le_antisymm ?_ (le_ciInf hb)
  refine (ciInf_le ⟨0,by rintro _ ⟨k,rfl⟩; exact hb k⟩ k).trans ?_
  simp [hk, labelOr]

/-- Entry data with lower end 0 and no label close to 0 are not regular. -/
theorem not_regular {r δ : ℝ} {m : EntryMode} {e : EntryExtra} (hf : m.1 = false)
    (h0 : e.2.1 = 0) (hδ : 0 < δ) (h1 : δ ≤ e.2.2)
    (h : ∀ k x, m.2.2.1 k = .inr x → x = 0 ∨ δ ≤ x) : ¬ RegularEntry (.inr r) m e := by
  rintro (h' | ⟨-, h' | ⟨-,-,-,-,-,h'⟩⟩)
  · cases h'
  · rw [hf] at h'; cases h'
  · obtain ⟨k,-,x,hx,hk⟩ := h' 0 δ h0.le hδ h1
    rcases h k x hk with rfl | hx'
    · exact lt_irrefl _ hx.1
    · exact absurd hx.2 (not_lt.2 hx')

/-- The label of a slot inside of the disk, the active slot excluded. -/
def lowLabel : Unit ⊕ ℝ → ℝ
  | .inl _ => 1
  | .inr r => if 0 < r ∧ r < 1 then r else 1

/-- CORRECTED `P564.entryExtra`: only the lower end is changed. -/
def fixedExtra (m : EntryMode) : EntryExtra :=
  (fun k => insideLabel (m.2.2.1 k),⨅ k, lowLabel (m.2.2.1 k),⨆ k, labelOr 0 (m.2.2.1 k))

def fixedScale (P : ℝ) (h : Header) : ScaledHeader :=
  ((h.1,fun i => scaledSize P (h.2 i)),fun i => fixedExtra (h.1.2 i))

theorem lowLabel_measurable : Measurable lowLabel :=
  measurable_fun_sum measurable_const
    (Measurable.ite measurableSet_Ioo measurable_id measurable_const)

theorem fixedExtra_measurable : Measurable fixedExtra := by
  have hl : ∀ k, Measurable fun m : EntryMode => m.2.2.1 k := fun k =>
    (measurable_pi_apply k).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have h0 : Measurable fun r : ℝ => decide (r < 1) := measurable_to_bool (by
    convert measurableSet_Iio (a := (1:ℝ)) using 1
    ext
    simp)
  have h1 : Measurable insideLabel := measurable_fun_sum measurable_const h0
  have h2 : Measurable (labelOr 0) := measurable_fun_sum measurable_const
    (Measurable.ite measurableSet_Iio measurable_id measurable_const)
  exact (measurable_pi_iff.2 fun k => h1.comp (hl k)).prodMk
    ((Measurable.iInf fun k => lowLabel_measurable.comp (hl k)).prodMk
      (Measurable.iSup fun k => h2.comp (hl k)))

theorem fixedScale_measurable (P : ℝ) : Measurable (fixedScale P) :=
  (measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
    (measurable_of_countable (scaledSize P)).comp ((measurable_pi_apply i).comp measurable_snd))).prodMk
    (measurable_pi_iff.2 fun i => fixedExtra_measurable.comp
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)))

/-- `P564.HeaderLimit` with the corrected reading. -/
def FixedLimit {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (c : FiniteChartCode) (bound : ℕ)
    (a : ℕ → RawChartKey c) (q : Measure ScaledHeader) : Prop :=
  ∀ f : ScaledHeader →ᵇ ℝ, Filter.Tendsto (fun j =>
    ∫ z, f (fixedScale (p.scale j) (headerAt p c j z)) ∂givenKey p c bound j (a j)) Filter.atTop
      (nhds (∫ h, f h ∂q))

/-- `P564.Gap4` with the corrected reading. -/
def Gap4Fixed : Prop :=
  OnBlockCharts fun p _ L c => ∀ bound, ∃ supported : Set ChartScales,
    (∀ᵐ s ∂(limitChartMeasure p c bound).map (fun z => (L.cut c z).1), s ∈ supported) ∧
    ∀ s ∈ supported, ∃ q : Measure ScaledHeader, IsProbabilityMeasure q ∧
      (∀ᵐ h ∂q, RegularHeader h) ∧ ∀ a, AlongKeys p c bound s a → FixedLimit p c bound a q

#print axioms not_regular
#print axioms fixedScale_measurable
end CriticalFK.P1192
