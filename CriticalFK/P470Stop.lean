import CriticalFK.S44StatementsNest
import CriticalFK.P105Excursion

/-! P470, part 1: `passBefore` is a stopping time of the lengths (first clause of `S44.Q14_pass`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P470
open S05 S44

theorem continuous_side (i : Bool) : Continuous fun z : Split => sideValue z i := by
  cases i
  · exact continuous_fst
  · exact continuous_snd
theorem measurable_side (i : Bool) : Measurable fun z : Split => sideValue z i := (continuous_side i).measurable

/-- The value at a time is in the past of every later time. -/
theorem val_past {s v : ℝ≥0} (h : s ≤ v) : Measurable[lengthPast v] fun e : E => e.lengths.val s := by
  have h1 := (measurable_pi_apply (X := fun _ : ℝ≥0 => Split) s).comp (comap_measurable fun e : E => stoppedPath e.lengths v)
  have e : (fun e : E => e.lengths.val s) = (fun b : ℝ≥0 → Split => b s) ∘ fun e : E => stoppedPath e.lengths v := by
    funext e; simp [stoppedPath, min_eq_left h]
  rw [e]; exact h1

/-- A side is right continuous. -/
theorem side_right (z : LengthPath) (a : Bool) (s : ℝ≥0) :
    Tendsto (fun t => sideValue (z.val t) a) (𝓝[>] s) (𝓝 (sideValue (z.val s) a)) :=
  ((continuous_side a).tendsto _).comp (z.property.1 s)

/-- A passage before `r` is seen at a rational time. -/
theorem pass_rat (z : LengthPath) (a : Bool) (u : ℝ) (r : ℝ≥0) :
    (∃ s < r, sideValue (z.val s) a < u) ↔ ∃ n : ℕ, rationalTime n < r ∧ sideValue (z.val (rationalTime n)) a < u := by
  refine ⟨fun ⟨s, hs, h⟩ => ?_, fun ⟨q, h1, h2⟩ => ⟨_, h1, h2⟩⟩
  have h1 := ((side_right z a s).eventually (gt_mem_nhds h)).and (Ioo_mem_nhdsGT hs)
  obtain ⟨w, hw, hw'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hs).1 h1
  obtain ⟨q, hq⟩ := P105.rational_dense.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hw)
  exact ⟨q, (hw' hq).2.2, (hw' hq).1⟩

theorem past_pass (a : Bool) (u : ℝ) {r v : ℝ≥0} (h : r ≤ v) :
    MeasurableSet[lengthPast v] {e : E | ∃ s < r, sideValue (e.lengths.val s) a < u} := by
  have e : {e : E | ∃ s < r, sideValue (e.lengths.val s) a < u} =
      ⋃ n : ℕ, ⋃ (_ : rationalTime n < r), {e : E | sideValue (e.lengths.val (rationalTime n)) a < u} := by
    ext e
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    exact pass_rat _ a u r
  rw [e]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun hn => ?_
  exact ((measurable_side a).comp (val_past (hn.le.trans h))) measurableSet_Iio

/-- **`passBefore` is a stopping time.** -/
theorem pass_stop (a : Bool) (u : ℝ) (T : ℝ≥0) : IsLengthStop (passBefore a u T) := by
  intro t
  rcases le_or_gt T t with hT | hT
  · have : {e : E | passBefore a u T e ≤ t} = univ :=
      eq_univ_of_forall fun e => by
        show sInf ({t | sideValue (e.lengths.val t) a < u} ∪ Ici T) ≤ t
        have h1 : sInf ({t | sideValue (e.lengths.val t) a < u} ∪ Ici T) ≤ T :=
          csInf_le (OrderBot.bddBelow _) (Or.inr (mem_Ici.2 le_rfl))
        exact h1.trans hT
    rw [this]; exact MeasurableSet.univ
  refine MeasurableSpace.measurableSet_iInf.2 fun ⟨v, hv⟩ => ?_
  have hm : t < min v T := lt_min hv hT
  obtain ⟨r, hr1, hr2, hr3⟩ := exists_seq_strictAnti_tendsto' hm
  have e : {e : E | passBefore a u T e ≤ t} = ⋂ n, {e : E | ∃ s < r n, sideValue (e.lengths.val s) a < u} := by
    ext e
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · intro h n
      obtain ⟨s, hs, hsr⟩ := exists_lt_of_csInf_lt (s := {t | sideValue (e.lengths.val t) a < u} ∪ Ici T) ⟨T, Or.inr (mem_Ici.2 le_rfl)⟩
        (lt_of_le_of_lt h (hr2 n).1)
      rcases hs with hs | hs
      · exact ⟨s, hsr, hs⟩
      · exact absurd (hsr.trans ((hr2 n).2.trans_le (min_le_right _ _))) (not_lt.2 hs)
    · intro h
      refine ge_of_tendsto' hr3 fun n => ?_
      obtain ⟨s, hs, hs'⟩ := h n
      have h1 : sInf ({t | sideValue (e.lengths.val t) a < u} ∪ Ici T) ≤ s :=
        csInf_le (OrderBot.bddBelow _) (Or.inl hs')
      exact h1.trans hs.le
  rw [e]
  exact MeasurableSet.iInter fun n => past_pass a u ((hr2 n).2.le.trans (min_le_left _ _))

end CriticalFK.P470
