import CriticalFK.P470Stop
import CriticalFK.P104Meas

/-! P470, part 20: calculus of length paths: shifts, concatenation, first passages below a fraction of the start, and their iterates. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P470
open S05

theorem tendsto_add_gt (e t : ℝ≥0) : Tendsto (fun u => e + u) (𝓝[>] t) (𝓝[>] (e + t)) :=
  tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto t).mono_left nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin.mono fun u (hu : t < u) => add_lt_add_right hu e⟩
theorem tendsto_add_lt (e t : ℝ≥0) : Tendsto (fun u => e + u) (𝓝[<] t) (𝓝[<] (e + t)) :=
  tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto t).mono_left nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin.mono fun u (hu : u < t) => add_lt_add_right hu e⟩
theorem tendsto_sub_gt {e t : ℝ≥0} (h : e ≤ t) : Tendsto (fun u => u - e) (𝓝[>] t) (𝓝[>] (t - e)) :=
  tendsto_nhdsWithin_iff.2 ⟨((continuous_id.sub continuous_const).tendsto t).mono_left nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin.mono fun u (hu : t < u) => (tsub_lt_tsub_iff_right h).2 hu⟩

/-- The path from the time `e` on. -/
def shiftL (v : LengthPath) (e : ℝ≥0) : LengthPath :=
  ⟨fun t => v.val (e + t), fun t => (v.2.isRightContinuous (e + t)).tendsto.comp (tendsto_add_gt e t), fun t => by
    obtain ⟨l, hl⟩ := v.2.tendsto_nhdsLT (e + t)
    exact ⟨l, hl.comp (tendsto_add_lt e t)⟩⟩

@[simp] theorem shiftL_val (v : LengthPath) (e t : ℝ≥0) : (shiftL v e).val t = v.val (e + t) := rfl

/-- The path `v` up to the time `e`, then `w`. -/
def glueL (v : LengthPath) (e : ℝ≥0) (w : LengthPath) : LengthPath :=
  ⟨fun t => if t < e then v.val t else w.val (t - e), fun t => by
    rcases lt_or_ge t e with h | h
    · have h1 := v.2.isRightContinuous t
      rw [ContinuousWithinAt] at h1 ⊢
      rw [ite_eq_left h]
      refine h1.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT h] with s hs using (ite_eq_left hs.2).symm
    · have h1 := (w.2.isRightContinuous (t - e)).tendsto.comp (tendsto_sub_gt h)
      rw [ContinuousWithinAt]
      rw [ite_eq_right (not_lt.2 h)]
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs using (ite_eq_right (not_lt.2 (h.trans (le_of_lt hs)))).symm, fun t => by
    rcases le_or_gt t e with h | h
    · obtain ⟨l, hl⟩ := v.2.tendsto_nhdsLT t
      refine ⟨l, hl.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs using (ite_eq_left ((show s < t from hs).trans_le h)).symm
    · obtain ⟨l, hl⟩ := w.2.tendsto_nhdsLT (t - e)
      have h1 : Tendsto (fun u => u - e) (𝓝[<] t) (𝓝[<] (t - e)) :=
        tendsto_nhdsWithin_iff.2 ⟨((continuous_id.sub continuous_const).tendsto t).mono_left nhdsWithin_le_nhds, by
          filter_upwards [Ioo_mem_nhdsLT h] with s hs
          exact (tsub_lt_tsub_iff_right hs.1.le).2 hs.2⟩
      refine ⟨l, (hl.comp h1).congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT h] with s hs using (ite_eq_right (not_lt.2 hs.1.le)).symm⟩

theorem glueL_lt {v w : LengthPath} {e t : ℝ≥0} (h : t < e) : (glueL v e w).val t = v.val t := ite_eq_left h
theorem glueL_ge {v w : LengthPath} {e t : ℝ≥0} (h : e ≤ t) : (glueL v e w).val t = w.val (t - e) := ite_eq_right (not_lt.2 h)
theorem glueL_add {v w : LengthPath} {e t : ℝ≥0} : (glueL v e w).val (e + t) = w.val t := by
  rw [glueL_ge le_self_add, add_tsub_cancel_left]
theorem glue_shift (v : LengthPath) (e : ℝ≥0) : glueL v e (shiftL v e) = v := by
  refine Subtype.ext (funext fun t => ?_)
  rcases lt_or_ge t e with h | h
  · exact glueL_lt h
  · rw [glueL_ge h, shiftL_val, add_tsub_cancel_of_le h]
theorem shift_glue (v : LengthPath) (e : ℝ≥0) (w : LengthPath) : shiftL (glueL v e w) e = w :=
  Subtype.ext (funext fun _ => glueL_add)

theorem measurable_lp {T : Type*} [MeasurableSpace T] {f : T → LengthPath} (h : ∀ t, Measurable fun x => (f x).val t) : Measurable f :=
  Measurable.subtype_mk (Measurable.of_eval h)

theorem measurable_shiftL {T : Type*} [MeasurableSpace T] {v : T → LengthPath} {e : T → ℝ≥0} (hv : Measurable v) (he : Measurable e) :
    Measurable fun x => shiftL (v x) (e x) := by
  refine measurable_lp fun t => ?_
  simp only [shiftL_val]
  exact P104.measurable_eval (z := v) hv (he.add_const t)

theorem measurable_glueL (v : LengthPath) (e : ℝ≥0) : Measurable (glueL v e) := by
  refine measurable_lp fun t => ?_
  rcases lt_or_ge t e with h | h
  · simp only [glueL_lt h]; exact measurable_const
  · simp only [glueL_ge h]; exact P104.measurable_eval measurable_id measurable_const

/-- Two paths agree up to a time. -/
def Agree (t : ℝ≥0) (v w : LengthPath) : Prop := ∀ s ≤ t, v.val s = w.val s

theorem Agree.mono {s t : ℝ≥0} {v w : LengthPath} (h : Agree t v w) (hs : s ≤ t) : Agree s v w := fun r hr => h r (hr.trans hs)
theorem Agree.symm {t : ℝ≥0} {v w : LengthPath} (h : Agree t v w) : Agree t w v := fun r hr => (h r hr).symm
theorem Agree.shift {e t : ℝ≥0} {v w : LengthPath} (h : Agree (e + t) v w) : Agree t (shiftL v e) (shiftL w e) :=
  fun r hr => h _ (by gcongr)

theorem Agree.pre {t s : ℝ≥0} {v w : LengthPath} (h : Agree t v w) (hs : s ≤ t) : S05.pre v s = S05.pre w s := by
  unfold S05.pre
  rcases eq_or_ne s 0 with rfl | h0
  · rw [leftLim_eq_of_eq_bot _ (by simp), leftLim_eq_of_eq_bot _ (by simp)]; exact h 0 hs
  · have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h0⟩
    refine tendsto_nhds_unique (tendsto_leftLim_of_tendsto (v.2.tendsto_nhdsLT s)) ((tendsto_leftLim_of_tendsto (w.2.tendsto_nhdsLT s)).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with r hr using (h r ((le_of_lt hr).trans hs)).symm

theorem Agree.jump {t s : ℝ≥0} {v w : LengthPath} (h : Agree t v w) (hs : s ≤ t) : jump v s = jump w s := by
  unfold S05.jump; rw [h.pre hs, h s hs]

/-! ### First passages -/

/-- `t` is the first time at which the side `a` is below the fraction `r` of its start; the path is below it at this time. -/
def IsHit (a : Bool) (r : ℝ) (v : LengthPath) (t : ℝ≥0) : Prop :=
  sideValue (v.val t) a < r * sideValue (v.val 0) a ∧ ∀ s < t, r * sideValue (v.val 0) a ≤ sideValue (v.val s) a

theorem IsHit.uniq {a : Bool} {r : ℝ} {v : LengthPath} {t t' : ℝ≥0} (h : IsHit a r v t) (h' : IsHit a r v t') : t = t' := by
  rcases lt_trichotomy t t' with k | k | k
  · exact absurd h.1 (not_lt.2 (h'.2 t k))
  · exact k
  · exact absurd h'.1 (not_lt.2 (h.2 t' k))

theorem IsHit.agree {a : Bool} {r : ℝ} {v w : LengthPath} {t : ℝ≥0} (h : IsHit a r v t) (k : Agree t v w) : IsHit a r w t := by
  unfold IsHit
  rw [← k t le_rfl, ← k 0 zero_le]
  exact ⟨h.1, fun s hs => by rw [← k s hs.le]; exact h.2 s hs⟩

def hit (a : Bool) (r : ℝ) (v : LengthPath) : ℝ≥0∞ := if h : ∃ t, IsHit a r v t then (h.choose : ℝ≥0) else ⊤

theorem hit_eq {a : Bool} {r : ℝ} {v : LengthPath} {t : ℝ≥0} : hit a r v = t ↔ IsHit a r v t := by
  unfold hit
  split_ifs with h
  · rw [ENNReal.coe_inj]
    exact ⟨fun e => e ▸ h.choose_spec, fun k => h.choose_spec.uniq k⟩
  · exact ⟨fun e => absurd e ENNReal.top_ne_coe, fun k => absurd ⟨t, k⟩ h⟩

/-- The set of times below the level. -/
def low (a : Bool) (r : ℝ) (v : LengthPath) : Set ℝ≥0 := {t | sideValue (v.val t) a < r * sideValue (v.val 0) a}

theorem measurable_low (a : Bool) (r : ℝ) : Measurable fun v => sInf (low a r v) := by
  have hv : ∀ t, Measurable fun v : LengthPath => sideValue (v.val t) a := fun t =>
    (measurable_side a).comp (P104.measurable_eval measurable_id measurable_const)
  refine measurable_of_Iio fun q => ?_
  have e : (fun v => sInf (low a r v)) ⁻¹' Iio q =
      {v | ∃ n : ℕ, rationalTime n < q ∧ sideValue (v.val (rationalTime n)) a < r * sideValue (v.val 0) a} ∪
        {v | 0 < q ∧ ∀ n : ℕ, r * sideValue (v.val 0) a ≤ sideValue (v.val (rationalTime n)) a} := by
    ext v
    constructor
    · intro (h : sInf (low a r v) < q)
      by_cases hn : (low a r v).Nonempty
      · obtain ⟨t, ht, hq⟩ := (csInf_lt_iff (OrderBot.bddBelow _) hn).1 h
        exact Or.inl ((pass_rat v a _ q).1 ⟨t, hq, ht⟩)
      · refine Or.inr ⟨by rw [not_nonempty_iff_eq_empty.1 hn, NNReal.sInf_empty] at h; exact h, fun n => ?_⟩
        by_contra hc
        exact hn ⟨_, not_le.1 hc⟩
    · rintro (h | ⟨h1, h2⟩)
      · obtain ⟨s, hs, k⟩ := (pass_rat v a _ q).2 h
        exact (csInf_le (OrderBot.bddBelow _) (show s ∈ low a r v from k)).trans_lt hs
      · have : low a r v = ∅ := by
          rw [← not_nonempty_iff_eq_empty]
          rintro ⟨t, ht⟩
          obtain ⟨n, -, hn⟩ := (pass_rat v a _ (t + 1)).1 ⟨t, lt_add_of_pos_right _ one_pos, ht⟩
          exact absurd hn (not_lt.2 (h2 n))
        show sInf _ < q
        rw [this, NNReal.sInf_empty]; exact h1
  rw [e]
  refine MeasurableSet.union ?_ ?_
  · simp only [ofPred_exists]
    refine MeasurableSet.iUnion fun n => ?_
    exact (MeasurableSet.const _).inter (measurableSet_lt (hv _) ((hv 0).const_mul r))
  · refine (MeasurableSet.const _).inter ?_
    change MeasurableSet {v : LengthPath | ∀ n : ℕ, r * sideValue (v.val 0) a ≤ sideValue (v.val (rationalTime n)) a}
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun n => measurableSet_le ((hv 0).const_mul r) (hv _)

theorem hit_low (a : Bool) (r : ℝ) (v : LengthPath) :
    hit a r v = if sInf (low a r v) ∈ low a r v then ((sInf (low a r v) : ℝ≥0) : ℝ≥0∞) else ⊤ := by
  split_ifs with h
  · exact hit_eq.2 ⟨h, fun s hs => not_lt.1 fun hc => absurd hs (not_lt.2 (csInf_le (OrderBot.bddBelow _) hc))⟩
  · unfold hit
    refine dite_eq_right ?_
    rintro ⟨t, h1, h2⟩
    have : sInf (low a r v) = t := le_antisymm (csInf_le (OrderBot.bddBelow _) h1)
      (le_csInf ⟨t, h1⟩ fun s hs => not_lt.1 fun hc => absurd (show _ < _ from hs) (not_lt.2 (h2 s hc)))
    exact h (this ▸ h1)

theorem measurable_hit (a : Bool) (r : ℝ) : Measurable (hit a r) := by
  have h1 := measurable_low a r
  have h2 : MeasurableSet {v | sInf (low a r v) ∈ low a r v} :=
    measurableSet_lt ((measurable_side a).comp (P104.measurable_eval measurable_id h1))
      (((measurable_side a).comp (P104.measurable_eval measurable_id measurable_const)).const_mul r)
  rw [funext (hit_low a r)]
  exact Measurable.ite h2 h1.coe_nnreal_ennreal measurable_const

/-! ### Iterated passages -/

/-- Sides and fractions in `(0,1)`. -/
abbrev Word := List (Bool × {q : ℚ // 0 < q ∧ q < 1})

def wt : Word → LengthPath → ℝ≥0∞
  | [], _ => 0
  | (a, r) :: w, v => hit a (r.1 : ℝ) v + wt w (shiftL v (hit a (r.1 : ℝ) v).toNNReal)

theorem wt_succ (a : Bool) (r : {q : ℚ // 0 < q ∧ q < 1}) (w : Word) (v : LengthPath) :
    wt ((a, r) :: w) v = hit a (r.1 : ℝ) v + wt w (shiftL v (hit a (r.1 : ℝ) v).toNNReal) := rfl

theorem measurable_wt : ∀ w, Measurable (wt w)
  | [] => measurable_const
  | (a, r) :: w => (measurable_hit a _).add ((measurable_wt w).comp (measurable_shiftL measurable_id (measurable_hit a _).ennreal_toNNReal))

theorem wt_cons {a : Bool} {r : {q : ℚ // 0 < q ∧ q < 1}} {w : Word} {v : LengthPath} {t : ℝ≥0} :
    wt ((a, r) :: w) v = t ↔ ∃ e s : ℝ≥0, IsHit a (r.1 : ℝ) v e ∧ wt w (shiftL v e) = s ∧ e + s = t := by
  rw [wt_succ]
  constructor
  · intro h
    have h1 : hit a (r.1 : ℝ) v ≠ ⊤ := fun hc => by rw [hc, top_add] at h; exact ENNReal.top_ne_coe h
    have h2 : wt w (shiftL v (hit a (r.1 : ℝ) v).toNNReal) ≠ ⊤ := fun hc => by rw [hc, add_top] at h; exact ENNReal.top_ne_coe h
    refine ⟨_, _, hit_eq.1 (ENNReal.coe_toNNReal h1).symm, (ENNReal.coe_toNNReal h2).symm, ?_⟩
    rw [← ENNReal.coe_inj, ENNReal.coe_add, ENNReal.coe_toNNReal h1, ENNReal.coe_toNNReal h2, h]
  · rintro ⟨e, s, h1, h2, rfl⟩
    rw [hit_eq.2 h1, ENNReal.toNNReal_coe, h2, ENNReal.coe_add]

/-- **The iterates are seen by the closed past.** -/
theorem wt_closed : ∀ (w : Word) {v v' : LengthPath} {t : ℝ≥0}, wt w v = t → Agree t v v' → wt w v' = t
  | [], _, _, _, h, _ => h
  | (_, _) :: w, v, v', t, h, k => by
    obtain ⟨e, s, h1, h2, rfl⟩ := wt_cons.1 h
    exact wt_cons.2 ⟨e, s, h1.agree (k.mono le_self_add), wt_closed w h2 k.shift, rfl⟩

end CriticalFK.P470
