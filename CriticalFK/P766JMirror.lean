import CriticalFK.P766JTest

/-! Copy of `P470Mirror` for the path `jumpReadout` (P766).
P470: the path of one view up to the separation, read from the path of the other view. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal BoundedContinuousFunction Classical
namespace CriticalFK.P766.J
open CriticalFK.P470
open S05 S07 S11 S44
open P230 (rawT size posi qT)
open F04 (positiveQuadrant)

/-- The split with the entry `x` on the side `a` and `y` on the other side. -/
def mk2 (a : Bool) (x y : ℝ) : Split := if a then (y, x) else (x, y)
@[simp] theorem mk2_a (a : Bool) (x y : ℝ) : sideValue (mk2 a x y) a = x := by cases a <;> rfl
@[simp] theorem mk2_b (a : Bool) (x y : ℝ) : sideValue (mk2 a x y) (!a) = y := by cases a <;> rfl
theorem split2 (a : Bool) {u v : Split} (h1 : sideValue u a = sideValue v a) (h2 : sideValue u (!a) = sideValue v (!a)) : u = v := by
  cases a
  · exact Prod.ext h1 h2
  · exact Prod.ext h2 h1
theorem side_add2 (u v : Split) (i : Bool) : sideValue (u + v) i = sideValue u i + sideValue v i := by cases i <;> rfl
theorem total2 (a : Bool) (z : Split) : total z = sideValue z a + sideValue z (!a) := by cases a <;> simp [total, sideValue, add_comm]
theorem measurable_mk2 {T : Type*} [MeasurableSpace T] (a : Bool) {f g : T → ℝ} (hf : Measurable f) (hg : Measurable g) : Measurable fun x => mk2 a (f x) (g x) := by
  cases a
  · exact hf.prodMk hg
  · exact hg.prodMk hf

theorem side_pos {z : Split} (h : z ∈ positiveQuadrant) (i : Bool) : 0 < sideValue z i := by cases i; exacts [h.1, h.2]
theorem pos_of_side (a : Bool) {z : Split} (h1 : 0 < sideValue z a) (h2 : 0 < sideValue z (!a)) : z ∈ positiveQuadrant := by
  cases a; exacts [⟨h1, h2⟩, ⟨h2, h1⟩]

/-- The split with the target moved into the side `a`: this side keeps the fraction `1 - r`. -/
def cutT (a : Bool) (r : ℝ) (z : Split) : Split := mk2 a ((1 - r) * sideValue z a) (sideValue z (!a) + r * sideValue z a)

theorem cutT_total (a : Bool) (r : ℝ) (z : Split) : total (cutT a r z) = total z := by
  rw [total2 a, total2 a, cutT, mk2_a, mk2_b]; ring
theorem cutT_pos (a : Bool) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {z : Split} (hz : z ∈ positiveQuadrant) : cutT a r z ∈ positiveQuadrant := by
  have := side_pos hz a
  have := side_pos hz (!a)
  refine pos_of_side a ?_ ?_
  · rw [cutT, mk2_a]; exact mul_pos (by linarith) ‹_›
  · rw [cutT, mk2_b]; positivity

/-- The fraction of the other view. -/
def frO (a : Bool) (r : ℝ) (z : Split) : ℝ := r * sideValue z a / sideValue (cutT a r z) (!a)

/-- **The mirror**: from the path of the view with the split `cutT a r z` to the path of the view with the split `z`, up to the time `e`; constant
afterwards. -/
def mir (a : Bool) (c : ℝ) (e : ℝ≥0) (v : LengthPath) : LengthPath :=
  glueL (P143.trans (mk2 a c (-c)) v) e (constantLengths (mk2 a (c - sideValue (v.val e) (!a)) (sideValue (pre v e) (!a) - c)))

theorem measurable_const_path {T : Type*} [MeasurableSpace T] {f : T → Split} (hf : Measurable f) : Measurable fun x => constantLengths (f x) :=
  measurable_lp fun _ => hf

theorem measurable_glue {T : Type*} [MeasurableSpace T] {v w : T → LengthPath} {e : T → ℝ≥0} (hv : Measurable v) (he : Measurable e) (hw : Measurable w) :
    Measurable fun x => glueL (v x) (e x) (w x) := by
  refine measurable_lp fun t => ?_
  have e1 : (fun x => (glueL (v x) (e x) (w x)).val t) = fun x => if t < e x then (v x).val t else (w x).val (t - e x) := rfl
  rw [e1]
  exact Measurable.ite (measurableSet_lt measurable_const he) (P104.measurable_eval hv measurable_const) (P104.measurable_eval hw (measurable_const.sub he))

theorem measurable_mir (a : Bool) (c : ℝ) {T : Type*} [MeasurableSpace T] {v : T → LengthPath} {e : T → ℝ≥0} (hv : Measurable v) (he : Measurable e) :
    Measurable fun x => mir a c (e x) (v x) := by
  have h1 := P104.measurable_eval hv he
  have h2 := P104.measurable_pre hv he
  refine measurable_glue ((P143.measurable_trans _).comp hv) he (measurable_const_path (measurable_mk2 a ?_ ?_))
  · exact ((measurable_side _).comp h1).const_sub c
  · exact ((measurable_side _).comp h2).sub_const c

/-- Facts at the separation, in the notation of the splits. -/
structure SepAt (a : Bool) (r : ℝ) (z : Split) (V V' : LengthPath) (e : ℝ≥0) : Prop where
  pos : 0 < e
  hit : IsHit a r V e
  hit' : IsHit (!a) (frO a r z) V' e
  agree : Agree e (mir a (r * sideValue z a) e V') V
  val : V.val e ∈ positiveQuadrant
  val' : V'.val e ∈ positiveQuadrant
  /-- the jump of the other view is the disk which remains -/
  jump : |sideValue (S05.jump V' e) (!a)| = total (V.val e)
  jump_lt : ∀ s, 0 < s → s < e → S05.jump V' s = S05.jump V s
  jumpA : sideValue (S05.jump V e) (!a) = 0

theorem Dbl.sep {a : Bool} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z : ℝ × ℝ} {ω : S05.D × Fld dWin} {n n₂ : ℕ} {ch ch₂ : PinchDisk S05.D} {t t₂ : ℝ≥0}
    (hz : z ∈ positiveQuadrant) (Q : Dbl z (cutT a r z) ω n n₂ ch ch₂ t t₂) {e : ℝ≥0} (he : e = base (inp (ratio z) ω).1 (gE (inp (ratio z) ω)) t) :
    armSide ω.1.2 (lab (ratio z) ω.1) (lab (ratio (cutT a r z)) ω.1) = a ∧
      SepAt a r z (Ln (inp (ratio z) ω)) (Ln (inp (ratio (cutT a r z)) ω)) e := by
  set V := Ln (inp (ratio z) ω) with hV
  set V' := Ln (inp (ratio (cutT a r z)) ω) with hV'
  have P := Q.pair
  have s0 : V.val 0 = z := Q.smp.pok.start
  have s0' : V'.val 0 = cutT a r z := Q.smp'.pok.start
  have ht : total (V.val 0) = total (V'.val 0) := by rw [s0, s0', cutT_total]
  have hza := side_pos hz a
  have hzb := side_pos hz (!a)
  have hd : (e : ℝ≥0∞) < duration 2 (inp (ratio z) ω).1 (gE (inp (ratio z) ω)) := he ▸ P.start.1
  -- the side
  have hi : armSide ω.1.2 (lab (ratio z) ω.1) (lab (ratio (cutT a r z)) ω.1) = a := by
    by_contra hc
    have hc' : (!a) = armSide ω.1.2 (lab (ratio z) ω.1) (lab (ratio (cutT a r z)) ω.1) := by
      cases a <;> cases h : armSide ω.1.2 (lab (ratio z) ω.1) (lab (ratio (cutT _ r z)) ω.1) <;> simp_all
    obtain ⟨h0, h1, h2, h3, h4⟩ := P.values ht he hc' rfl
    have p1 := lens_pos P.good' h1 (!!a)
    have p2 := lens_pos P.good hd (!a)
    change sideValue (V.val e) (!a) = sideValue (V.val 0) (!a) - sideValue (V'.val 0) (!a) - sideValue (V'.val e) (!!a) at h3
    have s1 : sideValue (V'.val 0) (!a) = sideValue z (!a) + r * sideValue z a := by rw [s0', cutT, mk2_b]
    rw [s0, s1] at h3
    change 0 < sideValue (V'.val e) (!!a) at p1
    change 0 < sideValue (V.val e) (!a) at p2
    rw [h3] at p2
    have := mul_pos hr0 hza
    linarith
  have hc : r * sideValue z a = sideValue ((len ω.1.1 ω.1.2 (lab (ratio z) ω.1) ω.2).val 0) a - sideValue ((len ω.1.1 ω.1.2 (lab (ratio (cutT a r z)) ω.1) ω.2).val 0) a := by
    change _ = sideValue (V.val 0) a - sideValue (V'.val 0) a
    rw [s0, s0', cutT, mk2_a]; ring
  obtain ⟨h0, h1, h2, h3, h4⟩ := P.values ht he hi.symm hc
  have hb' := side_pos (cutT_pos a hr0 hr1 hz) (!a)
  obtain ⟨k1, k2⟩ := P.isHit ht he hi.symm (r := r) (r' := frO a r z) (by
      rw [← hc]; change r * sideValue (V.val 0) a = _; rw [s0]) (by
      rw [← hc]; change frO a r z * sideValue (V'.val 0) (!a) = _; rw [s0', frO, div_mul_cancel₀ _ hb'.ne'])
  have v1 : V.val e ∈ positiveQuadrant := pos_of_side a (lens_pos P.good hd a) (lens_pos P.good hd (!a))
  have v2 : V'.val e ∈ positiveQuadrant := pos_of_side a (lens_pos P.good' h1 a) (lens_pos P.good' h1 (!a))
  change (∀ s < e, sideValue (V.val s) a = sideValue (V'.val s) a + r * sideValue z a ∧ sideValue (V.val s) (!a) = sideValue (V'.val s) (!a) - r * sideValue z a) at h2
  change sideValue (V.val e) a = r * sideValue z a - sideValue (V'.val e) (!a) at h3
  change sideValue (V.val e) (!a) = sideValue (pre V' e) (!a) - r * sideValue z a at h4
  have hbef : ∀ s < e, V.val s = mk2 a (r * sideValue z a) (-(r * sideValue z a)) + V'.val s := fun s hs => by
    refine split2 a ?_ ?_
    · rw [side_add2, mk2_a, (h2 s hs).1]; ring
    · rw [side_add2, mk2_b, (h2 s hs).2]; ring
  have hpre : ∀ s, 0 < s → s ≤ e → pre V s = mk2 a (r * sideValue z a) (-(r * sideValue z a)) + pre V' s := fun s hs hse => by
    have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
    obtain ⟨l, hl⟩ := V.2.tendsto_nhdsLT s
    obtain ⟨l', hl'⟩ := V'.2.tendsto_nhdsLT s
    have e1 : pre V s = l := by unfold pre; exact leftLim_eq_of_tendsto hl
    have e2 : pre V' s = l' := by unfold pre; exact leftLim_eq_of_tendsto hl'
    rw [e1, e2]
    refine tendsto_nhds_unique hl ((tendsto_const_nhds.add hl').congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with u hu using (hbef u (lt_of_lt_of_le hu hse)).symm
  refine ⟨hi, h0, k1, k2, ?_, v1, v2, ?_, ?_, ?_⟩
  · intro s hs
    unfold mir
    rcases hs.lt_or_eq with k | rfl
    · rw [glueL_lt k]; exact (hbef s k).symm
    · rw [glueL_ge le_rfl]
      refine split2 a ?_ ?_
      · show sideValue (mk2 a _ _) a = _; rw [mk2_a, h3]
      · show sideValue (mk2 a _ _) (!a) = _; rw [mk2_b, h4]
  · have e1 : sideValue (S05.jump V' e) (!a) = sideValue (V'.val e) (!a) - sideValue (pre V' e) (!a) := by unfold S05.jump; cases a <;> rfl
    rw [e1, total2 a, h3, h4, abs_of_nonpos]
    · ring
    · have := side_pos v1 a
      have := side_pos v1 (!a)
      rw [h3] at *; rw [h4] at *; linarith
  · intro s hs hse
    unfold S05.jump
    rw [hpre s hs hse.le, hbef s hse]; abel
  · have e1 : sideValue (S05.jump V e) (!a) = sideValue (V.val e) (!a) - sideValue (pre V e) (!a) := by unfold S05.jump; cases a <;> rfl
    rw [e1, hpre e h0 le_rfl, side_add2, mk2_b, h4]; ring

end CriticalFK.P766.J
