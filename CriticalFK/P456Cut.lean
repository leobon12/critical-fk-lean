import CriticalFK.P456Enum
import CriticalFK.P456Laws

/-! # P456. One excursion of a path above its running infimum: the parts before, inside and after -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open P143 (shift back leftNeBot shift_val)

/-- The paths agree on `[0,s)` up to the constant `c`. -/
def Ag (s : ℝ≥0) (c : ℝ) (x y : SP) : Prop := ∀ r < s, x.val r = y.val r + c

variable {s d g g' r : ℝ≥0} {c : ℝ} {x y w : SP}

lemma Ag.symm (h : Ag s c x y) : Ag s (-c) y x := fun r hr => by rw [h r hr]; ring
lemma Ag.mono (h : Ag s c x y) (hd : d ≤ s) : Ag d c x y := fun r hr => h r (hr.trans_le hd)

lemma Ag.left (h : Ag s c x y) (h0 : 0 < r) (hr : r ≤ s) : Function.leftLim x.val r = Function.leftLim y.val r + c := by
  have := leftNeBot h0
  refine tendsto_nhds_unique (x.2.tendsto_nhdsLT_leftLim r) (((y.2.tendsto_nhdsLT_leftLim r).add_const c).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with u hu using (h u (lt_of_lt_of_le hu hr)).symm

lemma Ag.mn (h : Ag s c x y) (hs : 0 < s) : mn s x = mn s y + c := by
  refine le_antisymm ?_ ?_
  · have : P456.mn s x - c ≤ P456.mn s y := (le_mn_iff hs).2 fun r hr => by
      have := mn_le hr x; rw [h r hr] at this; linarith
    linarith
  · exact (le_mn_iff hs).2 fun r hr => by rw [h r hr]; linarith [mn_le hr y]

lemma Ag.at (h : Ag s c x y) (ha : At s y g) : At s x g where
  pos := ha.pos
  lt := ha.lt
  val := by rw [h g ha.lt, ha.val, h.mn (ha.pos.trans ha.lt)]
  left := by rw [h.left ha.pos ha.lt.le, ha.left, h.mn (ha.pos.trans ha.lt)]
  gt r hr hne := by rw [h r hr, h.mn (ha.pos.trans ha.lt)]; linarith [ha.gt r hr hne]
  gtl r h0 hr hne := by rw [h.left h0 hr, h.mn (ha.pos.trans ha.lt)]; linarith [ha.gtl r h0 hr hne]

lemma cut_congr {c' : ℝ} (h : Ag g (c' - c) x y) : cut g c' x = cut g c y := by
  refine Subtype.ext (funext fun t => ?_)
  change (if t < g then x.val t - c' else 0) = if t < g then y.val t - c else 0
  split_ifs with ht
  · rw [h t ht]; ring
  · rfl

lemma Ag.pre (h : Ag s c x y) (ha : At s y g) : pre s x = pre s y := by
  have hs := ha.pos.trans ha.lt
  unfold P456.pre
  rw [(h.at ha).gm_eq, ha.gm_eq, h.mn hs, h 0 hs, add_sub_add_right_eq_sub, cut_congr (c := P456.mn s y) ((h.mono ha.lt.le).mono le_rfl |> fun h => by
    rwa [add_sub_cancel_left])]

lemma At.pre_eq (h : At s w g) : pre s w = ((w.val 0 - mn s w, (g : ℝ)), cut g (mn s w) w) := by
  unfold pre; rw [h.gm_eq]

/-- The minimum on a shorter interval. -/
lemma At.shorter (h : At s y g) (h1 : g < r) (h2 : r ≤ s) : At r y g := by
  have e := h.mn_eq h1 h2
  exact ⟨h.pos, h1, e ▸ h.val, e ▸ h.left, fun u hu hne => e ▸ h.gt u (hu.trans_le h2) hne, fun u h0 hu hne => e ▸ h.gtl u h0 (hu.trans h2) hne⟩

lemma At.pre_shorter (h : At s y g) (h1 : g < r) (h2 : r ≤ s) : pre r y = pre s y := by
  rw [(h.shorter h1 h2).pre_eq, h.pre_eq, h.mn_eq h1 h2]

lemma At.unique (h : At s x g) (h' : At s x g') : g = g' := h.gm_eq.symm.trans h'.gm_eq

/-! ## Shifts -/

lemma shift_left (h0 : 0 < r) : Function.leftLim (shift d w).val r = Function.leftLim w.val (d + r) - w.val d := by
  have := leftNeBot h0
  refine tendsto_nhds_unique ((shift d w).2.tendsto_nhdsLT_leftLim r) (((w.2.tendsto_nhdsLT_leftLim (d + r)).comp ?_).sub_const _)
  exact tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto r).mono_left nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin.mono fun u hu => (add_lt_add_iff_left d).2 hu⟩

lemma At.shift_mn (h : At s w g) (hd : d < g) : mn (s - d) (shift d w) = mn s w - w.val d := by
  have hds := hd.trans h.lt
  refine le_antisymm ?_ ((le_mn_iff (tsub_pos_of_lt hds)).2 fun r hr => ?_)
  · have := mn_le (tsub_lt_tsub_right_of_le hd.le h.lt) (shift d w)
    rwa [shift_val, add_tsub_cancel_of_le hd.le, h.val] at this
  · rw [shift_val]; linarith [mn_le (lt_tsub_iff_left.1 hr) w]

lemma At.shift (h : At s w g) (hd : d < g) : At (s - d) (shift d w) (g - d) := by
  have hds := hd.trans h.lt
  have e := h.shift_mn hd
  refine ⟨tsub_pos_of_lt hd, tsub_lt_tsub_right_of_le hd.le h.lt, ?_, ?_, fun r hr hne => ?_, fun r h0 hr hne => ?_⟩
  · rw [e, shift_val, add_tsub_cancel_of_le hd.le, h.val]
  · rw [e, shift_left (tsub_pos_of_lt hd), add_tsub_cancel_of_le hd.le, h.left]
  · rw [e, shift_val]
    exact sub_lt_sub_right (h.gt _ (lt_tsub_iff_left.1 hr) fun h' => hne (by rw [← h', add_tsub_cancel_left])) _
  · rw [e, shift_left h0]
    refine sub_lt_sub_right (h.gtl _ (h0.trans_le le_add_self) ?_ fun h' => hne (by rw [← h', add_tsub_cancel_left])) _
    have := add_le_add_right hr d
    rwa [add_tsub_cancel_of_le hds.le] at this

/-! ## Reversal -/

lemma back_lt (h : r < s) : (back s w).val r = Function.leftLim w.val (s - r) - w.val s := by rw [back_val_all, ite_eq_left h]

/-- The reversed path has its minimum at the reversed time. -/
lemma At.back (h : At s w g) (h' : At s (back s w) g') : g' = s - g ∧ mn s (back s w) = mn s w - w.val s := by
  have hs := h.pos.trans h.lt
  have hlt : s - g < s := tsub_lt_self hs h.pos
  have e : mn s (P143.back s w) = mn s w - w.val s := by
    refine le_antisymm ?_ ((le_mn_iff hs).2 fun r hr => ?_)
    · have := mn_le hlt (P143.back s w)
      rwa [back_lt hlt, tsub_tsub_cancel_of_le h.lt.le, h.left] at this
    · rw [back_lt hr]; linarith [mn_le_left (tsub_pos_of_lt hr) tsub_le_self w]
  refine ⟨?_, e⟩
  by_contra hne
  have := h'.gt _ hlt (Ne.symm hne)
  rw [back_lt hlt, tsub_tsub_cancel_of_le h.lt.le, h.left, e] at this
  exact lt_irrefl _ this

/-- Reversal only sees the path before `s`, up to a constant. -/
lemma Ag.back (h : Ag s c x y) : Ag s (c + y.val s - x.val s) (back s x) (back s y) := fun r hr => by
  rw [back_lt hr, back_lt hr, h.left (tsub_pos_of_lt hr) tsub_le_self]; ring

lemma back_shift (hd : d ≤ s) : Ag (s - d) 0 (back s w) (P143.back (s - d) (shift d w)) := fun r hr => by
  have h1 : r < s := hr.trans_le tsub_le_self
  rw [back_lt h1, back_lt hr, shift_left (tsub_pos_of_lt hr), shift_val, add_tsub_cancel_of_le hd, ← add_tsub_assoc_of_le hr.le,
    add_tsub_cancel_of_le hd]
  ring

/-- The part after the minimum does not see what is before `d`. -/
lemma At.pre_back (h : At s w g) (h' : At s (P143.back s w) g') (hd : d < g) :
    pre s (P143.back s w) = pre (s - d) (P143.back (s - d) (P143.shift d w)) := by
  have hds := (hd.trans h.lt).le
  have h1 : g' < s - d := by rw [(h.back h').1]; exact tsub_lt_tsub_left_of_le h.lt.le hd
  have h2 := h'.shorter h1 tsub_le_self
  rw [← h'.pre_shorter h1 tsub_le_self]
  exact (((back_shift hds).symm).pre h2).symm

/-! ## The parts of a piece -/

/-- Before the excursion which ends at `d`. -/
def bef (d : ℝ≥0) (e : E) : E := pre d e.2
/-- The excursion: the size of the jump below the infimum, the path of the excursion read backwards. -/
def exc (d : ℝ≥0) (x : SP) : ℝ × E := (mn d x - x.val d, pre d (back d x))
def sh (d : ℝ≥0) (x : SP) : SP := ⟨fun t => x.val (d + t), by
  have h := (shift d x).2.add (⟨fun _ => continuousWithinAt_const, fun _ => ⟨x.val d, tendsto_const_nhds⟩⟩ : IsCadlag fun _ : ℝ≥0 => x.val d)
  refine (congrArg _root_.IsCadlag (funext fun t => ?_)).mp h
  simp⟩
/-- After the excursion. -/
def aft (d : ℝ≥0) (e : E) : E := ((e.2.val d, e.1.2 - d), sh d e.2)

lemma Ag.D (h : Ag s c x y) (hd : d < s) : d ∈ D x ↔ d ∈ D y := by
  unfold P456.D
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨h0, ?_⟩
    rw [h d hd, (h.mono hd.le).mn h0] at h1; linarith
  · rintro ⟨h0, h1⟩
    refine ⟨h0, ?_⟩
    rw [h d hd, (h.mono hd.le).mn h0]; linarith

lemma Ag.exc (h : Ag s c x y) (hd : d < s) (hb : At d (P143.back d y) g) : exc d x = exc d y := by
  have h0 := hb.pos.trans hb.lt
  unfold P456.exc
  rw [((h.mono hd.le).back).pre hb, h d hd, (h.mono hd.le).mn h0]
  congr 1; ring

lemma At.D_lt (h : At s w g) (hd : d ∈ D w) : d < s ↔ d < g := by
  refine ⟨fun hs => ?_, fun hg => hg.trans h.lt⟩
  by_contra hc
  rcases eq_or_lt_of_le (not_lt.1 hc) with e | hlt
  · have h1 := mn_le_left hd.1 le_rfl w
    have h2 := hd.2
    rw [← e, h.left] at h1
    rw [← e, h.val] at h2
    linarith
  · have h1 := mn_le hlt w
    rw [h.val] at h1
    linarith [hd.2, mn_le hs w]

lemma cut_ag (g : ℝ≥0) (c : ℝ) (x : SP) : Ag g (-c) (cut g c x) x := fun r hr => by
  change (if r < g then x.val r - c else 0) = _
  rw [ite_eq_left hr]; ring

lemma cut_ge (g : ℝ≥0) (c : ℝ) (x : SP) (hr : g ≤ r) : (cut g c x).val r = 0 := ite_eq_right (not_lt.2 hr)

/-- The excursions of the piece `pre s w` are those of `w` before `s`. -/
lemma At.D_pre (h : At s w g) : d ∈ D (pre s w).2 ↔ d ∈ D w ∧ d < s := by
  rw [h.pre_eq]
  have ha := cut_ag g (mn s w) w
  constructor
  · intro hd
    have hlt : d < g := by
      by_contra hc
      push Not at hc
      have h1 := hd.2
      rw [cut_ge _ _ _ hc] at h1
      have h2 : (0 : ℝ) < Function.leftLim (cut g (mn s w) w).val g := h1.trans_le (mn_le_left h.pos hc _)
      rw [ha.left h.pos le_rfl, h.left] at h2
      linarith
    exact ⟨(ha.D hlt).1 hd, hlt.trans h.lt⟩
  · rintro ⟨h1, h2⟩
    exact (ha.D ((h.D_lt h1).1 h2)).2 h1

lemma At.parts (h : At s w g) (hd : d < g) {g1 g2 : ℝ≥0} (h1 : At d w g1) (h2 : At d (P143.back d w) g2) :
    bef d (pre s w) = pre d w ∧ exc d (pre s w).2 = exc d w ∧ aft d (pre s w) = pre (s - d) (P143.shift d w) := by
  rw [h.pre_eq]
  have ha := cut_ag g (mn s w) w
  refine ⟨(ha.mono hd.le).pre h1, ha.exc hd h2, ?_⟩
  rw [(h.shift hd).pre_eq, h.shift_mn hd]
  refine Prod.ext (Prod.ext ?_ ?_) (Subtype.ext (funext fun t => ?_))
  · change (cut g (mn s w) w).val d = (P143.shift d w).val 0 - (mn s w - w.val d)
    rw [ha d hd, shift_val, add_zero]; ring
  · change (g : ℝ) - d = ((g - d : ℝ≥0) : ℝ)
    rw [NNReal.coe_sub hd.le]
  · change (if d + t < g then w.val (d + t) - mn s w else 0) = if t < g - d then (P143.shift d w).val t - (mn s w - w.val d) else 0
    simp only [lt_tsub_iff_left, shift_val]
    split_ifs <;> ring

lemma At.ad (h : At s w g) (hw : AD w) : AD (pre s w).2 := fun d hd => by
  obtain ⟨h1, h2⟩ := h.D_pre.1 hd
  obtain ⟨g', hg'⟩ := hw d h1
  refine ⟨g', ?_⟩
  rw [h.pre_eq]
  exact ((cut_ag g (mn s w) w).mono ((h.D_lt h1).1 h2).le).at hg'

/-! ## Measurability -/

lemma meas_bef {X : Type*} [MeasurableSpace X] {t : X → ℝ≥0} {e : X → E} (ht : Measurable t) (he : Measurable e) :
    Measurable fun a => bef (t a) (e a) := meas_pre' ht (measurable_snd.comp he)
lemma meas_exc {X : Type*} [MeasurableSpace X] {t : X → ℝ≥0} {x : X → SP} (ht : Measurable t) (hx : Measurable x) :
    Measurable fun a => exc (t a) (x a) := ((meas_mn' ht hx).sub (meas_val' ht hx)).prodMk (meas_pre' ht (meas_back' ht hx))
lemma meas_sh {X : Type*} [MeasurableSpace X] {t : X → ℝ≥0} {x : X → SP} (ht : Measurable t) (hx : Measurable x) :
    Measurable fun a => sh (t a) (x a) := meas_path fun u => meas_val' (t := fun a => t a + u) (ht.add_const u) hx
lemma meas_shift' {X : Type*} [MeasurableSpace X] {t : X → ℝ≥0} {x : X → SP} (ht : Measurable t) (hx : Measurable x) :
    Measurable fun a => P143.shift (t a) (x a) := meas_path fun u => (meas_val' (t := fun a => t a + u) (ht.add_const u) hx).sub (meas_val' ht hx)
lemma meas_aft {X : Type*} [MeasurableSpace X] {t : X → ℝ≥0} {e : X → E} (ht : Measurable t) (he : Measurable e) :
    Measurable fun a => aft (t a) (e a) :=
  ((meas_val' ht (measurable_snd.comp he)).prodMk ((measurable_snd.comp (measurable_fst.comp he)).sub ht.coe_nnreal_real)).prodMk
    (meas_sh ht (measurable_snd.comp he))

end CriticalFK.P456
