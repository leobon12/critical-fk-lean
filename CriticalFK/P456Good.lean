import CriticalFK.P456Fill
import CriticalFK.P456PalmB

/-! # P456. Good pieces: a measurable set of full measure -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open S42 (IsCauchySide)
open P143 (shift back shift_val leftNeBot)

variable {μ : Measure SP} {s g t d : ℝ≥0} {w x : SP}

/-- `At` with countably many conditions. -/
structure AtC (d : ℝ≥0) (x : SP) : Prop where
  pos : 0 < gm d x
  lt : gm d x < d
  val : x.val (gm d x) = mn d x
  left : Function.leftLim x.val (gm d x) = mn d x
  bf : ∀ n, 0 < dq n → dq n < gm d x → mn d x < mn (dq n) x
  af : ∀ n, gm d x < dq n → dq n < d → mn d x < mn (d - dq n) (sh (dq n) x)

lemma sh_val (d t : ℝ≥0) (x : SP) : (sh d x).val t = x.val (d + t) := rfl

lemma sh_left {r : ℝ≥0} (h0 : 0 < r) : Function.leftLim (sh d x).val r = Function.leftLim x.val (d + r) := by
  have h : Ag (r + 1) (x.val d) (sh d x) (shift d x) := fun u _ => by rw [shift_val, sh_val]; ring
  rw [h.left h0 (le_add_of_nonneg_right zero_le), shift_left h0]; ring

lemma AtC.at (h : AtC d x) : At d x (gm d x) := by
  refine ⟨h.pos, h.lt, h.val, h.left, fun r hr hne => ?_, fun r h0 hr hne => ?_⟩
  · rcases lt_or_gt_of_ne hne with hl | hl
    · obtain ⟨n, hn⟩ := exists_dq hl
      exact (h.bf n (zero_le.trans_lt hn.1) hn.2).trans_le (mn_le hn.1 x)
    · obtain ⟨n, hn⟩ := exists_dq hl
      have := mn_le (tsub_lt_tsub_right_of_le hn.2.le hr) (sh (dq n) x)
      rw [sh_val, add_tsub_cancel_of_le hn.2.le] at this
      exact (h.af n hn.1 (hn.2.trans hr)).trans_le this
  · rcases lt_or_gt_of_ne hne with hl | hl
    · obtain ⟨n, hn⟩ := exists_dq hl
      exact (h.bf n (zero_le.trans_lt hn.1) hn.2).trans_le (mn_le_left h0 hn.1.le x)
    · obtain ⟨n, hn⟩ := exists_dq hl
      have := mn_le_left (tsub_pos_of_lt hn.2) (tsub_le_tsub_right hr (dq n)) (sh (dq n) x)
      rw [sh_left (tsub_pos_of_lt hn.2), add_tsub_cancel_of_le hn.2.le] at this
      exact (h.af n hn.1 (hn.2.trans_le hr)).trans_le this

lemma At.atC (h : At d x g) : AtC d x := by
  have e := h.gm_eq
  refine ⟨e ▸ h.pos, e ▸ h.lt, e ▸ h.val, e ▸ h.left, fun n h0 hn => ?_, fun n hn hnd => ?_⟩
  · rw [e] at hn
    obtain ⟨u, hu, hu'⟩ := attained h0 x
    have h1 := (hu.trans_lt hn)
    rcases hu' with ⟨_, h3⟩ | ⟨h2, h3⟩
    · rw [← h3]; exact h.gt u (h1.trans h.lt) h1.ne
    · rw [← h3]; exact h.gtl u h2 (h1.trans h.lt).le h1.ne
  · rw [e] at hn
    obtain ⟨u, hu, hu'⟩ := attained (tsub_pos_of_lt hnd) (sh (dq n) x)
    rcases hu' with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [← h3, sh_val]; exact h.gt _ (lt_tsub_iff_left.1 h2) (hn.trans_le le_self_add).ne'
    · rw [← h3, sh_left h2]
      refine h.gtl _ (h2.trans_le le_add_self) ?_ (hn.trans_le le_self_add).ne'
      have := add_le_add_right hu (dq n)
      rwa [add_tsub_cancel_of_le hnd.le] at this

lemma measSet_AtC {X : Type*} [MeasurableSpace X] {t : X → ℝ≥0} {x : X → SP} (ht : Measurable t) (hx : Measurable x) :
    MeasurableSet {a | AtC (t a) (x a)} := by
  have hg := meas_gm' ht hx
  have hm := meas_mn' ht hx
  have e : {a | AtC (t a) (x a)} = {a | 0 < gm (t a) (x a)} ∩ {a | gm (t a) (x a) < t a} ∩ {a | (x a).val (gm (t a) (x a)) = mn (t a) (x a)} ∩
      {a | Function.leftLim (x a).val (gm (t a) (x a)) = mn (t a) (x a)} ∩
      (⋂ n, ({a | 0 < dq n ∧ dq n < gm (t a) (x a)}ᶜ ∪ {a | mn (t a) (x a) < mn (dq n) (x a)})) ∩
      ⋂ n, ({a | gm (t a) (x a) < dq n ∧ dq n < t a}ᶜ ∪ {a | mn (t a) (x a) < mn (t a - dq n) (sh (dq n) (x a))}) := by
    ext a
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
    constructor
    · intro h
      exact ⟨⟨⟨⟨⟨h.pos, h.lt⟩, h.val⟩, h.left⟩, fun n => or_iff_not_imp_left.2 fun h1 => h.bf n (not_not.1 h1).1 (not_not.1 h1).2⟩,
        fun n => or_iff_not_imp_left.2 fun h1 => h.af n (not_not.1 h1).1 (not_not.1 h1).2⟩
    · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      exact ⟨h1, h2, h3, h4, fun n a1 a2 => (h5 n).resolve_left (not_not.2 ⟨a1, a2⟩), fun n a1 a2 => (h6 n).resolve_left (not_not.2 ⟨a1, a2⟩)⟩
  rw [e]
  have c0 : ∀ n, MeasurableSet {a | dq n < gm (t a) (x a)} := fun n => measurableSet_lt measurable_const hg
  have c0' : ∀ n, MeasurableSet {a | gm (t a) (x a) < dq n} := fun n => measurableSet_lt hg measurable_const
  have c0'' : ∀ n, MeasurableSet {a | dq n < t a} := fun n => measurableSet_lt measurable_const ht
  have c1 : ∀ n, MeasurableSet {a | 0 < dq n ∧ dq n < gm (t a) (x a)} := fun n => (MeasurableSet.const _).inter (c0 n)
  have c2 : ∀ n, MeasurableSet {a | gm (t a) (x a) < dq n ∧ dq n < t a} := fun n => (c0' n).inter (c0'' n)
  refine ((((((measurableSet_lt measurable_const hg).inter (measurableSet_lt hg ht)).inter (measurableSet_eq_fun (meas_val' hg hx) hm)).inter
    (measurableSet_eq_fun (meas_left' hg hx) hm)).inter (.iInter fun n => ((c1 n).compl.union (measurableSet_lt hm (meas_mn' measurable_const hx))))).inter
    (.iInter fun n => ((c2 n).compl.union (measurableSet_lt hm (meas_mn' (ht.sub_const _) (meas_sh measurable_const hx))))))

/-- Sums over the listed excursions. -/
def lsum (F : ℝ≥0 → SP → ℝ≥0∞) (x : SP) : ℝ≥0∞ := ∑' n, (en x n).elim 0 fun d => F d x
lemma meas_lsum {F : ℝ≥0 → SP → ℝ≥0∞} (hF : Measurable fun p : ℝ≥0 × SP => F p.1 p.2) : Measurable (lsum F) := by
  unfold lsum
  exact .tsum fun n => measurable_elim (measurable_pi_iff.1 meas_en n) measurable_const (hF.comp measurable_swap)

def Fl (d : ℝ≥0) (x : SP) : ℝ≥0∞ := ENNReal.ofReal (mn d x - x.val d)
def Ft (d : ℝ≥0) (x : SP) : ℝ≥0∞ := ((d - gm d x : ℝ≥0) : ℝ≥0∞)
lemma meas_Fl : Measurable fun p : ℝ≥0 × SP => Fl p.1 p.2 :=
  ((meas_mn' measurable_fst measurable_snd).sub (meas_val' measurable_fst measurable_snd)).ennreal_ofReal
lemma meas_Ft : Measurable fun p : ℝ≥0 × SP => Ft p.1 p.2 :=
  (measurable_fst.sub (meas_gm' measurable_fst measurable_snd)).coe_nnreal_ennreal

/-- **Good pieces.** -/
structure GE (e : E) : Prop where
  a0 : e.2.val 0 = e.1.1
  pa : 0 < e.1.1
  pT : 0 < e.1.2
  posq : ∀ n, 0 < dq n → (dq n : ℝ) < e.1.2 → 0 < mn (dq n) e.2
  zeroq : ∀ n, e.1.2 ≤ dq n → e.2.val (dq n) = 0
  lim : Function.leftLim e.2.val e.1.2.toNNReal = 0
  list : ∀ n, (en e.2 n).elim True fun d => AtC d e.2
  hsum : lsum Fl e.2 = ENNReal.ofReal e.1.1
  tsum : lsum Ft e.2 = ENNReal.ofReal e.1.2

lemma measSet_GE : MeasurableSet {e : E | GE e} := by
  have m0 : Measurable fun e : E => e.2 := measurable_snd
  have ma : Measurable fun e : E => e.1.1 := by fun_prop
  have mT : Measurable fun e : E => e.1.2 := by fun_prop
  have hl : ∀ n, MeasurableSet {e : E | (en e.2 n).elim True fun d => AtC d e.2} := by
    intro n
    have h1 : Measurable fun e : E => (en e.2 n).elim (1 : ℝ≥0∞) fun d => if AtC d e.2 then 1 else 0 :=
      measurable_elim ((measurable_pi_iff.1 meas_en n).comp measurable_snd) measurable_const
        (.ite (measSet_AtC measurable_snd (measurable_snd.comp measurable_fst)) measurable_const measurable_const)
    have e : {e : E | (en e.2 n).elim True fun d => AtC d e.2} =
        (fun e : E => (en e.2 n).elim (1 : ℝ≥0∞) fun d => if AtC d e.2 then 1 else 0) ⁻¹' {1} := by
      ext e
      simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff]
      cases en e.2 n with
      | none => change True ↔ (1 : ℝ≥0∞) = 1; simp
      | some d => change AtC d e.2 ↔ (if AtC d e.2 then (1 : ℝ≥0∞) else 0) = 1; by_cases h : AtC d e.2 <;> simp [h]
    rw [e]; exact h1 (measurableSet_singleton _)
  have e : {e : E | GE e} = {e | e.2.val 0 = e.1.1} ∩ {e | 0 < e.1.1} ∩ {e | 0 < e.1.2} ∩
      (⋂ n, ({e : E | 0 < dq n ∧ (dq n : ℝ) < e.1.2}ᶜ ∪ {e | 0 < mn (dq n) e.2})) ∩ (⋂ n, ({e : E | e.1.2 ≤ dq n}ᶜ ∪ {e | e.2.val (dq n) = 0})) ∩
      {e | Function.leftLim e.2.val e.1.2.toNNReal = 0} ∩ (⋂ n, {e : E | (en e.2 n).elim True fun d => AtC d e.2}) ∩
      {e | lsum Fl e.2 = ENNReal.ofReal e.1.1} ∩ {e | lsum Ft e.2 = ENNReal.ofReal e.1.2} := by
    ext e
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
    constructor
    · intro h
      exact ⟨⟨⟨⟨⟨⟨⟨⟨h.a0, h.pa⟩, h.pT⟩, fun n => or_iff_not_imp_left.2 fun h1 => h.posq n (not_not.1 h1).1 (not_not.1 h1).2⟩,
        fun n => or_iff_not_imp_left.2 fun h1 => h.zeroq n (not_not.1 h1)⟩, h.lim⟩, h.list⟩, h.hsum⟩, h.tsum⟩
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
      exact ⟨h1, h2, h3, fun n a1 a2 => (h4 n).resolve_left (not_not.2 ⟨a1, a2⟩), fun n a1 => (h5 n).resolve_left (not_not.2 a1), h6, h7, h8, h9⟩
  rw [e]
  have c1 : ∀ n, MeasurableSet {e : E | 0 < dq n ∧ (dq n : ℝ) < e.1.2} := fun n => (MeasurableSet.const _).inter (measurableSet_lt measurable_const mT)
  exact (((((((measurableSet_eq_fun (meas_val' measurable_const m0) ma).inter (measurableSet_lt measurable_const ma)).inter
    (measurableSet_lt measurable_const mT)).inter (.iInter fun n => (c1 n).compl.union (measurableSet_lt measurable_const (meas_mn' measurable_const m0)))).inter
    (.iInter fun n => (measurableSet_le mT measurable_const).compl.union (measurableSet_eq_fun (meas_val' measurable_const m0) measurable_const))).inter
    (measurableSet_eq_fun (meas_left' mT.real_toNNReal m0) measurable_const)).inter (.iInter hl)).inter
    (measurableSet_eq_fun ((meas_lsum meas_Fl).comp m0) ma.ennreal_ofReal) |>.inter
    (measurableSet_eq_fun ((meas_lsum meas_Ft).comp m0) mT.ennreal_ofReal)

end CriticalFK.P456
