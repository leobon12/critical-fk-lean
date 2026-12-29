import CriticalFK.P766JPlan

/-! Copy of `P859` for the path `jumpReadout` (P766).
P859: `CriticalFK.P470.Gap8`, the times of the words are dense from the right (a statement on one regular path). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P766.J.P859
open CriticalFK.P470
open S05 S07 P470
open F04 (positiveQuadrant)

/-- The side `a` of the path. -/
def sd (v : CornerPath) (a : Bool) (t : ℝ≥0) : ℝ := sideValue (v.2.val t) a

def toS (a : Bool) : Side := if a then .right else .left

theorem sd_eq (v : CornerPath) (a : Bool) : sd v a = sidePath v (toS a) := by cases a <;> rfl

theorem sd_cadlag (v : CornerPath) (a : Bool) : IsCadlag (sd v a) := by
  cases a
  · exact v.2.2.continuous_comp continuous_fst
  · exact v.2.2.continuous_comp continuous_snd

theorem sd_pos {v : CornerPath} (h : CornerRegular v) (a : Bool) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < v.1) : 0 < sd v a t := by
  rw [sd_eq]; exact P142.sidePath_pos h ht

theorem sd_nonneg {v : CornerPath} (h : CornerRegular v) (a : Bool) (t : ℝ≥0) : 0 ≤ sd v a t := by
  rcases lt_or_ge (t : ℝ≥0∞) v.1 with k | k
  · exact (sd_pos h a k).le
  · have := h.2.2.2.2.2.1 t k
    unfold sd; rw [this]; cases a <;> exact le_rfl

/-- A rational fraction of `c` between two values. -/
theorem frac_between {x c y : ℝ} (h0 : 0 ≤ x) (h1 : x < c) (h2 : c ≤ y) : ∃ r : Frac, x < (r.1 : ℝ) * y ∧ (r.1 : ℝ) * y < c := by
  have hy : 0 < y := by linarith
  obtain ⟨q, h3, h4⟩ := exists_rat_btwn (div_lt_div_of_pos_right h1 hy)
  have h5 : (0 : ℝ) < q := (div_nonneg h0 hy.le).trans_lt h3
  have h6 : (q : ℝ) < 1 := h4.trans_le ((div_le_one hy).2 h2)
  exact ⟨⟨q, by exact_mod_cast h5, by exact_mod_cast h6⟩, (div_lt_iff₀ hy).1 h3, (lt_div_iff₀ hy).1 h4⟩

/-- One letter more at the end. -/
theorem wt_snoc (a : Bool) (r : Frac) : ∀ (w : P470.Word) {v : LengthPath} {p : ℝ≥0}, wt w v = p →
    wt (w ++ [(a, r)]) v = p + hit a (r.1 : ℝ) (shiftL v p)
  | [], v, p, h => by
    have hp : p = 0 := ENNReal.coe_injective h.symm
    subst hp
    have e : shiftL v 0 = v := Subtype.ext (funext fun t => by rw [shiftL_val, zero_add])
    rw [e, List.nil_append, wt_one, ENNReal.coe_zero, zero_add]
  | (b, q) :: w, v, p, h => by
    obtain ⟨e, s, h1, h2, rfl⟩ := wt_cons.1 h
    have e1 : shiftL (shiftL v e) s = shiftL v (e + s) := Subtype.ext (funext fun t => by simp only [shiftL_val, add_assoc])
    rw [List.cons_append, wt_succ, hit_eq.2 h1, ENNReal.toNNReal_coe, wt_snoc a r w h2, e1, ENNReal.coe_add, add_assoc]

/-- From a word with the time `p` and a later value below `c` to a word whose time has a value below `c`. -/
theorem step {v : CornerPath} (hv : CornerRegular v) (hw : ∀ w : P470.Word, wt w v.2 < ⊤) {w : P470.Word} {p x : ℝ≥0} (h : wt w v.2 = p) (a : Bool) {c : ℝ}
    (hx : p ≤ x) (h1 : sd v a x < c) (h2 : c ≤ sd v a p) : ∃ (w' : P470.Word) (q : ℝ≥0), wt w' v.2 = q ∧ p ≤ q ∧ q ≤ x ∧ sd v a q < c := by
  obtain ⟨r, h3, h4⟩ := frac_between (sd_nonneg hv a x) h1 h2
  have h5 := hw (w ++ [(a, r)])
  rw [wt_snoc a r w h] at h5
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0, (k : ℝ≥0∞) = _ := ⟨_, ENNReal.coe_toNNReal (ENNReal.add_lt_top.1 h5).2.ne⟩
  obtain ⟨h6, h7⟩ := hit_eq.1 hk.symm
  simp only [shiftL_val, add_zero] at h6 h7
  refine ⟨_, p + k, by rw [wt_snoc a r w h, ← hk, ENNReal.coe_add], le_self_add, ?_, h6.trans h4⟩
  by_contra hc
  have h8 := h7 (x - p) ((tsub_lt_iff_left hx).2 (not_le.1 hc))
  rw [add_tsub_cancel_of_le hx] at h8
  exact absurd h3 (not_lt.2 h8)

theorem first {z : ℝ × ℝ} {v : CornerPath} (hz : z ∈ positiveQuadrant) (P : POK z v) (hh : ∀ (a : Bool) (r : Frac), hit a (r.1 : ℝ) v.2 < ⊤)
    (a : Bool) (r : Frac) (e : ℝ≥0) (he : hit a (r.1 : ℝ) v.2 = e) (hl : (e : ℝ≥0∞) < v.1) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ r' : Frac, (e : ℝ≥0∞) < hit a (r'.1 : ℝ) v.2 ∧ hit a (r'.1 : ℝ) v.2 < e + ε := by
  obtain ⟨h1, h2⟩ := hit_eq.1 he
  change sd v a e < (r.1 : ℝ) * sd v a 0 at h1
  change ∀ s < e, (r.1 : ℝ) * sd v a 0 ≤ sd v a s at h2
  have hz0 : 0 < sd v a 0 := by
    show 0 < sideValue (v.2.val 0) a
    rw [P.start]; cases a
    · exact hz.1
    · exact hz.2
  have hr := frac_pos r
  have h0 : 0 < e := by
    refine pos_iff_ne_zero.2 fun h => ?_
    rw [h] at h1; nlinarith
  have hj : IsJump v (e, toS a) := by
    refine ⟨h0, hl, fun h => ?_⟩
    have h3 := P143.le_leftLim_of (sd_cadlag v a) h0 fun s hs => h2 s hs.2
    have h4 : sidePath v (toS a) e - Function.leftLim (sidePath v (toS a)) e = 0 := h
    rw [← sd_eq] at h4
    linarith
  have hf := (P.loc.own _ _ hj).1
  rw [← sd_eq] at hf
  obtain ⟨x, hx, h5⟩ : ∃ x ∈ Ioo e (e + ε), sd v a x < sd v a e := by
    by_contra hc
    push Not at hc
    exact hf ⟨e + ε, lt_add_of_pos_right _ hε, hc⟩
  obtain ⟨r', h6, h7⟩ := frac_between (sd_nonneg P.reg a x) h5 (h1.le.trans (mul_le_of_le_one_left hz0.le hr.2.le))
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0, (k : ℝ≥0∞) = _ := ⟨_, ENNReal.coe_toNNReal (hh a r').ne⟩
  obtain ⟨h8, h9⟩ := hit_eq.1 hk.symm
  change sd v a k < (r'.1 : ℝ) * sd v a 0 at h8
  change ∀ s < k, (r'.1 : ℝ) * sd v a 0 ≤ sd v a s at h9
  refine ⟨r', ?_, ?_⟩
  · rw [← hk, ENNReal.coe_lt_coe]
    by_contra hc
    rcases (not_lt.1 hc).lt_or_eq with h | h
    · linarith [h2 k h]
    · rw [h] at h8; linarith
  · rw [← hk, ← ENNReal.coe_add, ENNReal.coe_lt_coe]
    refine lt_of_le_of_lt (not_lt.1 fun hc => ?_) hx.2
    exact absurd h6 (not_lt.2 (h9 x hc))

theorem second {z : ℝ × ℝ} {v : CornerPath} (P : POK z v) (hw : ∀ w : P470.Word, wt w v.2 < ⊤) (t : ℝ≥0) (ht : (t : ℝ≥0∞) < v.1) (ε : ℝ≥0)
    (hε : 0 < ε) : ∃ w : P470.Word, (t : ℝ≥0∞) < wt w v.2 ∧ wt w v.2 < t + ε := by
  by_contra hno
  let S : Set ℝ≥0 := {q | q ≤ t ∧ ∃ w : P470.Word, wt w v.2 = q}
  have hS : S.Nonempty := ⟨0, zero_le, [], rfl⟩
  have hB : BddAbove S := ⟨t, fun q hq => hq.1⟩
  set s := sSup S with hs
  have hst : s ≤ t := csSup_le hS fun q hq => hq.1
  have hse : s < t + ε := hst.trans_lt (lt_add_of_pos_right _ hε)
  -- a word before `t + ε` is at most at `s`
  have key : ∀ (w : P470.Word) (q : ℝ≥0), wt w v.2 = q → q < t + ε → q ≤ s := fun w q h1 h2 => by
    rcases le_or_gt q t with h | h
    · exact le_csSup hB ⟨h, w, h1⟩
    · exact absurd ⟨w, by rw [h1]; exact_mod_cast h, by rw [h1]; exact_mod_cast h2⟩ hno
  have loc : ∀ a : Bool, P143.Loc (sd v a) s := by
    intro a
    by_cases hm : s ∈ S
    · obtain ⟨-, w, hws⟩ := hm
      refine ⟨sd v a s, Or.inl rfl, Or.inr ⟨t + ε, hse, fun x hx => ?_⟩⟩
      by_contra hc
      obtain ⟨w', q, h1, h2, h3, h4⟩ := step P.reg hw hws a hx.1.le (not_le.1 hc) le_rfl
      have h5 := key w' q h1 (h3.trans_lt hx.2)
      rw [le_antisymm h5 h2] at h4
      exact lt_irrefl _ h4
    · have h0 : 0 < s := pos_iff_ne_zero.2 fun h => hm (h ▸ ⟨zero_le, [], rfl⟩)
      refine ⟨_, Or.inr rfl, Or.inr ⟨t + ε, hse, fun x hx => ?_⟩⟩
      by_contra hc
      obtain ⟨c, h1, h2⟩ := exists_between (not_le.1 hc)
      have h3 := ((sd_cadlag v a).tendsto_nhdsLT_leftLim s).eventually (lt_mem_nhds h2)
      obtain ⟨u, hu, h4⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h0).1 h3
      obtain ⟨p, hp, hup⟩ := exists_lt_of_lt_csSup hS (show u < sSup S from hu)
      have hps : p < s := lt_of_le_of_ne (le_csSup hB hp) fun h => hm (h ▸ hp)
      obtain ⟨-, w, hwp⟩ := hp
      obtain ⟨w', q, h5, h6, h7, h8⟩ := step P.reg hw hwp a (hps.trans hx.1).le h1 (le_of_lt (h4 ⟨hup, hps⟩))
      rcases (key w' q h5 (h7.trans_lt hx.2)).lt_or_eq with h | h
      · exact lt_asymm h8 (h4 ⟨hup.trans_le h6, h⟩)
      · exact hm ⟨hst, w', by rw [h5, h]⟩
  refine P.loc.common s ((ENNReal.coe_le_coe.2 hst).trans_lt ht) ⟨?_, ?_⟩
  · have := loc false; rwa [sd_eq] at this
  · have := loc true; rwa [sd_eq] at this

/-- **Density of the words.** -/
theorem Gap8_of : CriticalFK.P766.J.Gap8 := fun _ _ hz P => ⟨first hz P, second P⟩

end CriticalFK.P766.J.P859
