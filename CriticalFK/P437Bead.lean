import CriticalFK.S41DefsWeld
import CriticalFK.P88Fields
import MoT.S13R3D

/-! P437, part 1: the Borel normal form of a bead at `γ = 2`, read on the bank `t` with the critical length (`MoT.S13R3D` with
`S41.bank 2` in place of `bankLen`, which vanishes there). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.S05M5
open CriticalFK.S41 (lenM)
open scoped NNReal ENNReal Real Classical

namespace CriticalFK.P437

variable {t : Side}

/-- Length of the bank `t` up to the distance `r`. -/
def upto (t : Side) (r : ℝ) (h : HField) : ℝ≥0∞ := S41.bank 2 h t (Ioo 0 r)

/-- Total length of the bank. -/
def tot (t : Side) (h : HField) : ℝ≥0∞ := S41.bank 2 h t univ

theorem measurable_bank2 (t : Side) {B : Set ℝ} (hB : MeasurableSet B) : Measurable fun h : HField => S41.bank 2 h t B := by
  have hm : Measurable fun x : ℝ => t.sign * x := measurable_const_mul _
  have e : (fun h : HField => S41.bank 2 h t B) = fun h => lenM 2 h ((fun x => t.sign * x) ⁻¹' (B ∩ Ioi 0)) := funext fun h => by
    rw [S41.bank, Measure.restrict_apply hB, Measure.map_apply hm (hB.inter measurableSet_Ioi)]
  rw [e]
  exact (Measure.measurable_coe (hm (hB.inter measurableSet_Ioi))).comp (P88.measurable_halfLength 2)

theorem measurable_tot {t : Side} : Measurable (tot t) := measurable_bank2 t MeasurableSet.univ

/-- The length which the unit interval of the bank is to have. -/
def aim (t : Side) (h : HField) : ℝ≥0∞ := if tot t h < ⊤ then tot t h / 2 else 1

theorem measurable_aim : Measurable (aim t) :=
  Measurable.ite (measurableSet_lt (measurable_tot) measurable_const) ((measurable_tot).div_const 2) measurable_const

def rat0 (t : Side) (h : HField) : ℝ≥0∞ :=
  ⨅ q : ℚ, if 0 < q ∧ aim t h < upto t (q : ℝ) h then ENNReal.ofReal (q : ℝ) else ⊤

theorem measurable_rat0 : Measurable (rat0 t) := by
  refine Measurable.iInf fun q => Measurable.ite ?_ measurable_const measurable_const
  exact (MeasurableSet.const _).inter (measurableSet_lt measurable_aim (measurable_bank2 t measurableSet_Ioo))

/-- The distance at which the length is reached; `1` if there is none. -/
def dist1 (t : Side) (h : HField) : ℝ := if 0 < (rat0 t h).toReal then (rat0 t h).toReal else 1

theorem dist1_pos (h : HField) : 0 < dist1 t h := by unfold dist1; split_ifs with h; exacts [h, one_pos]

theorem measurable_dist1 : Measurable (dist1 t) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_rat0.ennreal_toReal) measurable_rat0.ennreal_toReal measurable_const

theorem upto_mono (h : HField) {a b : ℝ} (hab : a ≤ b) : upto t a h ≤ upto t b h := measure_mono (Ioo_subset_Ioo_right hab)

theorem dist1_eq {h : HField} {a : ℝ} (ha : 0 < a) (h1 : upto t a h = aim t h) (h2 : ∀ b, a < b → upto t a h < upto t b h) :
    dist1 t h = a := by
  have e : rat0 t h = ENNReal.ofReal a := by
    refine le_antisymm (le_of_forall_gt fun c hc => ?_) (le_iInf fun q => ?_)
    · obtain ⟨b, -, hb1, hb2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hc
      have hab : a < b := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha.le).1 hb1
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hab
      have hq0 : (0 : ℝ) < q := ha.trans hq1
      refine (iInf_le _ q).trans_lt ?_
      rw [ite_eq_left ⟨by exact_mod_cast hq0, h1 ▸ h2 q hq1⟩]
      exact (ENNReal.ofReal_le_ofReal hq2.le).trans_lt hb2
    · split_ifs with hq
      · refine ENNReal.ofReal_le_ofReal (not_lt.1 fun h' => ?_)
        exact absurd (hq.2.trans_le ((upto_mono h h'.le).trans h1.le)) (lt_irrefl _)
      · exact le_top
  unfold dist1
  rw [e, ENNReal.toReal_ofReal ha.le, ite_eq_left ha]

/-! ## The normal form -/

/-- The bead in the chart of its length. -/
def nrm (t : Side) (p : Dec hWin 0) : Dec hWin 0 := mulDec 2 ((dist1 t p.1 : ℝ) : ℂ) p

theorem measurable_nrm : Measurable (nrm t) := measurable_mulDec (measurable_dist1.comp measurable_fst) (fun _ => dist1_pos _) measurable_id

theorem measurable_nrmAct : Measurable fun q : Dec hWin 0 × ℝ => nrm t (act 2 q.2 q.1) :=
  measurable_nrm.comp (measurable_act measurable_snd measurable_fst)

def mean (t : Side) (p : Dec hWin 0) : Dec hWin 0 := pick (nu.map fun x => nrm t (act 2 x p))

theorem measurable_mean : Measurable (mean t) := by
  refine measurable_pick.comp ?_
  have h : (fun p : Dec hWin 0 => nu.map fun x => nrm t (act 2 x p)) =
      fun p => (nu.map (Prod.mk p)).map fun q : Dec hWin 0 × ℝ => nrm t (act 2 q.2 q.1) := by
    funext p; rw [Measure.map_map measurable_nrmAct measurable_prodMk_left]; rfl
  rw [h]
  have h1 : Measurable fun p : Dec hWin 0 => nu.map (Prod.mk p) := Measurable.map_prodMk_left
  exact (Measure.measurable_map _ measurable_nrmAct).comp h1

theorem mean_eq {p y : Dec hWin 0} (h : ∀ᵐ x : ℝ, nrm t (act 2 x p) = y) : mean t p = y := by
  have := std_dec (n := 0)
  have hm : Measurable fun x : ℝ => nrm t (act 2 x p) := measurable_nrm.comp (measurable_act measurable_id measurable_const)
  have : IsProbabilityMeasure (nu.map fun x => nrm t (act 2 x p)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ]; exact measure_univ⟩
  exact pick_eq _ _ ((ae_map_iff hm.aemeasurable (measurableSet_singleton y)).2 (ae_nu.2 h))

def Flat (t : Side) (p : Dec hWin 0) : Prop := ∀ᵐ x : ℝ, nrm t (act 2 x p) = mean t p

theorem measurableSet_flat : MeasurableSet {p : Dec hWin 0 | Flat t p} := by
  have := std_dec (n := 0)
  have hE : MeasurableSet {q : Dec hWin 0 × ℝ | nrm t (act 2 q.2 q.1) = mean t q.1} :=
    measurableSet_eq_fun measurable_nrmAct (measurable_mean.comp measurable_fst)
  have h := measurable_measure_prodMk_left (ν := nu) hE.compl
  convert h (measurableSet_singleton 0) using 1
  ext p
  exact (ae_nu (p := fun x => nrm t (act 2 x p) = mean t p)).symm

theorem flat_act {p : Dec hWin 0} (h : Flat t p) (u : ℝ) : Flat t (act 2 u p) ∧ mean t (act 2 u p) = mean t p := by
  have h1 : ∀ᵐ x : ℝ, nrm t (act 2 x (act 2 u p)) = mean t p := by
    have := (measurePreserving_add_left volume u).quasiMeasurePreserving.ae h
    filter_upwards [this] with x hx
    rw [act_act]; exact hx
  have h2 := mean_eq h1
  exact ⟨by unfold Flat; rw [h2]; exact h1, h2⟩

theorem flat_act_iff (p : Dec hWin 0) (u : ℝ) : Flat t (act 2 u p) ↔ Flat t p := by
  refine ⟨fun h => ?_, fun h => (flat_act h u).1⟩
  have h1 := (flat_act h (-u)).1
  rw [act_act, add_neg_cancel] at h1
  have e : act 2 0 p = p := by unfold act; rw [Real.exp_zero, Complex.ofReal_one, mulDec_one]
  rwa [e] at h1

def nform0 (t : Side) (p : Dec hWin 0) : HField := if Flat t p then (mean t p).1 else 0

theorem nform0_act (p : Dec hWin 0) (u : ℝ) : nform0 t (act 2 u p) = nform0 t p := by
  unfold nform0
  by_cases h : Flat t p
  · rw [ite_eq_left h, ite_eq_left (flat_act h u).1, (flat_act h u).2]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((flat_act_iff p u).1 h')]

/-- **The normal form of a bead**, a Borel function on surfaces. -/
def nform (t : Side) : Bead 2 → HField :=
  Quot.lift (nform0 t) fun p q h => by obtain ⟨x, rfl⟩ := sameDisk_act h; rw [nform0_act]

theorem measurable_nform : Measurable (nform t) := fun _ hs =>
  (Measurable.ite measurableSet_flat (measurable_fst.comp measurable_mean) measurable_const) hs

/-! ## Beads with the rule of dilations -/

/-- The length of the bank `t` follows all dilations, and is finite, continuous and strictly increasing from the opening. -/
structure Ruled (t : Side) (g : HField) : Prop where
  rule : ∀ a : ℝ, 0 < a → ∀ r : ℝ, 0 < r → upto t r (chg 2 hWin (mulChart (a : ℂ)) g) = upto t (a * r) g
  all : ∀ a : ℝ, 0 < a → tot t (chg 2 hWin (mulChart (a : ℂ)) g) = tot t g
  strict : ∀ a b : ℝ, 0 ≤ a → a < b → upto t a g < upto t b g
  onto : ∀ l : ℝ≥0∞, 0 < l → l < tot t g → ∃ a : ℝ, 0 < a ∧ upto t a g = l

variable {g : HField}

theorem Ruled.pos (hg : Ruled t g) : 0 < tot t g :=
  (bot_le.trans_lt (hg.strict 0 1 le_rfl one_pos)).trans_le (measure_mono (subset_univ _))

theorem Ruled.exists_dist (hg : Ruled t g) : ∃ ρ : ℝ, 0 < ρ ∧ upto t ρ g = aim t g := by
  refine hg.onto _ ?_ ?_
  · unfold aim; split_ifs with h
    · exact ENNReal.div_pos hg.pos.ne' ENNReal.ofNat_ne_top
    · exact one_pos
  · unfold aim; split_ifs with h
    · exact ENNReal.half_lt_self hg.pos.ne' h.ne
    · rw [not_lt_top_iff.1 h]; exact ENNReal.one_lt_top

theorem Ruled.act_eq (hg : Ruled t g) {ρ : ℝ} (hρ : 0 < ρ) (h : upto t ρ g = aim t g) (x : ℝ) :
    nrm t (act 2 x (g, Fin.elim0)) = mulDec 2 (ρ : ℂ) (g, Fin.elim0) := by
  have hx := Real.exp_pos x
  have h1 : dist1 t (act 2 x (g, Fin.elim0)).1 = (Real.exp x)⁻¹ * ρ := by
    have hq : 0 < (Real.exp x)⁻¹ * ρ := mul_pos (inv_pos.2 hx) hρ
    have hm : ∀ r, 0 < r → upto t r (act 2 x (g, Fin.elim0)).1 = upto t (Real.exp x * r) g := hg.rule _ hx
    refine dist1_eq hq ?_ fun b hb => ?_
    · rw [hm _ hq, mul_inv_cancel_left₀ hx.ne', h]
      have e := hg.all _ hx
      show aim t g = aim t (chg 2 hWin (mulChart ((Real.exp x : ℝ) : ℂ)) g)
      unfold aim; rw [e]
    · rw [hm _ hq, hm _ (hq.trans hb), mul_inv_cancel_left₀ hx.ne']
      refine hg.strict _ _ hρ.le ?_
      calc ρ = Real.exp x * ((Real.exp x)⁻¹ * ρ) := (mul_inv_cancel_left₀ hx.ne' _).symm
        _ < _ := mul_lt_mul_of_pos_left hb hx
  unfold nrm
  rw [h1]
  unfold act
  rw [mulDec_mul 2 (Complex.ofReal_ne_zero.2 hx.ne') (Complex.ofReal_ne_zero.2 (mul_pos (inv_pos.2 hx) hρ).ne')
    (conf_mul_half hx) (conf_mul_half (mul_pos (inv_pos.2 hx) hρ)), ← Complex.ofReal_mul, mul_inv_cancel_left₀ hx.ne']

/-- For such a bead the normal form is the bead in one of its charts. -/
theorem Ruled.nform_eq (hg : Ruled t g) : ∃ ρ : ℝ, 0 < ρ ∧ nform t (Bead.of 2 g) = chg 2 hWin (mulChart (ρ : ℂ)) g := by
  obtain ⟨ρ, hρ, h⟩ := hg.exists_dist
  have h1 : ∀ᵐ x : ℝ, nrm t (act 2 x (g, Fin.elim0)) = mulDec 2 (ρ : ℂ) (g, Fin.elim0) := ae_of_all _ (hg.act_eq hρ h)
  have h2 := mean_eq h1
  refine ⟨ρ, hρ, ?_⟩
  have h3 : Flat t (g, Fin.elim0) := by unfold Flat; rw [h2]; exact h1
  show nform0 t (g, Fin.elim0) = _
  unfold nform0; rw [ite_eq_left h3, h2]; rfl

theorem Ruled.of_nform (hg : Ruled t g) : Bead.of 2 (nform t (Bead.of 2 g)) = Bead.of 2 g := by
  obtain ⟨ρ, hρ, e⟩ := hg.nform_eq
  rw [e]
  have e1 : Bead.of 2 (chg 2 hWin (mulChart (ρ : ℂ)) g) = DBead.mk 2 (mulDec 2 (ρ : ℂ) (g, Fin.elim0)) :=
    congrArg (DBead.mk 2) (Prod.ext rfl (funext fun i => i.elim0))
  rw [e1]
  exact ((DBead.mk_eq_iff 2 (g, Fin.elim0) (mulDec 2 (ρ : ℂ) (g, Fin.elim0))).2 ⟨ρ, hρ, rfl⟩).symm

/-- The length of the bank `t` of a surface. -/
def leng (t : Side) (b : Bead 2) : ℝ≥0∞ := tot t (nform t b)

theorem measurable_leng : Measurable (leng t) := measurable_tot.comp measurable_nform

theorem Ruled.leng_eq (hg : Ruled t g) : leng t (Bead.of 2 g) = tot t g := by
  obtain ⟨ρ, hρ, e⟩ := hg.nform_eq
  unfold leng; rw [e]; exact hg.all ρ hρ

end CriticalFK.P437
