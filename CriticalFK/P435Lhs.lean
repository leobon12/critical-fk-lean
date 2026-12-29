import CriticalFK.P435View
import CriticalFK.P435Reflect
import CriticalFK.P280Lengths

/-! P435, second cut, part 15: the left-hand side of `Q7_R`, with the mark averaged at the scale `l`, and its limit. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open MoT.S05M5 (Occ ob)
open CriticalFK.S41 (len bank viewFrom turnField viewLaw lineTouching sideLens viewInput viewCut D3)
open CriticalFK.P291 (Lst Nice CG rf sgn cr)
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P435

/-! ## The average -/

/-- The weight of the mark: continuous, on `(1,2)`. -/
def om (x : ℝ) : ℝ := max 0 (1 / 2 - |x - 3 / 2|)

theorem om_cont : Continuous om := continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).abs)
theorem om_nonneg (x : ℝ) : 0 ≤ om x := le_max_left _ _
theorem om_le (x : ℝ) : om x ≤ 1 := max_le zero_le_one (by have := abs_nonneg (x - 3 / 2); linarith)
theorem om_out {x : ℝ} (h : x ∉ Ioo (1 : ℝ) 2) : om x = 0 := by
  refine max_eq_left ?_
  by_contra hn
  have h1 : |x - 3 / 2| < 1 / 2 := by linarith
  rw [abs_lt] at h1
  exact h ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- Its integral. -/
def Io : ℝ≥0∞ := ∫⁻ u, ENNReal.ofReal (om u)

theorem measurable_om : Measurable fun u => ENNReal.ofReal (om u) := om_cont.measurable.ennreal_ofReal

theorem Io_ne : Io ≠ ⊤ := by
  have h : Io ≤ volume (Ioo (1 : ℝ) 2) := by
    unfold Io
    rw [← lintegral_indicator_one measurableSet_Ioo]
    refine lintegral_mono fun u => ?_
    by_cases hu : u ∈ Ioo (1 : ℝ) 2
    · rw [indicator_of_mem hu]; exact ENNReal.ofReal_le_one.2 (om_le u)
    · rw [om_out hu, ENNReal.ofReal_zero]; exact zero_le
  exact ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) h

theorem Io_pos : 0 < Io := by
  rw [show Io = ∫⁻ u, ENNReal.ofReal (om u) from rfl, lintegral_pos_iff_support measurable_om]
  refine (isOpen_Ioo.measure_pos volume (nonempty_Ioo.2 (show (5 / 4 : ℝ) < 7 / 4 by norm_num))).trans_le (measure_mono fun u hu => ?_)
  have : 0 < om u := lt_max_of_lt_right (by
    have : |u - 3 / 2| < 1 / 2 := abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    linarith)
  exact (ENNReal.ofReal_pos.2 this).ne'

/-- The weight at the scale `l`. -/
def ol (l b : ℝ) : ℝ≥0∞ := ENNReal.ofReal l⁻¹ * ENNReal.ofReal (om (b / l))

theorem measurable_ol (l : ℝ) : Measurable (ol l) := (measurable_om.comp (measurable_id.div_const l)).const_mul _

theorem ol_int {l : ℝ} (hl : 0 < l) : ∫⁻ b, ol l b = Io := by
  have h := Real.smul_map_volume_mul_left (inv_pos.2 hl).ne'
  have e : ∀ b, ol l b = ENNReal.ofReal l⁻¹ * ENNReal.ofReal (om (l⁻¹ * b)) := fun b => by unfold ol; rw [div_eq_inv_mul]
  rw [lintegral_congr e, lintegral_const_mul _ (show Measurable fun b => ENNReal.ofReal (om (l⁻¹ * b)) from measurable_om.comp (measurable_const_mul l⁻¹))]
  unfold Io
  conv_rhs => rw [← h]
  rw [lintegral_smul_measure, lintegral_map measurable_om (measurable_const_mul _), abs_of_pos (inv_pos.2 hl), smul_eq_mul]

theorem ol_out {l b : ℝ} (hl : 0 < l) (h : b ∉ Ioo l (2 * l)) : ol l b = 0 := by
  unfold ol
  rw [om_out fun h' => h ⟨by have := h'.1; rwa [lt_div_iff₀ hl, one_mul] at this, by have := h'.2; rwa [div_lt_iff₀ hl] at this⟩, ENNReal.ofReal_zero, mul_zero]

/-- **Averages of a function with a limit at `0+`**, without measurability. -/
theorem avg_tendsto {J : ℝ → ℝ≥0∞} {J₀ : ℝ≥0∞} (hJ : J₀ ≠ ⊤) (h : Tendsto J (𝓝[>] 0) (𝓝 J₀)) {L : ℝ} (hL : 0 < L) {l : ℕ → ℝ} (hl : ∀ n, 0 < l n)
    (h0 : Tendsto l atTop (𝓝 0)) : Tendsto (fun n => ∫⁻ b in Ioo 0 L, ol (l n) b * J b) atTop (𝓝 (Io * J₀)) := by
  have key : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, Io * (J₀ - ε) ≤ ∫⁻ b in Ioo 0 L, ol (l n) b * J b ∧ ∫⁻ b in Ioo 0 L, ol (l n) b * J b ≤ Io * (J₀ + ε) := by
    intro ε hε
    have h1 : ∀ᶠ b in 𝓝[>] (0 : ℝ), J b ∈ Icc (J₀ - ε) (J₀ + ε) := h (ENNReal.Icc_mem_nhds hJ hε.ne')
    obtain ⟨δ, hδ, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
    have hδ : 0 < δ := hδ
    filter_upwards [h0.eventually (gt_mem_nhds (show 0 < min δ L / 2 by have := lt_min hδ hL; linarith))] with n hn
    have hln := hl n
    have a1 : 2 * l n < δ := by have := min_le_left δ L; linarith
    have a2 : 2 * l n < L := by have := min_le_right δ L; linarith
    have hb : ∀ b, ol (l n) b ≠ 0 → b ∈ Ioo 0 L ∧ J b ∈ Icc (J₀ - ε) (J₀ + ε) := fun b hb => by
      have hm : b ∈ Ioo (l n) (2 * l n) := by by_contra h'; exact hb (ol_out hln h')
      exact ⟨⟨hln.trans hm.1, hm.2.trans a2⟩, h2 ⟨hln.trans hm.1, hm.2.trans a1⟩⟩
    rw [← lintegral_indicator measurableSet_Ioo, ← ol_int hln, ← lintegral_mul_const _ (measurable_ol _), ← lintegral_mul_const _ (measurable_ol _)]
    refine ⟨lintegral_mono fun b => ?_, lintegral_mono fun b => ?_⟩
    · by_cases h' : ol (l n) b = 0
      · simp [h']
      · rw [indicator_of_mem (hb b h').1]; exact mul_le_mul_right (hb b h').2.1 _
    · by_cases h' : ol (l n) b = 0
      · refine (le_of_eq ?_).trans zero_le
        exact indicator_apply_eq_zero.2 fun _ => by rw [h', zero_mul]
      · rw [indicator_of_mem (hb b h').1]; exact mul_le_mul_right (hb b h').2.2 _
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have h1 : Tendsto (fun ε : ℝ≥0∞ => Io * (J₀ - ε)) (𝓝[>] 0) (𝓝 (Io * (J₀ - 0))) :=
      ENNReal.Tendsto.const_mul ((ENNReal.continuous_sub_left hJ).tendsto 0 |>.mono_left nhdsWithin_le_nhds) (Or.inr Io_ne)
    rw [tsub_zero] at h1
    obtain ⟨ε, h2, h3⟩ := ((h1.eventually (lt_mem_nhds ha)).and self_mem_nhdsWithin).exists
    exact (key ε h3).mono fun n hn => h2.trans_le hn.1
  · have h1 : Tendsto (fun ε : ℝ≥0∞ => Io * (J₀ + ε)) (𝓝[>] 0) (𝓝 (Io * (J₀ + 0))) :=
      ENNReal.Tendsto.const_mul (tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)) (Or.inr Io_ne)
    rw [add_zero] at h1
    obtain ⟨ε, h2, h3⟩ := ((h1.eventually (gt_mem_nhds ha)).and self_mem_nhdsWithin).exists
    exact (key ε h3).mono fun n hn => hn.2.trans_lt h2

/-! ## The mark -/

/-- The mark at length `b` is at a finite place. -/
theorem mark_of {h : HField} (G : Gd h) {b : ℝ} (hb : b ∈ Ioo 0 (len 2 .left h).toReal) :
    ∃ v, 0 < v ∧ (bank 2 h .left (Ioc 0 v)).toReal = b ∧ viewFrom 2 b h = vw v h := by
  have hf : IsFiniteMeasure (bank 2 h .left) := ⟨by rw [← P291.len_bank]; exact G.fin _⟩
  have h1 : ENNReal.ofReal b < bank 2 h .left (Ioi 0) := by
    rw [P432.bank_Ioi]; exact (ENNReal.ofReal_lt_iff_lt_toReal hb.1.le (G.fin _).ne).2 hb.2
  refine ⟨P430.q (bank 2 h .left) b, (P430.q_mem h1 hb.1).1, ?_, ?_⟩
  · rw [P430.q_len (P291.bank_atom G.nice .left) h1 hb.1, ENNReal.toReal_ofReal hb.1.le]
  · have h2 := P430.q_len (P291.bank_atom G.nice .left) h1 hb.1
    rw [← view_vw G.nice (G.fin _) (P430.q_mem h1 hb.1).1, h2, ENNReal.toReal_ofReal hb.1.le]

/-- **The limit for one surface.** -/
theorem view_tendsto {h : HField} (G : Gd h) (w w' : Win) (Ls : List Tst) (Rs : List (ℕ × Tst)) :
    Tendsto (fun b => ∫⁻ c, lf w Ls (S41.Cut.sides 2 (viewFrom 2 b h, c)).1 * rt w' Rs (S41.Cut.sides 2 (viewFrom 2 b h, c)).2 ∂viewLaw) (𝓝[>] 0)
      (𝓝 (∫⁻ c, lf w Ls (S41.Cut.sides 2 (turnField 2 h, c)).1 * rt w' Rs (S41.Cut.sides 2 (turnField 2 h, c)).2 ∂lineTouching .right)) := by
  refine tendsto_of_seq_tendsto fun b hb => ?_
  have hL : 0 < (len 2 .left h).toReal := ENNReal.toReal_pos (G.pos _).ne' (G.fin _).ne
  have h1 : ∀ᶠ n in atTop, b n ∈ Ioo 0 (len 2 .left h).toReal := hb.eventually (Ioo_mem_nhdsGT hL)
  let v : ℕ → ℝ := fun n => if hn : b n ∈ Ioo 0 (len 2 .left h).toReal then (mark_of G hn).choose else 1 / ((n : ℝ) + 1)
  have hv : ∀ n, 0 < v n := fun n => by
    by_cases hn : b n ∈ Ioo 0 (len 2 .left h).toReal
    · have e : v n = (mark_of G hn).choose := dite_eq_left hn
      rw [e]; exact (mark_of G hn).choose_spec.1
    · have e : v n = 1 / ((n : ℝ) + 1) := dite_eq_right hn
      rw [e]; positivity
  have h2 : ∀ᶠ n in atTop, (bank 2 h .left (Ioc 0 (v n))).toReal = b n ∧ viewFrom 2 (b n) h = vw (v n) h := h1.mono fun n hn => by
    have e : v n = (mark_of G hn).choose := dite_eq_left hn
    rw [e]; exact (mark_of G hn).choose_spec.2
  have h3 : Tendsto v atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have h4 : 0 < (bank 2 h .left (Ioc 0 ε)).toReal := ENNReal.toReal_pos (P432.bank_pos G.nice .left hε).ne'
      ((P432.bank_lt G.nice .left (G.fin _) hε).trans_le le_top).ne
    filter_upwards [h2, (hb.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds h4)] with n ⟨h5, _⟩ h6
    rw [Real.dist_eq, sub_zero, abs_of_pos (hv n)]
    by_contra hn
    push Not at hn
    refine not_lt.2 ?_ h6
    rw [← h5]
    exact ENNReal.toReal_mono ((P432.bank_lt G.nice .left (G.fin _) (hv n)).trans_le le_top).ne (measure_mono (Ioc_subset_Ioc_right hn))
  refine (view_seq G hv h3 w w' Ls Rs).congr' (h2.mono fun n hn => ?_)
  rw [Function.comp_apply, hn.2]

/-! ## The total length on the left, leaving out the old opening -/

/-- The chart `z ↦ -v (1 + 1/z)` near the left ray without -1. -/
theorem vw_edge {v : ℝ} (hv : 0 < v) : Anc.EdgeChart (fun z : ℂ => ((-v : ℝ) : ℂ) * (1 + z⁻¹)) hWin hWin (edg .left 1) {0}ᶜ fun x => -v * (1 + x⁻¹) := by
  refine ⟨P432.conf_view (neg_lt_zero.2 hv), flat_edg _ _, fun x hx => ?_⟩
  have h1 : x < 0 := by have := hx.1; simpa [Side.ray, Side.sign] using this
  have h2 : x ≠ -1 := fun e => hx.2 (by rw [e]; simp [Side.sign])
  refine ⟨mul_ne_zero (neg_lt_zero.2 hv).ne fun e => h2 ?_, ?_⟩
  · have h3 : x⁻¹ = -1 := by linarith
    rw [← inv_inv x, h3]; norm_num
  · have h3 : ContinuousAt (fun z : ℂ => ((-v : ℝ) : ℂ) * (1 + z⁻¹)) (x : ℂ) :=
      continuousAt_const.mul (continuousAt_const.add (continuousAt_inv₀ (by exact_mod_cast h1.ne)))
    have h4 : ((-v : ℝ) : ℂ) * (1 + (x : ℂ)⁻¹) = ((-v * (1 + x⁻¹) : ℝ) : ℂ) := by push_cast; ring
    rw [← h4]; exact h3.tendsto.mono_left nhdsWithin_le_nhds

theorem vw_img {v : ℝ} (hv : 0 < v) : (fun x : ℝ => -v * (1 + x⁻¹)) '' edg .left 1 = Ioo (-v) 0 ∪ Ioi 0 := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    have h1 : x < 0 := by have := hx.1; simpa [Side.ray, Side.sign] using this
    have h2 : x ≠ -1 := fun e => hx.2 (by rw [e]; simp [Side.sign])
    have h3 : x⁻¹ < 0 := inv_lt_zero.2 h1
    rcases lt_or_gt_of_ne h2 with h | h
    · have h4 : -1 < x⁻¹ := by rw [lt_inv_of_neg (by norm_num) h1]; norm_num; exact h
      exact Or.inl ⟨by simp only []; nlinarith, by simp only []; nlinarith⟩
    · have h4 : x⁻¹ < -1 := by rw [inv_lt_of_neg h1 (by norm_num)]; norm_num; exact h
      exact Or.inr (show 0 < -v * (1 + x⁻¹) by nlinarith)
  · intro hy
    have h1 : -v < y ∧ y ≠ 0 := by
      rcases hy with h | h
      · exact ⟨h.1, h.2.ne⟩
      · have h : 0 < y := h; exact ⟨by linarith, h.ne'⟩
    have h2 : v + y ≠ 0 := by linarith [h1.1] |> fun (h : 0 < v + y) => h.ne'
    have h3 : 0 < v + y := by linarith [h1.1]
    refine ⟨-v / (v + y), ⟨?_, fun e => h1.2 ?_⟩, ?_⟩
    · show 0 < Side.left.sign * (-v / (v + y))
      have : 0 < v / (v + y) := div_pos hv h3
      simp only [Side.sign]; rw [neg_div]; linarith
    · have e : -v / (v + y) = -1 := by simpa [Side.sign] using e
      rw [div_eq_iff h2] at e; linarith
    · show -v * (1 + (-v / (v + y))⁻¹) = y
      rw [inv_div]; field_simp; ring

/-- The bad mark and the total length of the left ray of the view. -/
theorem vw_rq {h : HField} (G : Gd h) {v : ℝ} (hv : 0 < v) : Rq .left 1 (vw v h) ∧
    P291.unit * S04.boundaryCritical hWin (edg .left 1) (vw v h) univ = bank 2 h .left (Ioc 0 v) + len 2 .right h := by
  have hm : ∀ B : Set ℝ, P291.unit * cr h B = S41.lenM 2 h B := fun B => by rw [P291.lenM_two, Measure.smul_apply, smul_eq_mul]
  have e1 : P291.unit * cr h (Ioo (-v) 0 ∪ Ioi 0) = bank 2 h .left (Ioc 0 v) + len 2 .right h := by
    have hdj : Disjoint (Ioo (-v) 0) (Ioi 0) := disjoint_left.2 fun x hx hx' => lt_asymm hx.2 hx'
    rw [hm, measure_union hdj measurableSet_Ioi]
    congr 1
    · have e2 : bank 2 h .left (Ioc 0 v) = bank 2 h .left (Ioo 0 v) := by
        rw [← Ioo_union_right hv]
        exact le_antisymm ((measure_union_le _ _).trans (by rw [P291.bank_atom G.nice, add_zero])) (measure_mono subset_union_left)
      rw [e2, P291.bank_apply _ _ (fun x hx => hx.1) measurableSet_Ioo, ← hm]
      congr 2; ext x; constructor
      · rintro ⟨h1, h2⟩; exact ⟨-x, ⟨by linarith, by linarith⟩, by simp [P291.rf_apply, Side.sign]⟩
      · rintro ⟨y, ⟨h1, h2⟩, rfl⟩; simp only [P291.rf_apply, Side.sign]; exact ⟨by linarith, by linarith⟩
    · unfold S41.len; congr 1; ext x; simp [Side.ray, Side.sign]
  have hf : cr h (Ioo (-v) 0 ∪ Ioi 0) < ⊤ := by
    refine lt_top_iff_ne_top.2 fun e => ?_
    rw [e, ENNReal.mul_top P291.unit_ne] at e1
    refine absurd e1.symm (ENNReal.add_ne_top.2 ⟨((P432.bank_lt G.nice .left (G.fin _) hv).trans_le le_top).ne, (G.fin _).ne⟩)
  obtain ⟨h1, h2⟩ := rq_chart P291.flat G.nice.cg G.nice.atom (vw_edge hv) (by rw [vw_img hv]; exact hf)
  rw [vw_img hv] at h2
  exact ⟨h1, by rw [← e1]; exact congrArg _ h2⟩

/-- The total length of a chain, leaving out one bad mark. -/
def tk : Chain (Bead 2) → ℝ≥0∞ := run (cls (sk .left)) 0 (cls (sk .left))

theorem measurable_tk : Measurable tk := measurable_run (measurable_cls (measurable_sk _)) 0 (measurable_cls (measurable_sk _))

theorem tk_plain {r : RawChain HField} (h : ∀ i : Occ r, ∃ q, 0 < q ∧ Rq .left q (ob r i)) : tk (plainBeads 2 r) = ∑' n, S05M5.len (sk .left) r n := by
  have h1 : Ob (sk .left) r := fun i => by obtain ⟨q, h1, h2⟩ := h i; exact h2.cls_sk h1
  unfold tk
  rw [run_plain 0 h1 h1]; simp [rawRun]

theorem tk_view {h : HField} (G : Gd h) {b : ℝ} (hb : b ∈ Ioo 0 (len 2 .left h).toReal) :
    ∀ᵐ c ∂viewLaw, tk (S41.Cut.sides 2 (viewFrom 2 b h, c)).1 = ENNReal.ofReal b + len 2 .right h := by
  obtain ⟨v, hv, h1, h2⟩ := mark_of G hb
  obtain ⟨h3, h4⟩ := vw_rq G hv
  have pr : IsProbabilityMeasure viewLaw := P431.prob_view
  have hleg : (⟨[(-1, -1)], [(0, -1)]⟩ : Word).legal := P289.view_legal
  set ν := S04.boundaryCritical hWin (edg .left 1) (vw v h) with hν
  have fν : IsFiniteMeasure ν := ⟨h3.fin⟩
  have h0 : ∀ᵐ x ∂ν.map (rf .left), 0 < x := by
    refine mem_ae_iff.2 ?_
    rw [(rf .left).measurableEmbedding.map_apply]
    have hsub : (rf .left) ⁻¹' {x | 0 < x}ᶜ ⊆ (edg .left 1)ᶜ := fun x hx hx' => hx hx'.1
    exact measure_mono_null hsub (P88.critical_fin (U := hWin) (edg .left 1) (vw v h)).1
  have m := miss_real (ν := viewLaw) (fun x hx => Lib.N14_2.ordinary_polar P434.ord4 hleg hx) .left (ν.map (rf .left)) h0
  filter_upwards [P289.Q5_geometry_of.2.1, m] with c a1 a2
  have hc : Good c := ⟨a1.1.1, a1.1.2.1⟩
  obtain ⟨d, hd⟩ := P289.exists_isCut hc 2 (vw v h)
  have hz : ν c.realTrace = 0 := by
    have a3 := mem_ae_iff.1 a2
    rw [(rf .left).measurableEmbedding.map_apply] at a3
    have hsub : c.realTrace ⊆ (rf .left) ⁻¹' {x | Side.left.sign * x ∉ c.realTrace}ᶜ := fun x hx hn => hn (by
      show Side.left.sign * (Side.left.sign * x) ∈ c.realTrace
      rwa [sgn])
    exact measure_mono_null hsub a3
  obtain ⟨h5, h6⟩ := lst_skip (P291.lst hc a1.1.2.2.2.1 (hd .left)) one_pos h3 hz
  rw [h2]
  show tk (S41.Cut.side 2 .left (vw v h, c)) = _
  rw [P291.side_eq (p := (vw v h, c)) hc hd .left, tk_plain h5, h6, h4, ← h1, ENNReal.ofReal_toReal ((P432.bank_lt G.nice .left (G.fin _) hv).trans_le le_top).ne]

end CriticalFK.P435
