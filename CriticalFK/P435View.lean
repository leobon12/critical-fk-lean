import CriticalFK.P435Pack
import CriticalFK.P431Cut
import CriticalFK.P432One
import CriticalFK.P432Ae
import CriticalFK.P434Match

/-! P435, second cut, part 14: the cut of `Q7_R` in the chart `viewFrom` tends to the cut of the turned surface by the line `SLE_4(0;-1)`,
when the mark `y'` tends to the old opening. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open MoT.S05M5 (Occ ob)
open MoT.S16RB (mul)
open CriticalFK.S41 (len bank viewFrom turnField viewLaw lineTouching)
open CriticalFK.P291 (Lst Nice)
open IGBlueprint.Lib.N5_3Fin (Good)
open CriticalFK.P434 (LineOk Agree)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P435

/-- A curve which misses each point almost surely has no mass of a fixed measure. -/
theorem miss_real {ν : Measure Curve} [SFinite ν] (h : ∀ x : ℝ, x ≠ 0 → ∀ᵐ c ∂ν, x ∉ c.realTrace) (s : Side) (μ : Measure ℝ) [SFinite μ]
    (h0 : ∀ᵐ x ∂μ, 0 < x) : ∀ᵐ c ∂ν, ∀ᵐ x ∂μ, s.sign * x ∉ c.realTrace := by
  have m : MeasurableSet {p : Curve × ℝ | s.sign * p.2 ∉ p.1.realTrace} :=
    (((measurable_const_mul s.sign).comp measurable_snd).prodMk measurable_fst) S12N.meas_real.compl
  rw [Measure.ae_ae_comm m]
  exact h0.mono fun x hx => h _ (mul_ne_zero (P291.sgn_ne s) hx.ne')

theorem miss_plane {ν : Measure Curve} [SFinite ν] (h : ∀ z ∈ H, ∀ᵐ c ∂ν, pt z ∉ c.trace) (μ : Measure ℂ) [SFinite μ] (h0 : ∀ᵐ z ∂μ, z ∈ H) :
    ∀ᵐ c ∂ν, ∀ᵐ z ∂μ, pt z ∉ c.trace := by
  have m0 : MeasurableSet {p : ℂ × Curve | p.1 ∈ p.2.finiteTrace} := Lib.N35_4FinCho.measurableSet_finite
  have m : MeasurableSet {p : Curve × ℂ | pt p.2 ∉ p.1.trace} := (measurable_snd.prodMk measurable_fst) m0.compl
  rw [Measure.ae_ae_comm m]
  exact h0.mono fun z hz => h z hz

/-! ## The two charts -/

/-- `h` seen from the point `-v`. -/
def vw (v : ℝ) (h : HField) : HField := chg 2 hWin (fun z : ℂ => ((-v : ℝ) : ℂ) * (1 + z⁻¹)) h

theorem view_vw {h : HField} (H : Nice h) (hf : len 2 .left h < ⊤) {v : ℝ} (hv : 0 < v) :
    viewFrom 2 (bank 2 h .left (Ioc 0 v)).toReal h = vw v h := by
  unfold viewFrom vw
  rw [P432.point_of H .left hf hv]
  have : Side.left.sign * v = -v := by simp [Side.sign]
  rw [this]

theorem turn_vw (h : HField) {v : ℝ} (hv : 0 < v) : chg 2 hWin (mo v) (turnField 2 h) = dl v (vw v h) := by
  unfold turnField vw
  rw [chg_comp 2 P281.turn_conf (mo_conf v)]
  unfold dl
  rw [chg_comp 2 (P432.conf_view (neg_lt_zero.2 hv)) (conf_mul_half hv)]
  refine S13C0.chg_congr h fun z hz => ?_
  have hz0 : z ≠ 0 := fun e => by rw [e] at hz; exact lt_irrefl (0 : ℝ) hz
  have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hd := mo_den (e := v) hz
  show -(z / (1 + v * z))⁻¹ = ((-v : ℝ) : ℂ) * (1 + (v * z)⁻¹)
  push_cast; field_simp; ring

theorem vw_turn (h : HField) {v : ℝ} (hv : 0 < v) : vw v h = dl v⁻¹ (chg 2 hWin (mo v) (turnField 2 h)) := by
  rw [turn_vw h hv, dl_dl hv (inv_pos.2 hv), mul_inv_cancel₀ hv.ne', dl_one]

theorem sides_vw (h : HField) {v : ℝ} (hv : 0 < v) {c : Curve} (hc : Good c) (hc' : Good (c.map (mul ((v⁻¹ : ℝ) : ℂ)))) :
    S41.Cut.sides 2 (vw v h, c) = S41.Cut.sides 2 (chg 2 hWin (mo v) (turnField 2 h), c.map (mul ((v⁻¹ : ℝ) : ℂ))) := by
  rw [vw_turn h hv]
  exact P432.dil_sides (inv_pos.2 hv) _ hc hc' (P289.exists_isCut hc 2 _)

/-! ## Good fields -/

/-- What is used of the field `h` with the law `D_3`. -/
structure Gd (h : HField) : Prop where
  nice : Nice h
  turn : Nice (turnField 2 h)
  fin : ∀ s, len 2 s h < ⊤
  pos : ∀ s, 0 < len 2 s h
  swap : ∀ s, len 2 s (turnField 2 h) = len 2 s.opp h
  area : Af (turnField 2 h)

theorem Gd.ry {h : HField} (G : Gd h) (s : Side) : Ry s (turnField 2 h) ∧ el s (turnField 2 h) = bank 2 (turnField 2 h) s :=
  ry_of_nice G.turn (by rw [G.swap]; exact G.fin _)

theorem D3_turn : S41.D3.map (turnField 2) = S41.D3 := P281.beadLaw_refl (P281.refl_turn 2) 3

theorem ae_gd : ∀ᵐ h ∂S41.D3, Gd h := by
  have m := P281.meas_turn 2
  have hae : ∀ {p : HField → Prop}, (∀ᵐ h ∂S41.D3, p h) → ∀ᵐ h ∂S41.D3, p (turnField 2 h) := fun {p} hp => by
    rw [← D3_turn] at hp; exact ae_of_ae_map m.aemeasurable hp
  have h1 : ∀ᵐ h ∂S41.D3, Nice h := P291.nice_bead 3
  have h2 : ∀ᵐ h ∂S41.D3, ∀ s, len 2 s (turnField 2 h) = len 2 s.opp h :=
    ((P281.Q3_reflect_of P149.local_chaos) S41.beadWeight (Or.inr rfl) 2 P291.near_two (turnField 2) (Or.inl rfl)).2.1
      |> fun h => by rwa [show S41.beadWeight 2 = 3 by norm_num [S41.beadWeight]] at h
  have h3 := P434.area_three
  have hgood : ∀ᵐ h ∂S41.D3, P47.CriticalGood h := by
    obtain ⟨G, -, g2, g3, -⟩ := P291.exists_fine 3
    exact g3.mono fun h hh => (g2 h hh).ag
  filter_upwards [h1, hae h1, P434.len_three, h2, hae h3, hae hgood] with h a1 a2 a3 a4 a5 a6
  refine ⟨a1, a2, a3, fun s => ?_, a4, a6, ?_⟩
  · have := P291.bank_full a1 s isOpen_Ioi ⟨1, show (0 : ℝ) < 1 from one_pos⟩ subset_rfl
    rw [P291.len_bank]; exact this.trans_le (measure_mono (subset_univ _))
  · have := a5.2; rwa [P291.area_two] at this

/-! ## The readings of a cut -/

/-- The readings on the left are determined by the list. -/
theorem lf_cut {V : HField} {c : Curve} (hc : Good c) (h0 : volume c.realTrace = 0) (A : Af V) {d : Side → CutData} (hd : S41.IsCut 2 (S41.Cut.raw (V, c)) d)
    (w : Win) (Ls : List Tst) : lf w Ls (S41.Cut.sides 2 (V, c)).1 = pk w (rawFst (wr one.1) (d .left).out) (Ls.map fun Θ => rawFst (wr Θ.1) (d .left).out) := by
  have hL : Lst (V, c) .left (d .left) := P291.lst hc h0 (hd .left)
  have ha := (lst_fst hL A one.2.meas).2.2
  show lf w Ls (S41.Cut.side 2 .left (V, c)) = _
  rw [P291.side_eq (p := (V, c)) hc hd .left]
  unfold lf
  rw [aa_plain one ha, funext fun Θ : Tst => aa_plain Θ ha]

theorem rt_cut {V : HField} {c : Curve} (hc : Good c) (h0 : volume c.realTrace = 0) (H : Ry .right V)
    (hz : ∀ᵐ x ∂el .right V, Side.right.sign * x ∉ c.realTrace) {d : Side → CutData} (hd : S41.IsCut 2 (S41.Cut.raw (V, c)) d)
    (w : Win) (Rs : List (ℕ × Tst)) : rt w Rs (S41.Cut.sides 2 (V, c)).2 =
      pk w (rawRun (et .right) 0 (bt .right 0 one.1) (d .right).out) (Rs.map fun q => rawRun (et .right) q.1 (bt .right q.1 q.2.1) (d .right).out) := by
  have hL : Lst (V, c) .right (d .right) := P291.lst hc h0 (hd .right)
  have ha := (lst_run hL H hz).1.ray
  show rt w Rs (S41.Cut.side 2 .right (V, c)) = _
  rw [P291.side_eq (p := (V, c)) hc hd .right]
  unfold rt
  rw [bb_plain .right (0, one) ha, funext fun q : ℕ × Tst => bb_plain .right q ha]

/-- **The limit of the view.** -/
theorem view_seq {h : HField} (G : Gd h) {v : ℕ → ℝ} (hv : ∀ n, 0 < v n) (hl : Tendsto v atTop (𝓝 0)) (w w' : Win) (Ls : List Tst) (Rs : List (ℕ × Tst)) :
    Tendsto (fun n => ∫⁻ c, lf w Ls (S41.Cut.sides 2 (vw (v n) h, c)).1 * rt w' Rs (S41.Cut.sides 2 (vw (v n) h, c)).2 ∂viewLaw) atTop
      (𝓝 (∫⁻ c, lf w Ls (S41.Cut.sides 2 (turnField 2 h, c)).1 * rt w' Rs (S41.Cut.sides 2 (turnField 2 h, c)).2 ∂lineTouching .right)) := by
  obtain ⟨S, mS, hS⟩ := P432.exists_sd
  let Φ : Chain (Bead 2) × Chain (Bead 2) → ℝ≥0∞ := fun x => lf w Ls x.1 * rt w' Rs x.2
  have mΦ : Measurable Φ := ((measurable_lf w Ls).comp measurable_fst).mul ((measurable_rt w' Rs).comp measurable_snd)
  set k := turnField 2 h with hk
  have hx : ∀ n, 0 < (v n)⁻¹ := fun n => inv_pos.2 (hv n)
  have hl' : Tendsto (fun n => (v n)⁻¹) atTop atTop := (tendsto_nhdsWithin_iff.2 ⟨hl, Eventually.of_forall hv⟩).inv_tendsto_nhdsGT_zero
  obtain ⟨Ω, mΩ, P, hP, A, W, ⟨hA, hAl⟩, hW, hev⟩ := P434.coupled hx hl'
  have hpm : AEMeasurable Stage.path (P.map A) := by
    rw [hAl]; exact Lib.PathMeasurable.aemeasurable_path P434.ord4.1 (Lib.N5_2.ready_of_legal P434.base_legal).1
  have hYm : AEMeasurable (fun ω => (A ω).path) P := hpm.comp_measurable hA
  have hYl : P.map (fun ω => (A ω).path) = lineTouching .right := by
    have h1 := AEMeasurable.map_map_of_aemeasurable hpm hA.aemeasurable
    rw [hAl] at h1
    exact h1.symm.trans P434.base_chordal
  have hWl : ∀ n, P.map (W n) = viewLaw.map fun c => c.map (mul (((v n)⁻¹ : ℝ) : ℂ)) := fun n =>
    ((hW n).2.trans (P434.far_chordal (hx n))).trans (P431.two_law (hx n))
  have prW : IsProbabilityMeasure (lineTouching .right) := by rw [← hYl]; exact (Measure.isProbabilityMeasure_map_iff hYm).2 hP
  have hleg := fun n => P434.far_legal (neg_lt_zero.2 (hx n))
  have hord : ordinary 4 := P434.ord4
  -- the lines for each n
  have pr : ∀ n, IsProbabilityMeasure (P.map (W n)) := fun n => (Measure.isProbabilityMeasure_map_iff (hW n).1.aemeasurable).2 hP
  let V : ℕ → HField := fun n => chg 2 hWin (mo (v n)) k
  have g1 : ∀ n, ∀ᵐ c ∂P.map (W n), Good c ∧ volume c.realTrace = 0 ∧ ∀ᵐ x ∂el .right (V n), Side.right.sign * x ∉ c.realTrace := fun n => by
    have e := pr n
    have m := miss_real (ν := P.map (W n)) (by rw [(hW n).2]; exact fun x hx => Lib.N14_2.ordinary_polar hord (hleg n) hx) .right (el .right (V n)) (el_pos _ _)
    have m2 : ∀ᵐ c ∂P.map (W n), S41.GoodShape c := by rw [(hW n).2]; exact P289.goodShape (hleg n)
    filter_upwards [m, m2] with c a1 a2 using ⟨⟨a2.1, a2.2.1⟩, a2.2.2.2.1, a1⟩
  have g2 : ∀ᵐ c ∂lineTouching .right, (LineOk c ∧ volume c.realTrace = 0) ∧ (∀ᵐ x ∂el .right k, Side.right.sign * x ∉ c.realTrace) ∧
      ∀ᵐ z ∂ar k, pt z ∉ c.trace := by
    have hm := P291.line_miss (l := 0) (r := -1) (by norm_num) (by norm_num)
    filter_upwards [P434.ae_lineOk, miss_real (ν := lineTouching .right) hm.2 .right (el .right k) (el_pos _ _),
      miss_plane (ν := lineTouching .right) hm.1 (ar k) (ar_pos k)] with c a1 a2 a3 using ⟨⟨a1, a1.geom.null⟩, a2, a3⟩
  have Hk := (G.ry .right).1
  have hV : ∀ n, Ry .right (V n) := fun n => ((mo_rm (hv n).le).ry Hk).1
  -- the integrals on the space of the coupling
  have e1 : ∀ n, ∫⁻ c, Φ (S41.Cut.sides 2 (vw (v n) h, c)) ∂viewLaw = ∫⁻ ω, Φ (S (V n, W n ω)) ∂P := fun n => by
    have m1 : Measurable fun c : Curve => c.map (mul (((v n)⁻¹ : ℝ) : ℂ)) := Lib.N61_1.measurable_cmap (Lib.N61_1.continuous_dilation (hx n).ne')
    have m2 : Measurable fun c : Curve => Φ (S (V n, c)) := mΦ.comp (mS.comp measurable_prodMk_left)
    rw [← lintegral_map m2 (hW n).1, hWl n, lintegral_map m2 m1]
    have h1 : ∀ᵐ c ∂viewLaw, Good (c.map (mul (((v n)⁻¹ : ℝ) : ℂ))) := by
      have := (g1 n).mono fun c hc => hc.1
      rw [hWl n] at this
      exact ae_of_ae_map m1.aemeasurable this
    have h2 : ∀ᵐ c ∂viewLaw, Good c := P289.Q5_geometry_of.2.1.mono fun c hc => ⟨hc.1.1, hc.1.2.1⟩
    refine lintegral_congr_ae ?_
    filter_upwards [h1, h2] with c a1 a2
    rw [sides_vw h (hv n) a2 a1, hS _ _ a1]
  have e2 : ∫⁻ c, Φ (S41.Cut.sides 2 (k, c)) ∂lineTouching .right = ∫⁻ ω, Φ (S (k, (A ω).path)) ∂P := by
    have m2 : Measurable fun c : Curve => Φ (S (k, c)) := mΦ.comp (mS.comp measurable_prodMk_left)
    rw [← lintegral_map' m2.aemeasurable hYm, hYl]
    exact lintegral_congr_ae (g2.mono fun c a => congrArg Φ (hS k c a.1.1.good).symm)
  show Tendsto (fun n => ∫⁻ c, Φ (S41.Cut.sides 2 (vw (v n) h, c)) ∂viewLaw) atTop (𝓝 (∫⁻ c, Φ (S41.Cut.sides 2 (k, c)) ∂lineTouching .right))
  rw [e2, funext e1]
  refine tendsto_lintegral_of_dominated_convergence (fun _ => pb w Ls.length * pb w' Rs.length) (fun n => ?_) (fun n => ae_of_all _ fun ω => ?_) ?_ ?_
  · exact mΦ.comp (mS.comp (measurable_const.prodMk (hW n).1))
  · exact mul_le_mul' (lf_le w Ls _) (rt_le w' Rs _)
  · rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.mul_ne_top (pb_ne _ _) (pb_ne _ _)
  have k1 : ∀ᵐ ω ∂P, ∀ n, Good (W n ω) ∧ volume (W n ω).realTrace = 0 ∧ ∀ᵐ x ∂el .right (V n), Side.right.sign * x ∉ (W n ω).realTrace :=
    ae_all_iff.2 fun n => ae_of_ae_map (hW n).1.aemeasurable (g1 n)
  have k2 := ae_of_ae_map hYm (hYl.symm ▸ g2)
  filter_upwards [hev, k1, k2] with ω a1 a2 ⟨⟨a3, a4⟩, a5, a6⟩
  set c := (A ω).path with hcdef
  have hag : ∀ r : ℝ, ∀ᶠ n in atTop, Agree r c (W n ω) := fun r =>
    (a1.2 r).mono fun n hn => P434.agree_of_close a1.1.1.gen a1.1.1.frozen.1 a1.1.1.zero a1.1.2 hn
  choose d hd using fun n => P289.exists_isCut (a2 n).1 2 (V n)
  obtain ⟨d₀, hd₀⟩ := P289.exists_isCut a3.good 2 k
  have hAn : ∀ n, Af (V n) := fun n => G.area.chart (mo_conf (v n))
  rw [hS _ _ a3.good, funext fun n => congrArg Φ (hS (V n) (W n ω) (a2 n).1)]
  show Tendsto (fun n => lf w Ls (S41.Cut.sides 2 (V n, W n ω)).1 * rt w' Rs (S41.Cut.sides 2 (V n, W n ω)).2) atTop
    (𝓝 (lf w Ls (S41.Cut.sides 2 (k, c)).1 * rt w' Rs (S41.Cut.sides 2 (k, c)).2))
  rw [lf_cut a3.good a4 G.area hd₀, rt_cut a3.good a4 Hk a5 hd₀, funext fun n => congrArg₂ (· * ·) (lf_cut (a2 n).1 (a2 n).2.1 (hAn n) (hd n) w Ls)
    (rt_cut (a2 n).1 (a2 n).2.1 (hV n) (a2 n).2.2 (hd n) w' Rs)]
  have hEl := fun n => P291.lst (a2 n).1 (a2 n).2.1 (hd n .left)
  have hEr := fun n => P291.lst (a2 n).1 (a2 n).2.1 (hd n .right)
  obtain ⟨g, -, -, hg⟩ := fst_tendsto a3 (fun n => (a2 n).1) hag hl G.area a6 hEl (P291.lst a3.good a4 (hd₀ .left))
  have t1 : ∀ Θ : Tst, Tendsto (fun n => rawFst (wr Θ.1) (d n .left).out) atTop (𝓝 (rawFst (wr Θ.1) (d₀ .left).out)) := fun Θ => by
    rw [(hg Θ.1 Θ.2).1]; exact (hg Θ.1 Θ.2).2
  have t2 : ∀ q : ℕ × Tst, Tendsto (fun n => rawRun (et .right) q.1 (bt .right q.1 q.2.1) (d n .right).out) atTop
      (𝓝 (rawRun (et .right) q.1 (bt .right q.1 q.2.1) (d₀ .right).out)) := fun q =>
    run_tendsto a3 (fun n => (a2 n).1) hag hv hl Hk hEr (P291.lst a3.good a4 (hd₀ .right)) (fun n => (a2 n).2.2) a5 q.2.2 q.1
  have f1 := pk_tendsto w Ls (t1 one) (a := fun n Θ => rawFst (wr Θ.1) (d n .left).out) fun Θ _ => t1 Θ
  have f2 := pk_tendsto w' Rs (t2 (0, one)) (a := fun n q => rawRun (et .right) q.1 (bt .right q.1 q.2.1) (d n .right).out) fun q _ => t2 q
  exact ENNReal.Tendsto.mul f1 (Or.inr (ne_top_of_le_ne_top (pb_ne _ _) (pk_le _ _ _))) f2 (Or.inr (ne_top_of_le_ne_top (pb_ne _ _) (pk_le _ _ _)))

end CriticalFK.P435
