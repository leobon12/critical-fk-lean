import CriticalFK.P432Ae
import CriticalFK.P432One

/-! P432, part 26: the two sides with their marks are equal, almost surely at every point. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT MoT.S13C0 MoT.S12E1 MoT.S13C1 MoT.S13G
open IGBlueprint.Lib.N5_3Fin (Good)
open CriticalFK.P431 (mv mv_half mv_image mv_cont mv_chart mv_real view_pt)
open CriticalFK.S41 (len bank chainLen afterBead beforeBead pointAt moveStart viewFrom)
open CriticalFK.P291 (cr Nice flat bank_apply bank_atom len_bank crit_local cg_chart)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P432

/-- The right bank before the point 1 is the whole old right bank. -/
theorem edge_one {k : HField} (Hk : Nice k) (HF : Nice (chg 2 hWin (localCoord mv) k)) :
    bank 2 (chg 2 hWin (localCoord mv) k) .right (Ioc 0 1) = len 2 .right k := by
  have hconf : Conf (localCoord mv) hWin hWin := conf_of mv_chart subset_rfl
  obtain ⟨fin, -, -⟩ := chart_fin mv_chart fun h => pole_notMem_half h
  let g : ℝ → ℝ := fun y => y / (1 - y)
  have gpos : ∀ y ∈ Ioo (0 : ℝ) 1, 0 < g y := fun y hy => div_pos hy.1 (by linarith [hy.2])
  have h0 : Ioo (0 : ℝ) 1 ⊆ {0}ᶜ := fun y hy h => by rw [mem_singleton_iff.1 h] at hy; exact lt_irrefl _ hy.1
  have hE : MoT.Anc.EdgeChart (localCoord mv) hWin hWin (Ioo 0 1) {0}ᶜ g := by
    refine ⟨hconf, ⟨isOpen_Ioo, fun y hy => flat.2 y (h0 hy)⟩, fun y hy => ⟨(gpos y hy).ne', ?_⟩⟩
    have t1 : Tendsto (fun z : ℂ => z) (𝓝[H] (y : ℂ)) (𝓝 (y : ℂ)) := tendsto_id.mono_left nhdsWithin_le_nhds
    have t2 : ∀ᶠ z in 𝓝[H] (y : ℂ), z ∈ H := self_mem_nhdsWithin
    have h2 := Lib.N6_6.tendsto_chart (mv_cont.continuousOn (s := closure half)) t1 t2
    rw [mv_real hy.2.ne] at h2
    refine OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 (h2.congr' ?_)
    filter_upwards [t2] with z hz using fin _ hz
  have h1 := (cg_chart flat Hk.cg hE).2 _ subset_rfl measurableSet_Ioo
  rw [crit_local HF.cg isOpen_Ioo h0, Measure.restrict_apply measurableSet_Ioo, inter_self] at h1
  have himg : g '' Ioo 0 1 = Ioi 0 := by
    refine Subset.antisymm (by rintro _ ⟨y, hy, rfl⟩; exact gpos y hy) fun r hr => ?_
    have hr : 0 < r := hr
    refine ⟨r / (1 + r), ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩, ?_⟩
    show r / (1 + r) / (1 - r / (1 + r)) = r
    field_simp; ring
  rw [himg] at h1
  have h2 : bank 2 (chg 2 hWin (localCoord mv) k) .right (Ioc 0 1) = bank 2 (chg 2 hWin (localCoord mv) k) .right (Ioo 0 1) := by
    rw [← Ioo_union_right one_pos]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [bank_atom HF, add_zero])) (measure_mono subset_union_left)
  rw [h2, bank_apply _ _ Ioo_subset_Ioi_self measurableSet_Ioo, right_image, h1, len_right]

theorem view_eq {g : HField} (H : Nice g) (hf : len 2 .left g < ⊤) {v : ℝ} (hv : 0 < v) :
    viewFrom 2 (bank 2 g .left (Ioc 0 v)).toReal g = chg 2 hWin (localCoord (S41.viewSphere v)) g := by
  unfold viewFrom
  rw [point_of H .left hf hv]
  refine S03S2.chg_congr' 2 (V := hWin) (fun z hz => ?_) g
  have hz : 0 < z.im := hz
  have h0 : z ≠ 0 := fun e => by rw [e] at hz; simp at hz
  show _ = value (S41.viewSphere v (pt z))
  rw [view_pt v h0]
  show ((Side.left.sign * v : ℝ) : ℂ) * (1 + z⁻¹) = -(v : ℂ) - v / z
  simp only [Side.sign]; push_cast; field_simp; ring

theorem start_eq {g : HField} (H : Nice g) (hf : len 2 .right g < ⊤) {x : ℝ} (hx : 0 < x) :
    moveStart 2 .right (bank 2 g .right (Ioc 0 x)).toReal g = chg 2 hWin (fun z => z + (x : ℂ)) g := by
  unfold moveStart
  rw [point_of H .right hf hx]
  simp [Side.sign]

variable {G : Set HField}

/-- All that is used of a surface with its trunk. -/
structure Full (G : Set HField) (h : HField) (c : Curve) : Prop extends Fit G h c where
  ev : P291.Even G (h, c)

theorem Full.gd (hG : Ok3 G) {h : HField} {c : Curve} (H : Full G h c) {d : Side → CutData} (hd : S41.IsCut 2 (S41.Cut.raw (h, c)) d) (s : Side) :
    Gd G (d s).out := by
  obtain ⟨-, e1, e2⟩ := H.ev d hd
  refine ⟨fun n p hp => H.even d hd s n p hp, fun t => ?_, H.toFit.diff hd s⟩
  have h1 : ∀ s, chainLen 2 s (d s).out < ⊤ := fun s => by rw [H.toFit.outer_all hG.inv hd s]; exact hG.fin h H.inG s
  cases s <;> cases t
  · exact h1 .left
  · exact e2
  · exact e1 ▸ e2
  · exact h1 .right

theorem Full.tot (hG : Ok3 G) {h : HField} {c : Curve} (H : Full G h c) {d : Side → CutData} (hd : S41.IsCut 2 (S41.Cut.raw (h, c)) d) (s : Side) :
    tl hG s (plainBeads 2 (d s).out) = rl s h := by
  rw [tl_eq hG s (H.gd hG hd s), H.toFit.outer_all hG.inv hd s]; rfl

variable {F : ℝ × Cn × Cn → ℝ≥0∞} {S : HField × Curve → Cn × Cn}

/-- **The two sides agree.** -/
theorem point (hG : Ok3 G) (hS : ∀ h c, Good c → S (h, c) = S41.Cut.sides 2 (h, c)) (M : ℝ) {k : HField} {X c Z : Curve} {p : Piece} {v t t₂ : ℝ}
    (T : Tgt X c Z p v t t₂) (HX : Full G k X) (Hc : Full G (chg 2 hWin (localCoord mv) k) c) (h1 : (1 : ℝ) ∉ c.realTrace)
    (hZ : ∀ h : HField, ∃ d, S41.IsCut 2 (S41.Cut.raw (h, Z)) d) {b : ℝ} (hb : (bank 2 k .left (Ioc 0 1)).toReal = b) :
    pal (Eb hG M F S) (((tl hG .right (S (k, X)).2, b), Z), (S (k, X)).1) = Uc hG M F (S (chg 2 hWin (localCoord mv) k, c), rl .right k) := by
  obtain ⟨dX, hdX⟩ := HX.list
  obtain ⟨dc, hdc⟩ := Hc.list
  have gX := fun s => HX.gd hG hdX s
  have gc := fun s => Hc.gd hG hdc s
  have eX : S (k, X) = (plainBeads 2 (dX .left).out, plainBeads 2 (dX .right).out) := by
    rw [hS _ _ HX.good]
    exact Prod.ext (P291.side_eq (p := (k, X)) HX.good hdX .left) (P291.side_eq (p := (k, X)) HX.good hdX .right)
  have ec : S (chg 2 hWin (localCoord mv) k, c) = (plainBeads 2 (dc .left).out, plainBeads 2 (dc .right).out) := by
    rw [hS _ _ Hc.good]
    exact Prod.ext (P291.side_eq (p := (chg 2 hWin (localCoord mv) k, c)) Hc.good hdc .left)
      (P291.side_eq (p := (chg 2 hWin (localCoord mv) k, c)) Hc.good hdc .right)
  obtain ⟨n, m, n', hn, hm, hn', ⟨v', hv', e1, x, hx, e2, e3, e4⟩, x', hx', e5⟩ := path hG.inv hG.fin T HX.toFit Hc.toFit h1 hdX hdc ((gc .left).fin .right)
  have nk := hG.inv.nice k HX.inG
  have nk' := hG.inv.nice _ Hc.inG
  rw [edge_one nk nk'] at e5
  set hp := fieldAt (dX .left).out n with hhp
  set hr := fieldAt (dc .left).out m with hhr
  set hl := fieldAt (dc .right).out n' with hhl
  have gp : hp ∈ G := (gX .left).at hn
  have gr : hr ∈ G := (gc .left).at hm
  have gl : hl ∈ G := (gc .right).at hn'
  have np := hG.inv.nice _ gp
  have nr := hG.inv.nice _ gr
  have nl := hG.inv.nice _ gl
  -- the mark on the first bead
  have bp := bank_pos np .left hv'
  have bl := bank_lt np .left (hG.fin _ gp .left) hv'
  have b1 : b - tl hG .left (plainBeads 2 (beforeBead (dX .left).out n)) = (bank 2 hp .left (Ioc 0 v')).toReal := by
    rw [(gX .left).before_tl hG, ← hb, ← e1, ENNReal.toReal_add ((gX .left).pre_lt .left n).ne (bl.trans (hG.fin _ gp .left)).ne]; ring
  have b2 : 0 < (bank 2 hp .left (Ioc 0 v')).toReal := ENNReal.toReal_pos bp.ne' (bl.trans (hG.fin _ gp .left)).ne
  have b3 : (bank 2 hp .left (Ioc 0 v')).toReal < rl .left hp := (ENNReal.toReal_lt_toReal (bl.trans (hG.fin _ gp .left)).ne (hG.fin _ gp .left).ne).2 bl
  rw [eX, ec, Eb_val hG M (gX .left) hn ⟨by linarith, by linarith⟩, HX.tot hG hdX .right, b1, view_eq np (hG.fin _ gp .left) hv']
  -- the line
  obtain ⟨dW, hdW⟩ := hZ (chg 2 hWin (localCoord (S41.viewSphere v')) hp)
  have eW : S (chg 2 hWin (localCoord (S41.viewSphere v')) hp, Z) = (plainBeads 2 (dW .left).out, plainBeads 2 (dW .right).out) := by
    rw [hS _ _ T.gZ]
    exact Prod.ext (P291.side_eq (p := (chg 2 hWin (localCoord (S41.viewSphere v')) hp, Z)) T.gZ hdW .left)
      (P291.side_eq (p := (chg 2 hWin (localCoord (S41.viewSphere v')) hp, Z)) T.gZ hdW .right)
  obtain ⟨w1, w2⟩ := e4 dW hdW
  rw [eW, w1, w2]
  -- the second side
  have rp : 0 < rl .right hp := ENNReal.toReal_pos (P291.len_pos np .right).ne' (hG.fin _ gp .right).ne
  have r1 : rl .right hp < rl .right hr := by
    unfold rl; rw [← e2]
    exact (ENNReal.toReal_lt_toReal ((bank_lt nr .right (hG.fin _ gr .right) hx).trans (hG.fin _ gr .right)).ne (hG.fin _ gr .right).ne).2
      (bank_lt nr .right (hG.fin _ gr .right) hx)
  have r2 : tt hG hr (plainBeads 2 (afterBead (dc .left).out m)) (plainBeads 2 (afterBead (dc .right).out n')) = rl .right hp := by
    have h := congrArg ENNReal.toReal e3
    rw [ENNReal.toReal_add (hG.fin _ gp .right).ne (((gc .right).after n').fin .left).ne,
      ENNReal.toReal_add (hG.fin _ gr .right).ne (((gc .left).after m).fin .right).ne] at h
    unfold tt
    rw [tl_eq hG .right ((gc .left).after m), tl_eq hG .left ((gc .right).after n')]
    unfold rl; linarith
  have lp := bank_pos nl .right hx'
  have ll' := bank_lt nl .right (hG.fin _ gl .right) hx'
  have r3 : rl .right k = tl hG .right (plainBeads 2 (beforeBead (dc .right).out n')) + (bank 2 hl .right (Ioc 0 x')).toReal := by
    rw [(gc .right).before_tl hG]
    unfold rl
    rw [← e5, ENNReal.toReal_add ((gc .right).pre_lt .right n').ne (ll'.trans (hG.fin _ gl .right)).ne]
  have r4 : 0 < (bank 2 hl .right (Ioc 0 x')).toReal := ENNReal.toReal_pos lp.ne' (ll'.trans (hG.fin _ gl .right)).ne
  have r5 : (bank 2 hl .right (Ioc 0 x')).toReal < rl .right hl := (ENNReal.toReal_lt_toReal (ll'.trans (hG.fin _ gl .right)).ne (hG.fin _ gl .right).ne).2 ll'
  rw [Uc_val hG M (gc .left) (gc .right) hm hn' ⟨by linarith, by linarith⟩ r2 rp r1]
  have r6 : moveStart 2 .right (rl .right hp) hr = chg 2 hWin (fun z => z + (x : ℂ)) hr := by
    unfold rl; rw [← e2]; exact start_eq nr (hG.fin _ gr .right) hx
  rw [r6, jn_eq _ (((gc .left).after m).cod hG.toOk)]

end CriticalFK.P432
