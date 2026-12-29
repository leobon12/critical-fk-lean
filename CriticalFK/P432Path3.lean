import CriticalFK.P432Path1
import CriticalFK.P432Path2
import CriticalFK.P432Fit

/-! P432, part 10 (lengths): the trunk side of `p` is the part of the right bank of the cut piece before the point at the time `t₁`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT MoT.Anc MoT.S13C0 MoT.S12E1 MoT.S13C1 MoT.S13G
open IGBlueprint.Lib.N5_3Fin (Good shore shore_cases)
open CriticalFK.P431 (mv mv_inj inv_mv mv_inv mv_half mv_image mv_cont mv_chart mv_pole mv_one mv_real mv_zero mvH view_pole view_zero view_pt)
open CriticalFK.S41 (len bank chainLen)
open CriticalFK.P291 (cr Nice flat bank_apply bank_atom len_bank crit_local cg_chart)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P432

theorem right_image (B : Set ℝ) : (fun x => Side.right.sign * x) '' B = B := by simp [Side.sign]

theorem len_right (h : HField) : len 2 .right h = P291.unit * cr h (Ioi 0) := by
  rw [len_bank, P291.bank_restrict, Measure.restrict_apply_univ, bank_apply _ _ subset_rfl measurableSet_Ioi, right_image]

/-- The chart `z ↦ F(α z + m)`. -/
theorem conf_aff {F : SphereMap} {U : Region} {x y : Sph} (hF : ChordChart F U x y) (hU : U ⊆ half) {α m : ℝ} (hα : 0 < α) :
    Conf (fun z : ℂ => localCoord F ((α : ℂ) * z + m)) hWin hWin := by
  have hc : Conf (fun z : ℂ => (α : ℂ) * z + m) hWin hWin := by
    refine ⟨by fun_prop, fun a _ b _ h => ?_, fun z hz => ?_⟩
    · exact mul_left_cancel₀ (by exact_mod_cast hα.ne') (add_right_cancel h)
    · show 0 < ((α : ℂ) * z + m).im
      have : 0 < z.im := hz
      simp; positivity
  have h1 := conf_of hF hU
  exact ⟨h1.diff.comp hc.diff hc.maps, h1.inj.comp hc.inj hc.maps, h1.maps.comp hc.maps⟩

/-- **A bank segment in the image of the right ray.** `F` maps the segment `(m, 0)` of the left ray by `w ↦ -G(-w)` onto `(-1,0)`; followed by the view this
is the whole right ray. -/
theorem seg_len {hp : HField} (Hp : Nice hp) {Z : Curve} {q : Piece} (hZ : Good Z) (hq : Pc Z .left q) (ha : q.a .right = 0) {v α x : ℝ}
    (hv : 0 < v) (hα : 0 < α) (hx : 0 < x)
    (hone : ∀ g, 0 < g → q.F (realPt (-(α * x))) = realPt (-g) → g = 1)
    (HF : Nice (chg 2 hWin (fun z : ℂ => localCoord (S41.viewSphere v ∘ q.F) ((α : ℂ) * z + ((-(α * x) : ℝ) : ℂ))) hp)) :
    bank 2 (chg 2 hWin (fun z : ℂ => localCoord (S41.viewSphere v ∘ q.F) ((α : ℂ) * z + ((-(α * x) : ℝ) : ℂ))) hp) .right (Ioc 0 x) = len 2 .right hp := by
  obtain ⟨G, hG, mG, cG, eG⟩ := S13O.outer_ray hq
  have eG : ∀ w > 0, q.F (realPt (-w)) = realPt (-G w) := fun w hw => by simpa [Side.sign] using eG w hw
  have hαx : 0 < α * x := mul_pos hα hx
  have G1 : G (α * x) = 1 := hone _ (hG _ hαx) (eG _ hαx)
  have hqs : q.U ⊆ half := (piece_sub hq).trans sdiff_subset
  have C := S16C3A.chart_comp (view_chart hv) pole_notMem_half (hq.2 .left).1 hqs
  have hvs : S41.viewSphere v '' q.U ⊆ half := by rw [← view_image hv]; exact image_mono hqs
  set ψ : ℂ → ℂ := fun z : ℂ => localCoord (S41.viewSphere v ∘ q.F) ((α : ℂ) * z + ((-(α * x) : ℝ) : ℂ)) with hψ
  have hconf : Conf ψ hWin hWin := conf_aff C hvs hα
  have cl : ContinuousOn (S41.viewSphere v ∘ q.F) (closure half) := C.1.2
  obtain ⟨fin, -, -⟩ := chart_fin C fun h => pole_notMem_half (hvs h)
  let g : ℝ → ℝ := fun y => v / G (α * (x - y)) - v
  have hw : ∀ y ∈ Ioo (0 : ℝ) x, 0 < α * (x - y) ∧ α * (x - y) < α * x := fun y hy =>
    ⟨mul_pos hα (by linarith [hy.2]), mul_lt_mul_of_pos_left (by linarith [hy.1]) hα⟩
  have hGy : ∀ y ∈ Ioo (0 : ℝ) x, 0 < G (α * (x - y)) ∧ G (α * (x - y)) < 1 := fun y hy =>
    ⟨hG _ (hw y hy).1, G1 ▸ mG (hw y hy).1 hαx (hw y hy).2⟩
  have gpos : ∀ y ∈ Ioo (0 : ℝ) x, 0 < g y := fun y hy => by
    have := hGy y hy
    have h2 : v < v / G (α * (x - y)) := by rw [lt_div_iff₀ this.1]; nlinarith
    show 0 < v / G (α * (x - y)) - v; linarith
  have hop : IsOpen (Ioo (0 : ℝ) x) := isOpen_Ioo
  have h0 : Ioo (0 : ℝ) x ⊆ {0}ᶜ := fun y hy h => by rw [mem_singleton_iff.1 h] at hy; exact lt_irrefl _ hy.1
  have hE : EdgeChart ψ hWin hWin (Ioo 0 x) {0}ᶜ g := by
    refine ⟨hconf, ⟨hop, fun y hy => flat.2 y (h0 hy)⟩, fun y hy => ⟨(gpos y hy).ne', ?_⟩⟩
    have t1 : Tendsto (fun z : ℂ => (α : ℂ) * z + ((-(α * x) : ℝ) : ℂ)) (𝓝[H] (y : ℂ)) (𝓝 (((α * y + -(α * x) : ℝ)) : ℂ)) := by
      have : ContinuousAt (fun z : ℂ => (α : ℂ) * z + ((-(α * x) : ℝ) : ℂ)) (y : ℂ) := by fun_prop
      have h := this.tendsto
      simp only [← Complex.ofReal_mul, ← Complex.ofReal_add] at h
      exact h.mono_left nhdsWithin_le_nhds
    have t2 : ∀ᶠ z in 𝓝[H] (y : ℂ), (α : ℂ) * z + ((-(α * x) : ℝ) : ℂ) ∈ H := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz : 0 < z.im := hz
      show 0 < ((α : ℂ) * z + ((-(α * x) : ℝ) : ℂ)).im
      simp; positivity
    have h2 := Lib.N6_6.tendsto_chart cl t1 t2
    have h3 : (S41.viewSphere v ∘ q.F) (realPt (α * y + -(α * x))) = realPt (g y) := by
      show S41.viewSphere v (q.F _) = _
      rw [show α * y + -(α * x) = -(α * (x - y)) by ring, eG _ (hw y hy).1, view_real (by linarith [(hGy y hy).1])]
      congr 1
      show -v - v / -G _ = v / G _ - v
      rw [div_neg]; ring
    rw [h3] at h2
    refine OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 (h2.congr' ?_)
    filter_upwards [t2] with z hz using fin _ hz
  have h1 := (cg_chart flat Hp.cg hE).2 _ subset_rfl measurableSet_Ioo
  rw [crit_local HF.cg hop h0, Measure.restrict_apply measurableSet_Ioo, inter_self] at h1
  -- the image is the whole ray
  have himg : g '' Ioo 0 x = Ioi 0 := by
    refine Subset.antisymm (by rintro _ ⟨y, hy, rfl⟩; exact gpos y hy) fun r hr => ?_
    have hr : 0 < r := hr
    have hs : v / (v + r) ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩
    obtain ⟨w₀, hw₀, hw₀', hGw⟩ : ∃ w₀, 0 < w₀ ∧ w₀ < α * x ∧ G w₀ < v / (v + r) := by
      have k1 : Tendsto (fun w : ℝ => q.F (realPt (-w))) (𝓝[>] 0) (𝓝 (q.F (realPt 0))) := by
        refine ((hq.2 .left).1.1.2 _ (real_closed 0)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun w => real_closed _⟩)
        have : Continuous fun w : ℝ => realPt (-w) := S13O.isInducing_realPt.continuous.comp continuous_neg
        have := this.tendsto 0
        rw [neg_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      have k2 : q.F (realPt 0) = realPt 0 := by
        rw [real_zero, (inn hq).1.2.1, show q.a Side.left.opp = 0 from ha]; exact hZ.2.1
      rw [k2] at k1
      have k3 : Tendsto (fun w : ℝ => -G w) (𝓝[>] 0) (𝓝 0) :=
        S13O.isInducing_realPt.tendsto_nhds_iff.2 (k1.congr' (by filter_upwards [self_mem_nhdsWithin] with w hw using eG w hw))
      have k4 := k3.eventually (Ioi_mem_nhds (show -(v / (v + r)) < 0 by linarith [hs.1]))
      obtain ⟨w, hw1, hw2, hw3⟩ := (k4.and ((Ioo_mem_nhdsGT hαx : Ioo (0 : ℝ) (α * x) ∈ 𝓝[>] 0))).exists
      exact ⟨w, hw2, hw3, by have : -(v / (v + r)) < -G w := hw1; linarith⟩
    obtain ⟨w, hw, ew⟩ := intermediate_value_Icc hw₀'.le (cG.mono fun z hz => hw₀.trans_le hz.1) (show v / (v + r) ∈ Icc (G w₀) (G (α * x)) from
      ⟨hGw.le, G1 ▸ hs.2.le⟩)
    have hw1 : w < α * x := lt_of_le_of_ne hw.2 fun h => by rw [h, G1] at ew; exact hs.2.ne ew.symm
    have hw0 : 0 < w := hw₀.trans_le hw.1
    refine ⟨x - w / α, ⟨by rw [sub_pos, div_lt_iff₀ hα]; linarith, by linarith [div_pos hw0 hα]⟩, ?_⟩
    show v / G (α * (x - (x - w / α))) - v = r
    rw [show α * (x - (x - w / α)) = w by field_simp; ring, ew]
    field_simp; ring
  rw [himg] at h1
  have h2 : bank 2 (chg 2 hWin ψ hp) .right (Ioc 0 x) = bank 2 (chg 2 hWin ψ hp) .right (Ioo 0 x) := by
    rw [← Ioo_union_right hx]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [bank_atom HF, add_zero])) (measure_mono subset_union_left)
  rw [h2, bank_apply _ _ Ioo_subset_Ioi_self measurableSet_Ioo, right_image, h1, len_right]

/-- **Everything that is used of the situation of `Q7_target`.** -/
theorem path {G : Set HField} (hG : P291.Inv G) (hf : ∀ h ∈ G, ∀ s, len 2 s h < ⊤) {k : HField} {X c Z : Curve} {p : Piece} {v t t₂ : ℝ}
    (T : Tgt X c Z p v t t₂) (HX : Fit G k X) (Hc : Fit G (chg 2 hWin (localCoord mv) k) c) (h1 : (1 : ℝ) ∉ c.realTrace) {dX dc : Side → CutData}
    (hdX : S41.IsCut 2 (S41.Cut.raw (k, X)) dX) (hdc : S41.IsCut 2 (S41.Cut.raw (chg 2 hWin (localCoord mv) k, c)) dc)
    (hfin : chainLen 2 .right (dc .left).out < ⊤) :
    ∃ n m n' : ℕ, ((dX .left).out n).isSome ∧ ((dc .left).out m).isSome ∧ ((dc .right).out n').isSome ∧
      (∃ v' > 0, pre (dX .left).out .left n + bank 2 (fieldAt (dX .left).out n) .left (Ioc 0 v') = bank 2 k .left (Ioc 0 1) ∧
        ∃ x > 0, bank 2 (fieldAt (dc .left).out m) .right (Ioc 0 x) = len 2 .right (fieldAt (dX .left).out n) ∧
          len 2 .right (fieldAt (dX .left).out n) + chainLen 2 .left (S41.afterBead (dc .right).out n') =
            len 2 .right (fieldAt (dc .left).out m) + chainLen 2 .right (S41.afterBead (dc .left).out m) ∧
          ∀ dW, S41.IsCut 2 (S41.Cut.raw (chg 2 hWin (localCoord (S41.viewSphere v')) (fieldAt (dX .left).out n), Z)) dW →
            plainBeads 2 (dW .left).out = plainBeads 2 (cons' (chg 2 hWin (fun z => z + (x : ℂ)) (fieldAt (dc .left).out m)) (S41.afterBead (dc .left).out m)) ∧
            plainBeads 2 (dW .right).out = plainBeads 2 (S41.afterBead (dc .right).out n')) ∧
      ∃ x' > 0, pre (dc .right).out .right n' + bank 2 (fieldAt (dc .right).out n') .right (Ioc 0 x') =
        bank 2 (chg 2 hWin (localCoord mv) k) .right (Ioc 0 1) := by
  have LX := HX.mine hdX .left
  have LcL := Hc.mine hdc .left
  have LcR := Hc.mine hdc .right
  obtain ⟨n, hn, hnU⟩ := LX.all p T.hp
  obtain ⟨v', T'⟩ := T.rechart (LX.pc n hn) hnU
  obtain ⟨t₁, θ, N, hN⟩ := T'.nest
  obtain ⟨B, hB, hBt, x', hx', ex'⟩ := T'.over_one N hN h1
  obtain ⟨n', hn', hnU'⟩ := LcR.all B hB
  -- the first left piece of `Z`
  have hZ0 : ∃ ε > 0, ∀ r ∈ Ioo (0 : ℝ) ε, Z.run r ∉ shore .left := by
    have h2 : Z.run 0 = realPt 0 := by rw [real_zero]; exact T.gZ.2.1
    have ho : IsOpen ((realPt '' {x : ℝ | x ≤ -1}) ∪ {pole} : Set Sph)ᶜ := by
      have : (realPt '' {x : ℝ | x ≤ -1}) ∪ {pole} = insert pole (realPt '' {x : ℝ | x ≤ -1}) := by rw [union_comm]; rfl
      rw [this]; exact (P431.isClosed_ray isClosed_Iic).isOpen_compl
    have h3 : Z.run 0 ∈ ((realPt '' {x : ℝ | x ≤ -1}) ∪ {pole} : Set Sph)ᶜ := by
      rw [h2]; rintro (⟨x, hx, e⟩ | h)
      · have := real_inj e; have hx : x ≤ -1 := hx; linarith
      · exact real_ne_pole 0 h
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (ho.preimage (N17_2Window.continuous_run Z)) 0 h3
    refine ⟨min ε 1, lt_min hε one_pos, fun r hr hs => ?_⟩
    have hr1 : r < ε := hr.2.trans_le (min_le_left _ _)
    have hr2 : r < 1 := hr.2.trans_le (min_le_right _ _)
    have h4 := hb (show r ∈ Metric.ball 0 ε by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hr.1]; exact hr1)
    rcases shore_cases hs with h5 | ⟨a, ha, h5⟩
    · exact h4 (Or.inr h5)
    · have ha : a ≤ 0 := by simpa [Side.sign] using ha
      rcases ha.eq_or_lt with h6 | h6
      · rw [h6, ← h2] at h5
        exact hr.1.ne' (T.gZ.1 ⟨hr.1.le, hr2.le⟩ ⟨le_rfl, zero_le_one⟩ h5)
      · have := T.off r ⟨hr.1, hr2.le⟩ (-a) (by linarith) (by rw [neg_neg]; exact h5)
        exact h4 (Or.inl ⟨a, by show a ≤ -1; linarith, h5.symm⟩)
  obtain ⟨q₀, hq₀, ha₀⟩ := N.exists_first hZ0
  obtain ⟨pF, hpF, hpFU, -⟩ := N.piece hq₀
  obtain ⟨m, hm, hmU⟩ := LcL.all pF hpF
  have hmU' : ((dc .left).piece m).U = Phi ((dX .left).piece n) v' '' q₀.U := hmU.trans hpFU
  have lk := N.link hq₀ (LcL.pc m hm) hmU'
  obtain ⟨α, x, hα, hx, ex, hch⟩ := N.chart_first hq₀ (LcL.pc m hm) hmU' lk ha₀
  have fa : ((dc .left).piece m).a .right < t₁ := N.first_a hq₀ (LcL.pc m hm) lk ha₀
  -- the field of the cut piece, read from the field of `p`
  have eF : fieldAt (dc .left).out m =
      chg 2 hWin (fun z : ℂ => localCoord (S41.viewSphere v' ∘ q₀.F) ((α : ℂ) * z + ((-(α * x) : ℝ) : ℂ))) (fieldAt (dX .left).out n) := by
    have hqs : q₀.U ⊆ half := N.q_sub hq₀
    have hps : ((dX .left).piece n).U ⊆ half := (piece_sub (LX.pc n hn)).trans sdiff_subset
    have hms : ((dc .left).piece m).U ⊆ half := (piece_sub (LcL.pc m hm)).trans sdiff_subset
    have C := S16C3A.chart_comp (view_chart T'.hv) pole_notMem_half (hq₀.2 .left).1 hqs
    have hvs : S41.viewSphere v' '' q₀.U ⊆ half := by rw [← view_image T'.hv]; exact image_mono hqs
    rw [LcL.fld m hm, LX.fld n hn, chg_comp 2 (conf_of ((LX.pc n hn).2 .left).1 hps) (conf_aff C hvs hα), field_comp mv_chart subset_rfl ((LcL.pc m hm).2 .left).1 hms]
    refine S03S2.chg_congr' 2 (fun z hz => ?_) k
    have hz : 0 < z.im := hz
    have hz' : (α : ℂ) * z + ((-(α * x) : ℝ) : ℂ) ∈ H := by
      show 0 < ((α : ℂ) * z + ((-(α * x) : ℝ) : ℂ)).im
      simp; positivity
    obtain ⟨fin, -, -⟩ := chart_fin C fun h => pole_notMem_half (hvs h)
    show value (mv (((dc .left).piece m).F (pt z))) = value (((dX .left).piece n).F (pt (localCoord (S41.viewSphere v' ∘ q₀.F) _)))
    rw [hch z hz, ← fin _ hz']
    show value (mv (bv (((dX .left).piece n).F (S41.viewSphere v' (q₀.F (pt ((α : ℂ) * (z - x)))))))) = _
    rw [mv_inv]
    congr 4
    push_cast; ring
  have hlenx : bank 2 (fieldAt (dc .left).out m) .right (Ioc 0 x) = len 2 .right (fieldAt (dX .left).out n) := by
    have N1 := hG.nice _ (HX.fieldG hdX hn)
    have N2 := hG.nice _ (Hc.fieldG hdc hm)
    rw [eF] at N2 ⊢
    refine seg_len N1 T.gZ hq₀ ha₀ T'.hv hα hx (fun g hg e => ?_) N2
    refine T'.first_mark N hN (LcL.pc m hm) fa (mul_pos hα hx) hg ?_ e
    -- the chart at the point 0
    have hne : (𝓝[H] ((0 : ℝ) : ℂ)).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ⟨((ε / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩)
      · show 0 < (((ε / 2 : ℝ) : ℂ) * Complex.I).im
        simpa using hε
      · rw [dist_comm, dist_eq_norm, Complex.ofReal_zero, sub_zero, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity)]; linarith
    have t1 : Tendsto (fun z : ℂ => (α : ℂ) * (z - x)) (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝 ((-(α * x) : ℝ) : ℂ)) := by
      have : ContinuousAt (fun z : ℂ => (α : ℂ) * (z - x)) ((0 : ℝ) : ℂ) := by fun_prop
      have h := this.tendsto
      have e : (α : ℂ) * (((0 : ℝ) : ℂ) - x) = ((-(α * x) : ℝ) : ℂ) := by push_cast; ring
      rw [e] at h
      exact h.mono_left nhdsWithin_le_nhds
    have t2 : ∀ᶠ z in 𝓝[H] ((0 : ℝ) : ℂ), (α : ℂ) * (z - x) ∈ H := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz : 0 < z.im := hz
      show 0 < ((α : ℂ) * (z - x)).im
      simp; positivity
    have l1 := Lib.N6_6.tendsto_chart (N.chart_q hq₀).1.2 t1 t2
    have l2 := Lib.N6_6.tendsto_chart ((LcL.pc m hm).2 .left).1.1.2 (tendsto_id.mono_left (nhdsWithin_le_nhds (a := ((0 : ℝ) : ℂ)) (s := H)))
      self_mem_nhdsWithin
    have := tendsto_nhds_unique l1 (l2.congr' (by filter_upwards [self_mem_nhdsWithin] with z hz using hch z hz))
    rw [real_zero] at this
    exact this
  -- the field of the view
  have hview : chg 2 hWin (localCoord (S41.viewSphere v')) (fieldAt (dX .left).out n) = chg 2 hWin (localCoord (Phi ((dX .left).piece n) v'))
      (chg 2 hWin (localCoord mv) k) := by
    have hps : ((dX .left).piece n).U ⊆ half := (piece_sub (LX.pc n hn)).trans sdiff_subset
    rw [LX.fld n hn, field_comp ((LX.pc n hn).2 .left).1 hps (view_chart T'.hv) subset_rfl, field_comp mv_chart subset_rfl N.chart N.sub]
    have e : mv ∘ Phi ((dX .left).piece n) v' = ((dX .left).piece n).F ∘ S41.viewSphere v' := funext fun z => mv_inv _
    rw [e]
  obtain ⟨β, hβ, -, k2, -, -, -⟩ :=
    determined (goodWalls_chord (c := fun _ => c) T.gc.1 (outwards T.gc) _) hB (LcR.pc n' hn') hnU'.symm pole_notMem_half
  refine ⟨n, m, n', hn, hm, hn', ⟨v', T'.hv, ?_, x, hx, hlenx, ?_, fun dW hdW => ?_⟩, β * x', mul_pos hβ hx', ?_⟩
  · refine HX.outer_upto hG hdX hn T'.hv one_pos ?_
    have := T'.hm
    simpa [Side.sign] using this
  · rw [← hlenx]
    refine Hc.split_time hG hdc hf hm hn' hx ?_ hfin
    rw [ex, ← hBt]
    obtain ⟨-, -, -, -, -, -, eb⟩ :=
      determined (goodWalls_chord (c := fun _ => c) T.gc.1 (outwards T.gc) _) (LcR.pc n' hn') hB hnU' pole_notMem_half
    rw [eb]
  · rw [hview] at hdW
    have LWl := lst_of T.gZ (hdW .left)
    have LWr := lst_of T.gZ (hdW .right)
    obtain ⟨j₀, hj₀, ej⟩ := LWl.all q₀ hq₀
    have ea : ((dW .left).piece j₀).a .right = 0 := by
      obtain ⟨-, -, -, -, -, ea, -⟩ :=
        determined (goodWalls_chord (c := fun _ => Z) T.gZ.1 (outwards T.gZ) _) (LWl.pc j₀ hj₀) hq₀ ej pole_notMem_half
      rw [ea]; exact ha₀
    constructor
    · obtain ⟨x₂, hx₂, ex₂, e⟩ := N.list_left LcL LWl hj₀ ea hm (by rw [ej]; exact hmU')
      have : x₂ = x := (inn (LcL.pc m hm)).2.2.2.2.2.1.injOn hx₂ hx (ex₂.trans ex.symm)
      rw [e, this]
    · refine N.list_right LcR LWr hn' ?_
      rw [← hBt]
      obtain ⟨-, -, -, -, -, -, eb⟩ :=
        determined (goodWalls_chord (c := fun _ => c) T.gc.1 (outwards T.gc) _) (LcR.pc n' hn') hB hnU' pole_notMem_half
      rw [eb]
  · refine Hc.outer_upto hG hdc hn' (mul_pos hβ hx') one_pos ?_
    have := (k2 x').symm.trans ex'
    simpa [Side.sign] using this

end CriticalFK.P432
