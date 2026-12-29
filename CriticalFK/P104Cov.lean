import CriticalFK.P104Fine

/-! P104: the area and the boundary length of a disk state, from the half-plane field, and their covariance. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal
namespace CriticalFK.P104
open MoT.Anc6 (toStrip ofStrip)
open MoT.For (diskSeed)
open S04
open P88 (moved act autM)
open MoT.S34J1 (lineMob)

/-- The area of the disk with half-plane field `k`, on the unit disk. -/
def AM (γ : ℝ) (k : HField) : Measure ℂ := (ENNReal.ofReal (2 * (2 - γ)))⁻¹ • (qArea γ k).map S04.cayley
/-- The boundary length of the disk with half-plane field `k`, on the unit circle. -/
def LM (γ : ℝ) (k : HField) : Measure ℂ := (halfLength γ k).map P91.bd
def cL (γ : ℝ) : ℝ≥0∞ := ENNReal.ofReal (boundaryScale γ) * (ENNReal.ofReal (gap γ))⁻¹

variable {γ : ℝ} {k : HField}

theorem cA_ne (h : S04.Subcritical γ) : (ENNReal.ofReal (2 * (2 - γ)))⁻¹ ≠ 0 ∧ (ENNReal.ofReal (2 * (2 - γ)))⁻¹ ≠ ⊤ :=
  ⟨ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top, ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (by linarith [h.2])).ne'⟩

theorem cL_ne (h : S04.Subcritical γ) : cL γ ≠ 0 ∧ cL γ ≠ ⊤ := by
  have hg := P90.gap_pos (P90.sub_mem h)
  unfold cL; rw [P91.scale_eq h.2.ne]
  exact ⟨mul_ne_zero (ENNReal.ofReal_pos.2 (P91.scale_pos γ)).ne' (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hg).ne')⟩

theorem meas_cay : Measurable fun x : ℝ => S04.cayley x := P88.measurable_circleMap

theorem half_root (h : S04.Subcritical γ) (H : Fine γ k) : halfLength γ k = cL γ • For.rootLen γ k := by
  have h1 : qLen γ k = Anc.edgeLen γ {0}ᶜ k := (Anc.edgeLen_half γ _ k).symm
  rw [P91.halfLength_eq h.2.ne, h1, S34J1.edge_mono isOpen_compl_singleton (subset_univ _) H.full.1.1, S34J1.rootLen_eq,
    Measure.restrict_eq_self_of_ae_mem]
  · rfl
  · rw [ae_iff]; simpa using H.full.1.2.1 0

theorem LM_eq (h : S04.Subcritical γ) (H : Fine γ k) : LM γ k = cL γ • (For.rootLen γ k).map fun x : ℝ => S04.cayley x := by
  unfold LM
  rw [half_root h H, Measure.map_smul _ P91.measurable_bd.aemeasurable]
  congr 1
  refine Measure.map_congr ?_
  have h0 : For.rootLen γ k {0} = 0 := by rw [S34J1.rootLen_eq]; exact H.full.1.2.1 0
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx => ?_) h0
  by_contra hx0
  exact hx (P91.bd_ne hx0)

theorem fin_AM_aux (H : Fine γ k) (h : S04.Subcritical γ) : IsFiniteMeasure (AM γ k) := ⟨by
  unfold AM
  rw [Measure.smul_apply, Measure.map_apply P88.measurable_cayley MeasurableSet.univ, preimage_univ, smul_eq_mul]
  exact ENNReal.mul_lt_top (cA_ne h).2.lt_top H.fin.lt_top⟩

theorem AM_ne (H : Fine γ k) : AM γ k ≠ 0 := fun h0 => by
  have := congrArg (fun μ : Measure ℂ => μ univ) h0
  unfold AM at this
  simp only [Measure.smul_apply, Measure.map_apply P88.measurable_cayley MeasurableSet.univ, preimage_univ, smul_eq_mul, Measure.coe_zero,
    Pi.zero_apply, mul_eq_zero] at this
  exact this.elim (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) H.pos

theorem AM_ball (γ : ℝ) (k : HField) : AM γ k (Metric.ball 0 1)ᶜ = 0 := by
  unfold AM
  rw [Measure.smul_apply, Measure.map_apply P88.measurable_cayley Metric.isOpen_ball.measurableSet.compl, S13R1.qArea_inter]
  have : S04.cayley ⁻¹' (Metric.ball 0 1)ᶜ ∩ points hWin = ∅ := eq_empty_of_forall_notMem fun z hz =>
    hz.1 (mem_ball_zero_iff.2 (P88.mem_disk.1 (P88.conf_cayley.maps hz.2)))
  rw [this, measure_empty, smul_zero]

/-- The boundary length is a length measure on the circle, of positive total mass. -/
theorem LM_circle (h : S04.Subcritical γ) (H : Fine γ k) :
    0 < (LM γ k univ).toReal ∧ CircleLength (LM γ k) (LM γ k univ).toReal := by
  have hn := H.full.nice (P90.sub_mem h)
  obtain ⟨c0, c1⟩ := cL_ne h
  have hu : LM γ k univ = halfLength γ k univ := by unfold LM; rw [Measure.map_apply P91.measurable_bd MeasurableSet.univ, preimage_univ]
  have hf : halfLength γ k univ ≠ ⊤ := by
    rw [half_root h H, Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_ne_top c1 hn.fin.ne
  have hp : 0 < halfLength γ k univ := by
    rw [half_root h H, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos c0 (hn.diffuse.2 univ Subset.rfl isOpen_univ univ_nonempty).ne'
  rw [hu]
  refine ⟨ENNReal.toReal_pos hp.ne' hf, P91.circleLength_of (fun x => ?_) (fun O hO hne _ => ?_) (ENNReal.ofReal_toReal hf).symm⟩
  · rw [half_root h H, Measure.smul_apply, hn.diffuse.1 x, smul_zero]
  · rw [half_root h H, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos c0 (hn.diffuse.2 O (subset_univ _) hO hne).ne'

/-! ### The state -/

theorem state_area (h : S04.Subcritical γ) {f : StripField} (H : Fine γ (ofStrip γ f)) :
    ((diskState γ f).2.1 : Measure ℂ) = AM γ (ofStrip γ f) := by
  have hγ := P90.sub_mem h
  have := fin_AM_aux H h
  have e : (S04.stripArea γ f).map compactify = AM γ (ofStrip γ f) := by
    have e1 : S04.stripArea γ f = (ENNReal.ofReal (2 * (2 - γ)))⁻¹ • qArea γ f := by unfold S04.stripArea; rw [ite_eq_right h.2.ne]; rfl
    unfold AM
    rw [e1, Measure.map_smul _ P91.measurable_compactify.aemeasurable]
    congr 1
    refine Measure.ext fun B hB => ?_
    rw [Measure.map_apply P91.measurable_compactify hB, Measure.map_apply P88.measurable_cayley hB, S13R1.qArea_inter, S13R1.qArea_inter (ofStrip γ f)]
    have e2 : qArea γ f = qArea γ (chg γ quantumStrip Complex.exp (ofStrip γ f)) := by
      rw [show chg γ quantumStrip Complex.exp (ofStrip γ f) = f from S06P9.toStrip_ofStrip γ f]
    rw [e2, (S03A4.area_chart hγ H.area S06O2.conf_exp).2 _ inter_subset_right
      ((P91.measurable_compactify hB).inter quantumStrip.isOpen.measurableSet)]
    congr 1
    ext w; constructor
    · rintro ⟨z, ⟨hz, hzs⟩, rfl⟩; exact ⟨hz, S06O2.conf_exp.maps hzs⟩
    · rintro ⟨hw, hwH⟩
      have hw1 : w ∈ Complex.exp '' points quantumStrip := by rw [P90.image_exp]; exact hwH
      obtain ⟨z, hz, rfl⟩ := hw1
      exact ⟨z, ⟨hw, hz⟩, rfl⟩
  show (finiteVersion ((S04.stripArea γ f).map compactify) : Measure ℂ) = _
  rw [e, P91.finiteVersion_coe]

theorem state_len (h : S04.Subcritical γ) {f : StripField} (H : Fine γ (ofStrip γ f)) :
    ((diskState γ f).2.2 : Measure ℂ) = LM γ (ofStrip γ f) := by
  have : IsFiniteMeasure ((halfLength γ (chg γ hWin Complex.log f)).map P91.bd) := P91.CircleLength.finite (LM_circle h H).2
  rw [P91.lengthState_eq]
  exact P91.finiteVersion_coe _

/-! ### Covariance -/

theorem AM_cov (h : S04.Subcritical γ) (H : Fine γ k) (g : DiskAut) : (AM γ (moved γ g k)).map (autMap g) = AM γ k := by
  have hγ := P90.sub_mem h
  have hm := P88.measurable_autMap g
  unfold AM
  rw [Measure.map_smul _ hm.aemeasurable, Measure.map_map hm P88.measurable_cayley]
  congr 1
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply (hm.comp P88.measurable_cayley) hB, Measure.map_apply P88.measurable_cayley hB, S13R1.qArea_inter, S13R1.qArea_inter k]
  unfold moved
  rw [(S03A4.area_chart hγ H.area (P88.conf_act g)).2 _ inter_subset_right (((hm.comp P88.measurable_cayley) hB).inter hWin.isOpen.measurableSet)]
  congr 1
  ext w; constructor
  · rintro ⟨z, ⟨hz, hzs⟩, rfl⟩
    exact ⟨by show S04.cayley (act g z) ∈ B; rw [P88.cayley_act hzs]; exact hz, (P88.conf_act g).maps hzs⟩
  · rintro ⟨hw, hwH⟩
    obtain ⟨z, hz, rfl⟩ := (act_onto g).2.surjOn hwH
    exact ⟨z, ⟨by show autMap g (S04.cayley z) ∈ B; rw [← P88.cayley_act hz]; exact hw, hz⟩, rfl⟩

theorem cont_cayley {x : ℝ} : ContinuousAt S04.cayley (x : ℂ) := by
  unfold S04.cayley
  exact (continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const) (P91.den_ne x)

theorem cont_autMap (g : DiskAut) {z : ℂ} (hz : ‖z‖ ≤ 1) : ContinuousAt (autMap g) z := by
  unfold autMap
  exact (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
    (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (P88.one_sub_ne g.2.1 hz)

/-- The rule on the circle: an automorphism in the half-plane chart. -/
theorem edge_rule (g : DiskAut) {p q r s : ℝ} (hg : EqOn (act g) (QuantumZipper.CA.realMobius p q r s) (points hWin)) {y : ℝ} (hy : r * y + s ≠ 0) :
    autMap g (S04.cayley y) = S04.cayley (lineMob p q r s y) := by
  have hy' : (r : ℂ) * (y : ℂ) + s ≠ 0 := by exact_mod_cast hy
  have hv : QuantumZipper.CA.realMobius p q r s (y : ℂ) = ((lineMob p q r s y : ℝ) : ℂ) := by
    unfold QuantumZipper.CA.realMobius lineMob; push_cast; rfl
  have c1 : ContinuousAt (fun w : ℂ => autMap g (S04.cayley w)) (y : ℂ) :=
    ContinuousAt.comp (g := autMap g) (cont_autMap g (P91.cayley_mem y).le) cont_cayley
  have c2 : ContinuousAt (fun w : ℂ => S04.cayley (QuantumZipper.CA.realMobius p q r s w)) (y : ℂ) := by
    refine ContinuousAt.comp (g := S04.cayley) (by rw [hv]; exact cont_cayley) ?_
    unfold QuantumZipper.CA.realMobius
    exact ((continuousAt_const.mul continuousAt_id).add continuousAt_const).div ((continuousAt_const.mul continuousAt_id).add continuousAt_const) hy'
  have hne : (𝓝[points hWin] (y : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_of_tendsto (f := fun n : ℕ => (y : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) (b := atTop) ?_ ?_)
    · have := ((Complex.continuous_ofReal.tendsto _).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const Complex.I
      simpa using this.const_add (y : ℂ)
    · refine .of_forall fun n => ?_
      show 0 < ((y : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I).im
      rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im]; positivity
  have h1 := c1.tendsto.mono_left (nhdsWithin_le_nhds (s := points hWin))
  have h2 := c2.tendsto.mono_left (nhdsWithin_le_nhds (s := points hWin))
  rw [← hv]
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [← hg hw, P88.cayley_act hw]

theorem LM_cov (h : S04.Subcritical γ) (H : Fine γ k) (g : DiskAut) : (LM γ (moved γ g k)).map (autMap g) = LM γ k := by
  have hγ := P90.sub_mem h
  have hm := P88.measurable_autMap g
  have H' : Fine γ (moved γ g k) := H.onto hγ (act_onto g)
  obtain ⟨G, hG⟩ := S03J2.half_eq (act_onto g)
  have hG' : EqOn (act g) (QuantumZipper.CA.realMobius (G 0 0) (G 0 1) (G 1 0) (G 1 1)) (points hWin) := hG
  have hd := S03J2.det_pos G
  set p := G 0 0; set q := G 0 1; set r := G 1 0; set s := G 1 1
  have e1 : For.rootLen γ (moved γ g k) = (For.rootLen γ k).map (lineMob s (-q) (-r) p) := by
    rw [← (H.full.nice hγ).rule p q r s hd]
    congr 1; exact S03S2.chg_congr' γ hG' k
  have ml : Measurable (lineMob s (-q) (-r) p) := S34J1.lineMob_meas _ _ _ _
  rw [LM_eq h H', LM_eq h H, Measure.map_smul _ hm.aemeasurable, e1, Measure.map_map meas_cay ml, Measure.map_map hm (meas_cay.comp ml)]
  congr 1
  refine Measure.map_congr ?_
  have hS : {x : ℝ | -r * x + p = 0}.Subsingleton := fun x hx y hy => by
    have hx' : -r * x + p = 0 := hx
    have hy' : -r * y + p = 0 := hy
    by_cases hr : r = 0
    · rw [hr] at hx' hd; have : p = 0 := by linarith
      rw [this] at hd; simp at hd
    · exact mul_left_cancel₀ hr (by linarith)
  have h0 : For.rootLen γ k {x : ℝ | -r * x + p = 0} = 0 := by
    rcases hS.eq_empty_or_singleton with h1 | ⟨x, h1⟩
    · rw [h1, measure_empty]
    · rw [h1]; exact (H.full.nice hγ).diffuse.1 x
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx => ?_) h0
  by_contra hx0
  refine hx ?_
  obtain ⟨h2, h3⟩ := S34J1.inv_den (p := s) (q := -q) (r := -r) (s := p) (by linarith) hx0
  rw [neg_neg] at h2; rw [neg_neg, neg_neg] at h3
  show autMap g (S04.cayley (lineMob s (-q) (-r) p x)) = S04.cayley x
  rw [edge_rule g hG' h2, h3]

end CriticalFK.P104
