import CriticalFK.P100Same
import CriticalFK.P110Dom
import CriticalFK.P110Shift
import CriticalFK.P106Unique

/-! The remaining disk read through ONE explicit chart, the Loewner inverse in the logarithmic
coordinate: this gives the recorded state, the remaining strip, and the change under automorphisms. -/
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P100
open CriticalFK.S05
open MoT.Anc6 (ofStrip toStrip)
open S04 (DiskAut autMap uncayley compactify)
open P112 (Cht)
open P88 (moved)
open P106 (Gen drv dom)
open QuantumZipper (fwdMapInv)

variable {γ : ℝ} {d d' : MarkedD} {g g' : Geometry} {s : ℝ≥0}

/-- the parent chart -/
def pc (d : MarkedD) (w : ℂ) : ℂ := P110.Mo d.1.2 (P101.mid d.1.2 d.2) w
/-- the chart of the remaining component on the half-plane -/
def hc (d : MarkedD) (g : Geometry) (s : ℝ≥0) (w : ℂ) : ℂ := pc d (fwdMapInv (drv g) s w)
/-- the remaining disk as a strip field -/
def rest (γ : ℝ) (d : MarkedD) (g : Geometry) (s : ℝ≥0) : S04.StripField :=
  chg γ quantumStrip (fun u => hc d g s (Complex.exp u)) (unitField γ d.1.1)
/-- the recorded remaining disk with its two marks -/
def state (γ : ℝ) (d : MarkedD) (g : Geometry) (s : ℝ≥0) : MarkedD := ((stateAt γ d g s).disk, (stateAt γ d g s).target)

theorem ball_eq : points dWin = Metric.ball (0 : ℂ) 1 := P104.ptsD

theorem hc_bij (hd : P112.Marks d) (hg : Gen g) (s : ℝ≥0) : BijOn (hc d g s) QuantumZipper.H (targetComponent d g s) := by
  rw [P110.target_dom hd hg]
  have hm := P101.mid_im hd.1 hd.2.1 hd.2.2
  have h1 : BijOn (pc d) QuantumZipper.H IGBlueprint.D := P110.mo_bij hd.1 (P101.mid_norm _ _) hm
  have h2 : BijOn (fwdMapInv (drv g) s) QuantumZipper.H (dom g s) := by
    refine ⟨fun z hz => P106.inv_mem hg s hz, fun z hz w hw e => ?_, fun z hz => ?_⟩
    · rw [← QuantumZipper.RS.fwdMap_fwdMapInv hg.drv_cont hg.drv_zero s.coe_nonneg hz, e,
        QuantumZipper.RS.fwdMap_fwdMapInv hg.drv_cont hg.drv_zero s.coe_nonneg hw]
    · exact ⟨_, (P106.fwd_bij hg s).mapsTo hz, Lib.N5_4Fin.fwdMapInv_fwdMap hg.drv_cont hg.drv_zero s.coe_nonneg hz⟩
  exact ((h1.injOn.mono sdiff_subset).bijOn_image).comp h2

theorem hc_diff (hd : P112.Marks d) (hg : Gen g) (s : ℝ≥0) : DifferentiableOn ℂ (hc d g s) QuantumZipper.H := by
  have hm := P101.mid_im hd.1 hd.2.1 hd.2.2
  intro z hz
  have h1 := QuantumZipper.RS.differentiableOn_fwdMapInv hg.drv_cont hg.drv_zero s.coe_nonneg z hz
  exact (P110.mo_cont hm (le_of_lt (P106.inv_mem hg s hz).1)).comp_differentiableWithinAt z h1

theorem target_chart (hd : P112.Marks d) (hg : Gen g) (s : ℝ≥0) :
    Cht (targetComponent d g s) (componentChart (targetComponent d g s)) := by
  refine P112.comp_chart (P103.pathTo d hg.tame s) ?_ (by rw [P103.range_pathTo]; exact (P112.target_spec hd hg.tame s).1)
  show ‖parentTrace d g (0 * _)‖ = 1
  rw [zero_mul]; exact P112.trace_zero hd hg.tame hg.full0

/-- the selected chart is the explicit one up to an automorphism of the disk -/
theorem chart_theta (hd : P112.Marks d) (hg : Gen g) (s : ℝ≥0) : ∃ θ : DiskAut, ∀ w ∈ QuantumZipper.H,
    componentChart (targetComponent d g s) (autMap θ (S04.cayley w)) = hc d g s w := by
  have h := target_chart hd hg s
  have hF : IsComponentChart (targetComponent d g s) (componentChart (targetComponent d g s)) := ⟨h.diff, h.bij⟩
  have hb := hc_bij hd hg s
  have hu : MapsTo uncayley (Metric.ball 0 1) QuantumZipper.H := fun z hz => P88.conf_uncayley.maps (P88.mem_disk.2 (mem_ball_zero_iff.1 hz))
  have hd1 : DifferentiableOn ℂ (fun z => inverseChart (componentChart (targetComponent d g s)) (hc d g s (uncayley z))) (Metric.ball 0 1) := by
    refine (P104.inverse_diff hF).comp ((hc_diff hd hg s).comp ?_ hu) fun z hz => hb.mapsTo (hu hz)
    have := P88.conf_uncayley.diff
    rwa [ball_eq] at this
  have hinv : ∀ z ∈ Metric.ball (0 : ℂ) 1, inverseChart (componentChart (targetComponent d g s)) (hc d g s (uncayley z)) ∈ Metric.ball (0 : ℂ) 1 ∧
      componentChart (targetComponent d g s) (inverseChart (componentChart (targetComponent d g s)) (hc d g s (uncayley z))) = hc d g s (uncayley z) :=
    fun z hz => P112.inv_spec hF (hb.mapsTo (hu hz))
  have hb2 : BijOn (fun z => inverseChart (componentChart (targetComponent d g s)) (hc d g s (uncayley z))) (Metric.ball 0 1) (Metric.ball 0 1) := by
    refine ⟨fun z hz => (hinv z hz).1, fun z hz w hw e => ?_, fun p hp => ?_⟩
    · have e1 : hc d g s (uncayley z) = hc d g s (uncayley w) := by
        rw [← (hinv z hz).2, ← (hinv w hw).2]; exact congrArg _ e
      have e2 := hb.injOn (hu hz) (hu hw) e1
      rw [← P88.cayley_uncayley (P88.ne_one_of (mem_ball_zero_iff.1 hz)), e2, P88.cayley_uncayley (P88.ne_one_of (mem_ball_zero_iff.1 hw))]
    · obtain ⟨w, hw, e⟩ := hb.surjOn (h.bij.mapsTo hp)
      have hz : S04.cayley w ∈ Metric.ball (0 : ℂ) 1 := P106.cayley_bij.mapsTo hw
      refine ⟨_, hz, h.bij.injOn (hinv _ hz).1 hp ?_⟩
      rw [(hinv _ hz).2, P101.uncayley_cayley (le_of_lt hw), e]
  obtain ⟨θ, hθ⟩ := exists_aut_ball hd1 hb2
  refine ⟨θ, fun w hw => ?_⟩
  have hz : S04.cayley w ∈ Metric.ball (0 : ℂ) 1 := P106.cayley_bij.mapsTo hw
  have h1 : inverseChart (componentChart (targetComponent d g s)) (hc d g s (uncayley (S04.cayley w))) = autMap θ (S04.cayley w) := hθ hz
  rw [← h1, (hinv _ hz).2, P101.uncayley_cayley (le_of_lt hw)]

/-! ### The two marks -/

theorem pc_tgt (hd : P112.Marks d) : d.1.2 * P101.mid d.1.2 d.2 ^ 2 = d.2 := P101.mid_sq hd.1 hd.2.1

theorem hc_far (hd : P112.Marks d) (hg : Gen g) (s : ℝ≥0) :
    Tendsto (fun n : ℕ => hc d g s (((n : ℝ) + 1 : ℝ) * Complex.I)) atTop (𝓝 d.2) := by
  obtain ⟨C, hC⟩ := QuantumZipper.R18.exists_norm_fwdMapInv_sub_le hg.drv_cont hg.drv_zero s.coe_nonneg
  have h1 := P110.mo_infty (x := d.1.2) (m := P101.mid d.1.2 d.2)
  rw [pc_tgt hd] at h1
  refine h1.comp (tendsto_norm_atTop_iff_cobounded.1 ?_)
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) - C) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine tendsto_atTop_mono (fun n => ?_) h2
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hH : (((n : ℝ) + 1 : ℝ) * Complex.I : ℂ) ∈ QuantumZipper.H := show 0 < Complex.im _ by simpa using hp
  have h3 := hC _ hH
  have h4 := norm_sub_norm_le (((n : ℝ) + 1 : ℝ) * Complex.I : ℂ) (fwdMapInv (drv g) s (((n : ℝ) + 1 : ℝ) * Complex.I))
  rw [norm_sub_rev] at h4
  have h5 : ‖(((n : ℝ) + 1 : ℝ) * Complex.I : ℂ)‖ = (n : ℝ) + 1 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hp.le]
  linarith

theorem cayley_zero : S04.cayley 0 = -1 := by unfold S04.cayley; simp

theorem cayley_far : Tendsto (fun n : ℕ => S04.cayley (((n : ℝ) + 1 : ℝ) * Complex.I)) atTop (𝓝 1) := by
  have h1 := P110.mo_infty (x := -1) (m := Complex.I)
  rw [show (-1 : ℂ) * Complex.I ^ 2 = 1 by simp] at h1
  have h2 : Tendsto (fun n : ℕ => (((n : ℝ) + 1 : ℝ) * Complex.I : ℂ)) atTop (Bornology.cobounded ℂ) := by
    refine tendsto_norm_atTop_iff_cobounded.1 ?_
    refine (tendsto_atTop_add_const_right _ (1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))).congr fun n => ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine (h1.comp h2).congr fun n => ?_
  exact P106.cayley_mo (by simp; positivity)

theorem cayley_inside {w : ℂ} (hw : w ∈ QuantumZipper.H) : ‖S04.cayley w‖ < 1 := mem_ball_zero_iff.1 (P106.cayley_bij.mapsTo hw)

/-- The target of the state. -/
theorem state_target (hd : P112.Marks d) (hg : Gen g) (s : ℝ≥0) {θ : DiskAut} (hθ : ∀ w ∈ QuantumZipper.H,
    componentChart (targetComponent d g s) (autMap θ (S04.cayley w)) = hc d g s w) : (state γ d g s).2 = autMap θ 1 := by
  have h := target_chart hd hg s
  set f := componentChart (targetComponent d g s) with hf
  have hcont : ContinuousOn (fun z => f (autMap θ z)) (Metric.closedBall 0 1) :=
    h.cont.comp (aut_cont θ) fun z hz => mem_closedBall_zero_iff.2 (aut_le θ (mem_closedBall_zero_iff.1 hz))
  have one : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have hH : ∀ n : ℕ, (((n : ℝ) + 1 : ℝ) * Complex.I : ℂ) ∈ QuantumZipper.H := fun n =>
    show 0 < Complex.im _ by simp; positivity
  have e1 : f (autMap θ 1) = d.2 := by
    have h2 : Tendsto (fun n : ℕ => S04.cayley (((n : ℝ) + 1 : ℝ) * Complex.I)) atTop (𝓝[Metric.closedBall 0 1] 1) :=
      tendsto_nhdsWithin_iff.2 ⟨cayley_far, Eventually.of_forall fun n => mem_closedBall_zero_iff.2 (cayley_inside (hH n)).le⟩
    exact tendsto_nhds_unique (((hcont 1 one).tendsto.comp h2).congr fun n => hθ _ (hH n)) (hc_far hd hg s)
  -- the target is hit once
  have uni : ∀ v : ℂ, ‖v‖ = 1 → f v = d.2 → v = autMap θ 1 := by
    intro v hv hfv
    set z := autMap (P88.autI θ) v with hz
    have hz1 : ‖z‖ = 1 := P88.autMap_circle _ hv
    have hzv : autMap θ z = v := aut_right θ hv.le
    by_contra hne
    have hz2 : z ≠ 1 := fun e => hne (by rw [← hzv, e])
    obtain ⟨C, hC⟩ := QuantumZipper.R18.exists_norm_fwdMapInv_sub_le hg.drv_cont hg.drv_zero s.coe_nonneg
    have hm := P101.mid_im hd.1 hd.2.1 hd.2.2
    -- points of the disk near `z`
    have hcl : z ∈ closure (Metric.ball (0 : ℂ) 1) := by rw [closure_ball _ one_ne_zero]; simp [hz1]
    obtain ⟨w, hw, hwz⟩ := mem_closure_iff_seq_limit.1 hcl
    have hwu : ∀ n, uncayley (w n) ∈ QuantumZipper.H := fun n => P88.conf_uncayley.maps (P88.mem_disk.2 (mem_ball_zero_iff.1 (hw n)))
    have huc : ContinuousAt uncayley z := by
      unfold uncayley
      exact (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div (continuousAt_const.sub continuousAt_id)
        (sub_ne_zero.2 (Ne.symm hz2))
    have hlim : Tendsto (fun n => hc d g s (uncayley (w n))) atTop (𝓝 d.2) := by
      have h2 : Tendsto w atTop (𝓝[Metric.closedBall 0 1] z) :=
        tendsto_nhdsWithin_iff.2 ⟨hwz, Eventually.of_forall fun n => Metric.ball_subset_closedBall (hw n)⟩
      have h3 := (hcont z (mem_closedBall_zero_iff.2 hz1.le)).tendsto.comp h2
      rw [hzv, hfv] at h3
      refine h3.congr fun n => ?_
      show f (autMap θ (w n)) = _
      rw [← hθ _ (hwu n), P88.cayley_uncayley (P88.ne_one_of (mem_ball_zero_iff.1 (hw n)))]
    -- but the inverse images stay bounded
    set R := ‖uncayley z‖ + 1 + C
    have hb : ∀ᶠ n in atTop, fwdMapInv (drv g) s (uncayley (w n)) ∈ Metric.closedBall 0 R ∩ {p : ℂ | 0 ≤ p.im} := by
      have h4 : ∀ᶠ n in atTop, ‖uncayley (w n)‖ < ‖uncayley z‖ + 1 :=
        ((huc.tendsto.comp hwz).norm).eventually (gt_mem_nhds (lt_add_one _))
      filter_upwards [h4] with n hn
      refine ⟨mem_closedBall_zero_iff.2 ?_, le_of_lt (show 0 < Complex.im _ from (P106.inv_mem hg s (hwu n)).1)⟩
      have h5 := hC _ (hwu n)
      have h6 := norm_le_norm_add_norm_sub' (fwdMapInv (drv g) s (uncayley (w n))) (uncayley (w n))
      simp only [R]; linarith
    have hK : IsCompact (Metric.closedBall (0 : ℂ) R ∩ {p : ℂ | 0 ≤ p.im}) :=
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
    have hKc : IsClosed (pc d '' (Metric.closedBall (0 : ℂ) R ∩ {p : ℂ | 0 ≤ p.im})) :=
      (hK.image_of_continuousOn fun p hp => (P110.mo_cont hm hp.2).continuousAt.continuousWithinAt).isClosed
    obtain ⟨p, hp, hpe⟩ := hKc.mem_of_tendsto hlim (hb.mono fun n hn => mem_image_of_mem _ hn)
    exact P110.mo_ne hd.1 (P101.mid_norm _ _) hm hp.2 (hpe.trans (pc_tgt hd).symm)
  obtain ⟨p1, p2⟩ := P112.prime_spec h ⟨_, P88.autMap_circle θ (by simp), e1⟩
  exact uni _ p1 p2

theorem parent_value (hd : P112.Marks d) {z : ℂ} (hz : 0 ≤ z.im) : value (parentChart d (pt z)) = pc d z := by
  have h1 := P101.unitChart_eq (d := d) hd.1 hd.2.1 hd.2.2 hz
  unfold unitParentChart at h1
  rwa [ite_eq_right (P101.cayley_ne_one _), P101.uncayley_cayley hz] at h1

/-- The source of the state. -/
theorem state_source (hd : P112.Marks d) (hg : Gen g) (s : ℝ≥0) {θ : DiskAut} (hθ : ∀ w ∈ QuantumZipper.H,
    componentChart (targetComponent d g s) (autMap θ (S04.cayley w)) = hc d g s w) : (state γ d g s).1.2 = autMap θ (-1) := by
  have h := target_chart hd hg s
  have hF : IsComponentChart (targetComponent d g s) (componentChart (targetComponent d g s)) := ⟨h.diff, h.bij⟩
  have hH : ∀ n : ℕ, Complex.I / ((n : ℂ) + 1) ∈ QuantumZipper.H := fun n => by
    show 0 < Complex.im _
    rw [show Complex.I / ((n : ℂ) + 1) = ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]; positivity
  have e : ∀ n : ℕ, inverseChart (componentChart (targetComponent d g s)) (value (parentChart d (pt (fwdMapInv
      (fun u => g.driver u.toNNReal) s (Complex.I / ((n : ℂ) + 1)))))) = autMap θ (S04.cayley (Complex.I / ((n : ℂ) + 1))) := fun n => by
    have h1 : 0 < (fwdMapInv (drv g) s (Complex.I / ((n : ℂ) + 1))).im := (P106.inv_mem hg s (hH n)).1
    rw [show (fun u => g.driver u.toNNReal) = drv g from rfl, parent_value hd h1.le]
    have h2 := P112.inv_spec hF ((hc_bij hd hg s).mapsTo (hH n))
    refine h.bij.injOn h2.1 (aut_ball θ (P106.cayley_bij.mapsTo (hH n))) ?_
    exact h2.2.trans (hθ _ (hH n)).symm
  show limUnder atTop _ = _
  simp only [e]
  refine Tendsto.limUnder_eq ?_
  have h3 : Tendsto (fun n : ℕ => S04.cayley (Complex.I / ((n : ℂ) + 1))) atTop (𝓝[Metric.closedBall 0 1] (-1)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => mem_closedBall_zero_iff.2 (cayley_inside (hH n)).le⟩
    have h4 : Tendsto (fun n : ℕ => Complex.I / ((n : ℂ) + 1)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).const_mul Complex.I
      simpa [mul_one_div, div_eq_mul_inv] using this
    have h5 : ContinuousAt S04.cayley 0 := by
      unfold S04.cayley
      exact (continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const) (by simp)
    have h6 := h5.tendsto.comp h4
    rwa [cayley_zero] at h6
  exact ((aut_cont θ) (-1) (by simp)).tendsto.comp h3

/-! ### The field -/

theorem hc_conf (hd : P112.Marks d) (hg : Gen g) (s : ℝ≥0) : Conf (hc d g s) hWin dWin := by
  refine ⟨hc_diff hd hg s, (hc_bij hd hg s).injOn, fun z hz => ?_⟩
  rw [ball_eq]
  exact target_sub _ _ hd ⟨hg.tame, hg.full0⟩ _ ((hc_bij hd hg s).mapsTo hz)

theorem rest_conf (hd : P112.Marks d) (hg : Gen g) (s : ℝ≥0) : Conf (fun u => hc d g s (Complex.exp u)) quantumStrip dWin :=
  (hc_conf hd hg s).comp S06O2.conf_exp

theorem conf_strip' : Conf (fun z => Complex.log (uncayley z)) dWin quantumStrip := P104.conf_strip

theorem rest_unit (hd : P112.Marks d) (hg : Gen g) (s : ℝ≥0) {θ : DiskAut} (hθ : ∀ w ∈ QuantumZipper.H,
    componentChart (targetComponent d g s) (autMap θ (S04.cayley w)) = hc d g s w) :
    unitField γ (S04.diskState γ (rest γ d g s)) = chg γ dWin (autMap θ) (unitField γ (state γ d g s).1.1) := by
  have h := target_chart hd hg s
  have hU : targetComponent d g s ⊆ IGBlueprint.D := target_sub _ _ hd ⟨hg.tame, hg.full0⟩ _
  show chg γ dWin (fun z => Complex.log (uncayley z)) (rest γ d g s) = chg γ dWin (autMap θ) (unitField γ (pulledDisk γ d.1.1 (componentChart (targetComponent d g s))))
  rw [P104.unit_pulled γ d.1.1 (Cht.conf h hU), chg_comp γ (Cht.conf h hU) (P88.conf_aut θ)]
  unfold rest
  rw [chg_comp γ (rest_conf hd hg s) conf_strip']
  refine S03S2.chg_congr' γ (fun z hz => ?_) _
  have hu : uncayley z ∈ QuantumZipper.H := P88.conf_uncayley.maps hz
  show hc d g s (Complex.exp (Complex.log (uncayley z))) = componentChart (targetComponent d g s) (autMap θ z)
  rw [P106.exp_log hu, ← hθ _ hu, P88.cayley_uncayley (P88.ne_one_of (P88.mem_disk.1 hz))]

theorem hc_strip (h : S04.StripField) (hg : Gen g) (s : ℝ≥0) {w : ℂ} (hw : w ∈ QuantumZipper.H) :
    hc (fieldParent h) g s w = S04.cayley (fwdMapInv (drv g) s w) := by
  unfold hc pc
  rw [show P101.mid (fieldParent h).1.2 (fieldParent h).2 = Complex.I from P106.mid_strip]
  exact P106.cayley_mo (le_of_lt (show 0 < Complex.im _ from (P106.inv_mem hg s hw).1))

theorem strip_marks (h : S04.StripField) : P112.Marks (fieldParent h) :=
  ⟨show ‖(-1 : ℂ)‖ = 1 by simp, show ‖(1 : ℂ)‖ = 1 by simp, show (-1 : ℂ) ≠ 1 by norm_num⟩

/-- For a strip parent the explicit field is the remaining strip. -/
theorem rest_strip (h : S04.StripField) (hg : Gen g) (t : ℝ≥0) :
    rest γ (fieldParent h) g (completeAt γ (fieldParent h) g t) = remainingStrip γ h g t := by
  unfold rest remainingStrip
  show chg γ quantumStrip _ (chg γ dWin (fun z => Complex.log (uncayley z)) h) = _
  rw [chg_comp γ conf_strip' (rest_conf (strip_marks h) hg _)]
  refine S03S2.chg_congr' γ (fun u hu => ?_) _
  have hw := P106.exp_mem hu
  rw [P106.tailChart_eq γ h hg t hu]
  show Complex.log (uncayley (hc _ g _ (Complex.exp u))) = _
  rw [hc_strip h hg _ hw, P101.uncayley_cayley (le_of_lt (show 0 < Complex.im _ from (P106.inv_mem hg _ hw).1))]
  rfl

theorem drv_scale {c : ℝ≥0} (k : Scaled c g g') : drv g' = fun r => drv g (Real.sqrt c ^ 2 * r) / Real.sqrt c := by
  funext r
  have hc0 : (0 : ℝ) ≤ c := c.coe_nonneg
  unfold drv
  rw [k.driver, Real.sq_sqrt hc0, Real.toNNReal_mul hc0, Real.toNNReal_coe]

/-- **Under a move the explicit field is translated.** -/
theorem rest_cov {A : DiskAut} {c : ℝ≥0} (k : Cov γ A c d d') (sc : Scaled c g g') (hg : Gen g) (hg' : Gen g') (s : ℝ≥0) :
    rest γ d' g' s = P110.tra γ (Real.log (Real.sqrt c)) (rest γ d g (c * s)) := by
  have hsq : 0 < Real.sqrt c := Real.sqrt_pos.2 (by exact_mod_cast sc.pos)
  unfold rest P110.tra
  rw [k.field, chg_comp γ (P88.conf_aut A) (rest_conf k.marks' hg' s), chg_comp γ (rest_conf k.marks hg (c * s)) (P110.conf_tra _)]
  refine S03S2.chg_congr' γ (fun u hu => ?_) _
  have hw := P106.exp_mem hu
  show autMap A (hc d' g' s (Complex.exp u)) = hc d g (c * s) (Complex.exp (u + (Real.log (Real.sqrt c) : ℝ)))
  have h1 := k.chart _ (le_of_lt (show 0 < Complex.im _ from (P106.inv_mem hg' s hw).1))
  unfold hc pc
  rw [h1]
  congr 1
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hsq, mul_comm (Complex.exp u), drv_scale sc,
    QuantumZipper.RS.fwdMapInv_scale hg.drv_cont hg.drv_zero hsq s.coe_nonneg hw, Real.sq_sqrt c.coe_nonneg, NNReal.coe_mul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hsq.ne')]

/-! ### Invariant functions of the remaining disk -/

/-- a strip field as a disk with the marks at its two ends -/
def ends (γ : ℝ) (h : S04.StripField) : MarkedD := ((S04.diskState γ h, -1), 1)

/-- **The recorded state is the explicit strip field.** -/
theorem state_rest (h : Subcritical γ) {B : Set HField} (hB : Nice γ B) (hd : P112.Marks d) (hg : Gen g) (s : ℝ≥0)
    (hr : ofStrip γ (rest γ d g s) ∈ B) {V : Type} {F : MarkedD → V} (hF : MarkInvariant γ F) :
    F (state γ d g s) = F (ends γ (rest γ d g s)) := by
  obtain ⟨θ, hθ⟩ := chart_theta hd hg s
  have e1 := state_target (γ := γ) hd hg s hθ
  have e2 := state_source (γ := γ) hd hg s hθ
  have e3 := rest_unit (γ := γ) hd hg s hθ
  obtain ⟨F0, hF0⟩ : ∃ f, (state γ d g s).1.1 = S04.diskState γ f := ⟨_, rfl⟩
  rw [hF0] at e3
  -- the state is good too
  have hgood : ofStrip γ F0 ∈ B := by
    have e4 : unitField γ (S04.diskState γ F0) = chg γ dWin (autMap (P88.autI θ)) (unitField γ (S04.diskState γ (rest γ d g s))) := by
      rw [e3, chg_comp γ (P88.conf_aut θ) (P88.conf_aut _)]
      refine ((S03S2.chg_congr' γ (g := id) (fun z hz => ?_) _).trans (chg_id γ _)).symm
      exact aut_right θ (P88.mem_disk.1 hz).le
    have e5 : ofStrip γ F0 = moved γ (P88.autI θ) (ofStrip γ (rest γ d g s)) := moved_unit γ _ e4
    rw [e5]; exact hB.inv _ _ hr
  have key := mark_corr h hB hgood e3 (p' := -1) (q' := 1) (by simp) e2.symm (by simp) e1.symm hF
  rw [show state γ d g s = ((S04.diskState γ F0, (state γ d g s).1.2), (state γ d g s).2) by rw [← hF0]]
  exact key

end CriticalFK.P100
#print axioms CriticalFK.P100.rest_cov
#print axioms CriticalFK.P100.state_rest
