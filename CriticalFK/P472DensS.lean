import CriticalFK.P472Dens
import CriticalFK.P472Shift

/-! P472, part 21: how the shift of the field changes the states and the cut disks: the geometry stays, the boundary measures get a density. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P472
open S05 S04
open MoT (chg Conf)
open MoT.Anc6 (ofStrip)
open P104 (LM)
open P114 (kf)
open P112 (Marks)
open P106 (Gen)

variable {d : MarkedD} {g : Geometry} {U : Set ℂ}

/-- The function in the coordinates of the disk. -/
def fh (f : HTest) (w : ℂ) : ℝ := f (uncayley w)

theorem fh_circle (f : HTest) {w : ℂ} (hw : ‖w‖ = 1) : fh f w = 0 := by
  unfold fh
  by_cases h1 : w = 1
  · have : uncayley w = 0 := by rw [h1]; simp [uncayley]
    rw [this]; exact_mod_cast f_real f 0
  · rw [← P114.uncayley_circle hw h1]; exact f_real f _

theorem fh_cont (f : HTest) : ContinuousOn (fh f) (Metric.closedBall 0 1) := by
  intro w hw
  by_cases h1 : w = 1
  · -- near `1` the function vanishes
    subst h1
    obtain ⟨R, hR⟩ := f.hasCompactSupport.isBounded.exists_norm_le
    have hf : ∀ z : ℂ, R < ‖z‖ → f z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun k => absurd (hR z k) (not_le.2 hz)
    have h2 : ∀ᶠ z in 𝓝 (1 : ℂ), fh f z = 0 := by
      have c1 : Tendsto (fun z : ℂ => (max R 0 + 1) * ‖1 - z‖) (𝓝 1) (𝓝 0) := by
        have : Continuous fun z : ℂ => (max R 0 + 1) * ‖1 - z‖ := by fun_prop
        have h := this.tendsto 1; simpa using h
      have c2 : Tendsto (fun z : ℂ => ‖1 + z‖) (𝓝 1) (𝓝 2) := by
        have : Continuous fun z : ℂ => ‖1 + z‖ := by fun_prop
        have h := this.tendsto 1
        have e : ‖(1 : ℂ) + 1‖ = 2 := by norm_num
        rwa [e] at h
      filter_upwards [c1.eventually (gt_mem_nhds one_pos), c2.eventually (lt_mem_nhds one_lt_two)] with z a1 a2
      by_cases hz : z = 1
      · rw [hz]; exact fh_circle f norm_one
      refine hf _ ?_
      have h3 : 0 < ‖1 - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hz))
      unfold uncayley
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, lt_div_iff₀ h3]
      nlinarith [le_max_left R 0, le_max_right R 0]
    exact (continuousAt_const.congr (f := fun _ => (0 : ℝ)) (h2.mono fun z hz => hz.symm)).continuousWithinAt
  · exact (f.continuous.continuousAt.comp (P114.cont_uncayley h1)).continuousWithinAt

/-- One pulled disk. -/
theorem pulled_add (f : HTest) (D : DiskState) {F : ℂ → ℂ} (hF : Conf F dWin dWin) :
    ofStrip 2 (pulledDisk 2 (Td f D) F).1 = ofStrip 2 (pulledDisk 2 D F).1 + regular hWin fun z => fh f (F (S04.cayley z)) := by
  have h0 : ∀ E : DiskState, (pulledDisk 2 E F).1 = chg 2 quantumStrip (F ∘ compactify) (unitField 2 E) := fun _ => rfl
  have h1 : Conf compactify quantumStrip dWin := P88.conf_cayley.comp MoT.S06O2.conf_exp
  have hu : Conf (fun z => Complex.log (uncayley z)) dWin quantumStrip := MoT.S06P9.conf_log.comp P88.conf_uncayley
  have cu : ContinuousOn (fh f) (points dWin) := by rw [P114.ball_disk]; exact (fh_cont f).mono Metric.ball_subset_closedBall
  have e1 : unitField 2 (Td f D) = unitField 2 D + regular dWin (fh f) := by
    show chg 2 dWin _ (D.1 + regular quantumStrip fun z => f (Complex.exp z)) = _
    rw [MoT.S03S2.chg_add 2 hu _ (u := fun z => f (Complex.exp z)) (f.continuous.comp Complex.continuous_exp).continuousOn]
    congr 1
    refine MoT.S03S2.reg_congr fun z hz => ?_
    show f (Complex.exp (Complex.log (uncayley z))) = f (uncayley z)
    rw [Complex.exp_log (MoT.S03S2.half_nz (P88.conf_uncayley.maps hz))]
  have hFc := hF.comp h1
  rw [h0, h0, e1, MoT.S03S2.chg_add 2 hFc _ cu]
  unfold MoT.Anc6.ofStrip
  rw [MoT.S03S2.chg_add 2 MoT.S06P9.conf_log _ (u := fun z => fh f ((F ∘ compactify) z)) (cu.comp hFc.diff.continuousOn hFc.maps)]
  congr 1
  refine MoT.S03S2.reg_congr fun z hz => ?_
  show fh f (F (S04.cayley (Complex.exp (Complex.log z)))) = _
  rw [Complex.exp_log (MoT.S03S2.half_nz hz)]

theorem state_field (f : HTest) (hd : Marks d) (hg : Gen g) (s : ℝ≥0) :
    kf 2 (stateAt 2 (Tj f d) g s) = kf 2 (stateAt 2 d g s) + regular hWin fun z => fh f (P114.tch d g s (S04.cayley z)) :=
  pulled_add f d.1.1 (P114.conf_tch hd hg.tame hg.full0 s)

/-- The integral of the weight over a part of the boundary of a state. -/
theorem state_dens (f : HTest) (hd : Marks d) (hg : Gen g) {s : ℝ≥0} (H : Good4 (kf 2 (stateAt 2 d g s))) (H' : Good4 (kf 2 (stateAt 2 (Tj f d) g s)))
    {T : Set ℂ} (hT : MeasurableSet T) :
    (stateAt 2 (Tj f d) g s).boundary T = ∫⁻ w in T, wt (fun w => fh f (P114.tch d g s w)) w ∂(stateAt 2 d g s).boundary := by
  rw [(fine_boundary4 H).1, (fine_boundary4 H').1]
  have hC := P114.tch_cht hd hg.tame hg.full0 s
  refine dens_on (u := fun w => fh f (P114.tch d g s w)) ((fh_cont f).comp hC.cont fun w hw => ?_) (state_field f hd hg s) H H' hT
  have h1 : P114.tch d g s w ∈ closure (targetComponent d g s) := by rw [← hC.img]; exact mem_image_of_mem _ hw
  have h2 : closure (targetComponent d g s) ⊆ Metric.closedBall 0 1 := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    obtain ⟨z, -, e⟩ := (P112.target_spec hd hg.tame s).1
    rw [e] at hx
    exact Metric.ball_subset_closedBall ((connectedComponentIn_subset _ _ hx : _ ∈ complementAt d g s).1)
  exact h2 h1

/-- The cuts of the shifted sample. -/
theorem raw_shift (f : HTest) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) :
    ∃ x', rawCut 2 (Tj f d) g n = some x' ∧ x'.time = x.time ∧ x'.side = x.side ∧ x'.positive = x.positive ∧ x'.chart = x.chart ∧
      x'.disk.1 = pulledDisk 2 (Td f d.1.1) x.chart ∧ x.disk.1 = pulledDisk 2 d.1.1 x.chart := by
  obtain ⟨h1, h2, rfl⟩ := P100.raw_iff.1 hx
  have h3 : P100.Cuts (Tj f d) g (rationalPoint n) := h1
  refine ⟨_, P100.raw_iff.2 ⟨h3, h2, rfl⟩, rfl, rfl, ?_, rfl, ?_, ?_⟩
  · unfold P100.recd; rfl
  · rw [recd_disk]; rfl
  · rw [recd_disk]; rfl

/-- The boundary measure of a cut disk. -/
theorem child_dens (f : HTest) {x x' : PinchDisk S05.D} (hF : P112.Cht U x.chart) (hU : U ⊆ Metric.ball 0 1)
    (e' : x'.disk.1 = pulledDisk 2 (Td f d.1.1) x.chart) (e : x.disk.1 = pulledDisk 2 d.1.1 x.chart)
    (H : Child4 x) (H' : Child4 x') {T : Set ℂ} (hT : MeasurableSet T) :
    (x'.disk.1.2.2 : Measure ℂ) T = ∫⁻ w in T, wt (fun w => fh f (x.chart w)) w ∂(x.disk.1.2.2 : Measure ℂ) := by
  rw [H.len, H'.len]
  have hc : Conf x.chart dWin dWin := P100.Cht.conf hF hU
  refine dens_on (u := fun w => fh f (x.chart w)) ((fh_cont f).comp hF.cont fun w hw => ?_) ?_ H.good H'.good hT
  · have h1 : x.chart w ∈ closure U := by rw [← hF.img]; exact mem_image_of_mem _ hw
    exact closure_minimal (hU.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall h1
  · unfold kc
    rw [e', e]; exact pulled_add f d.1.1 hc

end CriticalFK.P472
