import CriticalFK.P1194Fourier
import CriticalFK.P1194Family
import IGBlueprint.Lib.N31_1FinN2Ch

/-! P1194: modes of the whole collar of scale `k`, in the distance to the circle
(measured in the scale) and in both plane coordinates. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped Real ENNReal ContDiff
namespace CriticalFK.P1194
open S10 P205 P206 P1168 IGBlueprint.Lib.N79_1Cmn IGBlueprint.QMarkov LQGMetric QuantumZipper

/-- Distance to the circle in the scale `k`; smooth on the whole plane. -/
def depth (k : ℕ) (z : ℂ) : ℝ := (1 - ‖z‖ ^ 2) / sleeveWidth k

theorem depth_smooth (k : ℕ) : ContDiff ℝ ∞ (depth k) :=
  (contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _

/-- The size of the box for the collar number `L`. -/
def side (L : ℕ) : ℝ := 8 * ((L : ℝ) + 1)

theorem side_pos (L : ℕ) : 0 < side L := by unfold side; positivity

theorem eight_le_side (L : ℕ) : 8 ≤ side L := by
  unfold side; linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]

theorem exists_chi (L : ℕ) : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ s, χ s ∈ Icc (0 : ℝ) 1) ∧
    (∀ s ∈ Icc (((L : ℝ) + 1)⁻¹) ((L : ℝ) + 1), χ s = 1) ∧
    ∀ s ∉ Icc ((2 * ((L : ℝ) + 1))⁻¹) (2 * ((L : ℝ) + 1)), χ s = 0 := by
  have hL : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  obtain ⟨χ, h2, h3, h4⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ ℝ)
    (s := (Ioo ((2 * ((L : ℝ) + 1))⁻¹) (2 * ((L : ℝ) + 1)))ᶜ)
    (t := Icc (((L : ℝ) + 1)⁻¹) ((L : ℝ) + 1)) isOpen_Ioo.isClosed_compl isClosed_Icc
    (disjoint_left.2 fun s hs hs' => hs ⟨by
      refine lt_of_lt_of_le ?_ hs'.1
      exact inv_strictAnti₀ hL (by linarith), by linarith [hs'.2]⟩)
  exact ⟨χ, χ.contMDiff.contDiff, h4, fun s hs => h3.self_of_nhdsSet s hs,
    fun s hs => h2.self_of_nhdsSet s fun h => hs ⟨h.1.le, h.2.le⟩⟩

def chi (L : ℕ) : ℝ → ℝ := (exists_chi L).choose

theorem chi_smooth (L : ℕ) : ContDiff ℝ ∞ (chi L) := (exists_chi L).choose_spec.1
theorem chi_mem (L : ℕ) (s : ℝ) : chi L s ∈ Icc (0 : ℝ) 1 := (exists_chi L).choose_spec.2.1 s
theorem chi_one {L : ℕ} {s : ℝ} (h : s ∈ Icc (((L : ℝ) + 1)⁻¹) ((L : ℝ) + 1)) : chi L s = 1 :=
  (exists_chi L).choose_spec.2.2.1 s h
theorem chi_zero {L : ℕ} {s : ℝ}
    (h : s ∉ Icc ((2 * ((L : ℝ) + 1))⁻¹) (2 * ((L : ℝ) + 1))) : chi L s = 0 :=
  (exists_chi L).choose_spec.2.2.2 s h

/-- The three coordinates of a point of the collar, scaled into the box. -/
def pos (L k : ℕ) (z : ℂ) : Fin 3 → ℝ :=
  ![depth k z / side L, z.re / side L, z.im / side L]

theorem pos_smooth (L k : ℕ) (i : Fin 3) : ContDiff ℝ ∞ fun z => pos L k z i := by
  fin_cases i
  · exact (depth_smooth k).div_const _
  · exact Complex.reCLM.contDiff.div_const _
  · exact Complex.imCLM.contDiff.div_const _

/-- The amplitude of all modes. -/
def amp (L k : ℕ) (z : ℂ) : ℝ := (sleeveWidth k)⁻¹ * chi L (depth k z)

theorem amp_smooth (L k : ℕ) : ContDiff ℝ ∞ (amp L k) :=
  contDiff_const.mul ((chi_smooth L).comp (depth_smooth k))

def modeF (L k : ℕ) (q : Freq) (b : Bool) (z : ℂ) : ℝ :=
  amp L k z * partL b (Complex.exp (phase q (pos L k z) * Complex.I))

theorem phase_smooth (L k : ℕ) (q : Freq) : ContDiff ℝ ∞ fun z => phase q (pos L k z) :=
  contDiff_const.mul (ContDiff.sum fun i _ => contDiff_const.mul (pos_smooth L k i))

theorem modeF_smooth (L k : ℕ) (q : Freq) (b : Bool) : ContDiff ℝ ∞ (modeF L k q b) := by
  refine (amp_smooth L k).mul ((partL b).contDiff.comp ?_)
  exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp (phase_smooth L k q)).mul
    contDiff_const)

/-- The compact collar. -/
def collar (L k : ℕ) : Set ℂ :=
  {z | depth k z ∈ Icc ((2 * ((L : ℝ) + 1))⁻¹) (2 * ((L : ℝ) + 1))}

theorem norm_of_depth {k : ℕ} {z : ℂ} (h : 0 < depth k z) : ‖z‖ < 1 := by
  have h1 : 0 < 1 - ‖z‖ ^ 2 := by
    by_contra hn
    exact absurd h (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) (width_pos k).le))
  nlinarith [norm_nonneg z]

theorem collar_ball (L k : ℕ) : collar L k ⊆ ball 0 1 := fun z hz =>
  mem_ball_zero_iff.2 (norm_of_depth (k := k) (lt_of_lt_of_le (by positivity) hz.1))

theorem collar_compact (L k : ℕ) : IsCompact (collar L k) :=
  (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    (isClosed_Icc.preimage (depth_smooth k).continuous)
    ((collar_ball L k).trans ball_subset_closedBall)

theorem amp_off {L k : ℕ} {z : ℂ} (hz : z ∉ collar L k) : amp L k z = 0 := by
  rw [amp, chi_zero hz, mul_zero]

theorem modeF_off {L k : ℕ} {z : ℂ} (hz : z ∉ collar L k) (q : Freq) (b : Bool) :
    modeF L k q b z = 0 := by rw [modeF, amp_off hz, zero_mul]

def modeD (L k : ℕ) (q : Freq) (b : Bool) : Test dWin := asTest dWin (modeF L k q b)

/-- A smooth function which vanishes off a compact part of the disc is a test. -/
theorem disc_test {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) {K : Set ℂ} (hK : IsCompact K)
    (hKb : K ⊆ ball 0 1) (h0 : ∀ z ∉ K, f z = 0) : ⇑(asTest dWin f) = f := by
  have hs : tsupport f ⊆ K :=
    closure_minimal (fun z h => by_contra fun h' => h (h0 z h')) hK.isClosed
  exact asTest_coe hf (hK.of_isClosed_subset (isClosed_tsupport _) hs)
    (by rw [points_dWin]; exact hs.trans hKb)

theorem modeD_coe (L k : ℕ) (q : Freq) (b : Bool) : ⇑(modeD L k q b) = modeF L k q b :=
  disc_test (modeF_smooth L k q b) (collar_compact L k) (collar_ball L k)
    fun _ hz => modeF_off hz q b

theorem modeF_le (L k : ℕ) (q : Freq) (b : Bool) (z : ℂ) :
    |modeF L k q b z| ≤ (sleeveWidth k)⁻¹ := by
  have hw := inv_nonneg.2 (width_pos k).le
  rw [modeF, amp, abs_mul, abs_mul, abs_of_nonneg hw, abs_of_nonneg (chi_mem L _).1, mul_assoc]
  refine mul_le_of_le_one_right hw
    ((mul_le_of_le_one_left (abs_nonneg _) (chi_mem L _).2).trans ?_)
  exact (partL_le b _).trans (Complex.norm_exp_ofReal_mul_I _).le

theorem disc_chart : Chart dWin id := by
  refine ⟨Lib.N31_1Fin.dwin_adm, differentiableOn_id, injOn_id _, ?_, 1 / 2, by norm_num,
    by norm_num, fun z hz => ⟨z, ?_, rfl⟩⟩
  · rw [points_dWin]; exact fun z hz => hz
  · rw [points_dWin]; exact mem_ball_zero_iff.2 hz.2

theorem pull_id {f : ℂ → ℝ} (h0 : ∀ z ∉ ball (0 : ℂ) 1, f z = 0) : pull dWin id f = f := by
  funext z
  unfold pull
  by_cases hz : z ∈ points dWin
  · rw [indicator_of_mem hz]; simp
  · rw [indicator_of_notMem hz, h0 z (by rwa [points_dWin] at hz)]

theorem collar_rim (L : ℕ) : ∀ᶠ k in atTop, collar L k ⊆ rim (4 * ((L : ℝ) + 1) * sleeveWidth k) := by
  have hL : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have ht : Tendsto (fun k => 4 * ((L : ℝ) + 1) * sleeveWidth k) atTop (𝓝 0) := by
    simpa using width_tendsto.const_mul (4 * ((L : ℝ) + 1))
  filter_upwards [ht.eventually_lt_const zero_lt_one] with k hk z hz
  have hw := width_pos k
  have hz1 := mem_ball_zero_iff.1 (collar_ball L k hz)
  refine ⟨?_, hz1⟩
  have h1 : 1 - ‖z‖ ^ 2 ≤ 2 * ((L : ℝ) + 1) * sleeveWidth k := (div_le_iff₀ hw).1 hz.2
  set t := 4 * ((L : ℝ) + 1) * sleeveWidth k with htd
  have ht0 : 0 < t := by positivity
  have h2 : 1 - t / 2 ≤ ‖z‖ ^ 2 := by rw [htd]; linarith
  have h3 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have h4 : Real.exp (-t) ≤ (1 + t)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by positivity) h3
  refine h4.trans_lt ?_
  have h5 : ‖z‖ ^ 2 ≤ ‖z‖ := by nlinarith [norm_nonneg z]
  refine lt_of_lt_of_le ?_ (h2.trans h5)
  rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
  nlinarith

theorem mode_cov (L : ℕ) : ∀ᶠ k in atTop, ∀ (q : Freq) (b : Bool),
    zeroGFFTestCov dWin (modeD L k q b) (modeD L k q b) ≤
      (64 * π ^ 2 * ((L : ℝ) + 1) ^ 3) * (1 / 2) ^ k := by
  filter_upwards [collar_rim L] with k hk q b
  have hw := width_pos k
  have hpull : ⇑(modeD L k q b) = pull dWin id (modeF L k q b) := by
    rw [modeD_coe, pull_id fun z hz => modeF_off (fun h => hz (collar_ball L k h)) q b]
  refine (cov_rim disc_chart (t := 4 * ((L : ℝ) + 1) * sleeveWidth k) (by positivity) ?_
    (inv_nonneg.2 hw.le) (fun z hz => modeF_off (fun h => hz (hk h)) q b)
    (modeF_le L k q b) hpull).trans_eq ?_
  · rw [image_id, points_dWin]
    exact fun z hz => mem_ball_zero_iff.2 hz.2
  · have e : (sleeveWidth k)⁻¹ ^ 2 * ((4 * ((L : ℝ) + 1) * sleeveWidth k) ^ 2 *
        (4 * ((L : ℝ) + 1) * sleeveWidth k * (2 * π)) * (2 * π)) =
        256 * π ^ 2 * ((L : ℝ) + 1) ^ 3 * sleeveWidth k := by
      field_simp
      ring
    rw [e, sleeveWidth_eq]
    ring

/-- The event: all modes of all collars are small, up to a power of the frequency. -/
def Event (c : ℝ) (g : Fld dWin) : Prop :=
  ∀ L j : ℕ, ∃ N : ℕ, ∀ k ≥ N, ∀ (q : Freq) (b : Bool),
    |g (modeD L k q b) - ∫ z, c * modeD L k q b z| ≤ ((j : ℝ) + 1)⁻¹ * wt q ^ 3

theorem measurable_event : MeasurableSet {p : ℝ × Fld dWin | Event p.1 p.2} := by
  unfold Event
  simp only [ofPred_forall, ofPred_exists]
  refine MeasurableSet.iInter fun L => MeasurableSet.iInter fun j => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun q =>
    MeasurableSet.iInter fun b => ?_
  simp only [integral_const_mul]
  exact measurableSet_le (continuous_abs.measurable.comp
    (((measurable_distOn_apply _).comp measurable_snd).sub (measurable_fst.mul_const _)))
    measurable_const

theorem ae_event (c : ℝ) : ∀ᵐ g ∂gffLaw dWin (fun _ => c), Event c g := by
  refine ae_all_iff.2 fun L => ?_
  have hs : Summable fun p : Freq × Bool => ((wt p.1 ^ 3) ^ 2)⁻¹ := by
    have h2 := summable_wt.mul_of_nonneg (g := fun _ : Bool => (1 : ℝ)) (Summable.of_finite)
      (fun q => by have := wt_pos q; positivity) (fun _ => zero_le_one)
    refine h2.congr fun p => ?_
    rw [mul_one, ← pow_mul]
  filter_upwards [uniform_family (c := fun _ => c) Lib.N31_1Fin.dwin_adm
    ((locallyIntegrable_const c).locallyIntegrableOn _)
    (fun k (p : Freq × Bool) => modeD L k p.1 p.2) (fun p => wt p.1 ^ 3)
    (fun p => pow_pos (wt_pos _) 3) hs (A := 64 * π ^ 2 * ((L : ℝ) + 1) ^ 3) (by positivity)
    ((mode_cov L).mono fun k hk p => hk p.1 p.2)] with g hg j
  obtain ⟨s, hs0, hs⟩ := hg
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hs.and (hs0.eventually_lt_const (show (0 : ℝ) < ((j : ℝ) + 1)⁻¹ by positivity)))
  refine ⟨N, fun k hk q b => ((hN k hk).1 (q, b)).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (hN k hk).2.le (pow_pos (wt_pos q) 3).le

end CriticalFK.P1194
