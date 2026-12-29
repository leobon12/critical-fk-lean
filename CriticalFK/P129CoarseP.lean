import CriticalFK.P129Noise
import CriticalFK.P129CoarseW
import CriticalFK.P129Kernels
import CriticalFK.P128Edge
import MoT.S03F2B

/-! The coarse costs of the pinned model have all moments, uniformly in the charge. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric IGBlueprint MoT MoT.Anc
open scoped ENNReal
namespace CriticalFK.P129
open CriticalFK.S06 CriticalFK.S04 CriticalFK.P120

/-- The window of the coarse costs. -/
def W0 : Window := ⟨{z | 1 / 30 < z.im} ∩ Metric.ball ((1 / 2 : ℝ) : ℂ) (19 / 10),
  (isOpen_lt continuous_const Complex.continuous_im).inter Metric.isOpen_ball⟩

theorem W0_conn : IsConnected (points W0) := by
  refine ((convex_halfSpace_im_gt (1 / 30)).inter (convex_ball _ _)).isConnected ⟨hub 0, ?_, ?_⟩
  · show 1 / 30 < (hub 0).im; rw [hub_im]; norm_num
  · have : hub 0 ∈ Vset := (reads_V (B := ∅) (empty_subset _)) |>.hub0 |> fun h => mem_Vset (by rw [hub_im]; norm_num) (by rw [hub_im, hub_re]; norm_num)
    exact this.2

theorem W0_half : W0 ≤ hWin := fun z hz => lt_trans (by norm_num) (show (1 / 30 : ℝ) < z.im from hz.1)
theorem mem_W0 {z : ℂ} (h : 1 / 30 < z.im) (h1 : z ∈ Vset) : z ∈ points W0 := ⟨h, h1.2⟩

theorem W0_bdd : points W0 ⊆ Metric.closedBall 0 3 := fun z hz => by
  have h1 : dist z ((1 / 2 : ℝ) : ℂ) < 19 / 10 := hz.2
  have h2 : dist ((1 / 2 : ℝ) : ℂ) 0 = 1 / 2 := by rw [dist_zero_right, Complex.norm_real]; norm_num
  exact (dist_triangle z _ 0).trans (by linarith)

theorem Bx_V : Bx ⊆ Vset := fun z hz => by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  refine mem_Vset (by linarith) ?_
  nlinarith

theorem read0 : Bx ⊆ points W0 ∧ ann (hub 0) (1 / 4) ⊆ points W0 ∧ ann (hub 1) (1 / 4) ⊆ points W0 ∧
    ∀ x ∈ Icc (-(6 / 10) : ℝ) (6 / 10), ann (boxCenter 0 x) (scale 0) ⊆ points W0 := by
  have hR := reads_V Bx_V
  have hh : ∀ x : ℝ, ∀ w ∈ ann (hub x) (1 / 4), 1 / 30 < w.im := fun x w hw => by
    have := abs_le.1 ((im_close w (hub x)).trans hw.2.le)
    rw [hub_im] at this; linarith [this.1]
  refine ⟨fun z hz => mem_W0 (by linarith [hz.2.2.1]) (Bx_V hz), fun w hw => mem_W0 (hh _ w hw) (hR.hub0 hw),
    fun w hw => mem_W0 (hh _ w hw) (hR.hub1 hw), fun x hx w hw => mem_W0 ?_ (hR.ann 0 x hx hw)⟩
  have h1 := (im_close w (boxCenter 0 x)).trans_lt hw.2
  have h2 := (abs_lt.1 h1).1
  rw [boxCenter_im] at h2
  have := scale_zero_bounds
  linarith [this.1]

theorem Below.coarse0 {D D' : ℂ → ℂ → ℝ≥0∞} {M : ℝ≥0∞} (h : Below (points W0) M D D') (h0 : M ≠ 0) (hM : M ≠ ⊤) :
    coarseIn Bx D ≤ M * coarseIn Bx D' := by
  obtain ⟨r1, r2, r3, r4⟩ := read0
  unfold coarseIn
  rw [mul_add, mul_add, mul_add, Finset.mul_sum]
  refine add_le_add (add_le_add (add_le_add (h.winding h0 hM r2) (h.winding h0 hM r3))
    (h.setCost h0 hM r1 _ _)) (Finset.sum_le_sum fun j hj => ?_)
  simp only [mul_add]
  exact add_le_add (h.winding h0 hM (r4 _ (coarse_range hj))) (h.setCost h0 hM r1 _ _)

/-- The functional. -/
def cT (g : Fld W0) : ℝ≥0∞ := coarseIn Bx (wP W0 (fun _ => 1) g)

theorem aem_cT {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {g : Ω → Fld W0} (hg : Measurable g)
    (H : LocGFF W0 (P.map g)) : AEMeasurable (fun ω => cT (g ω)) P := by
  obtain ⟨h1, h2⟩ := wP_facts (w := fun _ => 1) W0_conn continuousOn_const (fun _ _ => ENNReal.one_ne_top) hg H
  exact aem_coarse (fun x _ y _ => h1 x y) (h2.mono fun ω h => h.2) Bx_open read0.1 read0.2.1 read0.2.2.1 read0.2.2.2

/-! ### The kernels -/

theorem W0_ball : points W0 ⊆ Metric.ball (((200 : ℝ) : ℂ) * Complex.I) (200 - 1 / 100) := fun z hz => by
  have h1 : 1 / 30 < z.im := hz.1
  have h2 := W0_bdd hz
  rw [mem_closedBall_zero_iff] at h2
  have h3 : z.re ^ 2 + z.im ^ 2 ≤ 9 := by
    have : ‖z‖ ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [Complex.sq_norm, Complex.normSq_apply] at this; nlinarith
  rw [Metric.mem_ball, dist_eq_norm, Complex.norm_def, Real.sqrt_lt' (by norm_num), Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  nlinarith

theorem kernel_expn : HasExpn W0 fun z w => S04.pinnedKernel z w - S03F1.pinKer S03F1.kerC S03F1.circ z w := by
  have h1 := (hasExpn_logbar (V := W0) (by norm_num) (by norm_num) W0_ball fun z hz => lt_trans (by norm_num) (show (1 / 30 : ℝ) < z.im from hz.1)).neg
  have hc : Continuous fun z : ℂ => 2 * Real.log (max 4 ‖z‖) - Real.posLog ‖z‖ := by
    refine (continuous_const.mul ?_).sub (Real.continuous_posLog.comp continuous_norm)
    exact (continuous_const.max continuous_norm).log fun z => (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) (le_max_left _ _)).ne'
  refine ((h1.add (hasExpn_bdd hc W0_bdd)).add (hasExpn_const (-(2 * Real.log 4)))).congr fun z _ w _ => ?_
  rw [S03F1.pinKer_circ, S04.pinnedKernel, S03F1.kerH, S03F1.kerC]
  ring

theorem pinned_loc : LocGFF hWin (pinnedLaw.map (restrictField hWin)) := by
  have hW : hWin ≤ (⊤ : Window) := fun _ _ => mem_univ _
  have hh : S03F1.IsFree ⊤ S03F1.kerC S01.wholePlaneLaw id := (S03F1.free_plane_iff measurable_id).2 P40.wholePlaneLaw_normalized.1
  have h1 := S03F1.free_even (P128.free_shift hh (LQGMetric.measurable_circleAvg_left 4 0).neg.aemeasurable)
  have h2 := S03S2.loc_free .half h1
  rw [P95.pinnedLaw_eq, Measure.map_map (Lib.N2_3R.measurable_restrictField hW) P95.measurable_fold]
  refine (congrArg (LocGFF hWin) (congrArg (fun f => Measure.map f S01.wholePlaneLaw) (funext fun h => ?_))).mp h2
  exact (P128.even_top _).symm

theorem ker_mono {U W : Window} {K : ℂ → ℂ → ℝ} (h : S03F1.Ker U K) (hW : W ≤ U) : S03F1.Ker W K := by
  refine ⟨h.symm, fun φ ψ => ?_⟩
  have := h.int (asTest U φ) (asTest U ψ)
  simpa only [S03F1.asTest_apply hW] using this

theorem W0_top : W0 ≤ (⊤ : Window) := fun _ _ => mem_univ _

theorem pinned_W0 : LocGFF W0 (pinnedLaw.map (restrictField W0)) := by
  have := S03S2.loc_rest W0_half pinned_loc
  rw [Measure.map_map (Lib.N2_3R.measurable_restrictField W0_half) (Lib.N2_3R.measurable_restrictField fun _ _ => mem_univ _)] at this
  rwa [show restrictField W0 ∘ restrictField hWin = restrictField (U := (⊤ : Window)) W0 from
    funext fun h => S03S2.rest_rest W0_half (fun _ _ => mem_univ _) h] at this

theorem whole_W0 : LocGFF W0 (S01.wholePlaneLaw.map (restrictField W0)) := by
  have h1 := S03S2.loc_free .plane P93.W_free
  rw [Measure.map_id] at h1
  exact S03S2.loc_rest W0_top h1

theorem cT_whole : ∀ᵐ k ∂S01.wholePlaneLaw, cT (restrictField W0 k) ≤ coarseIn Bx (P125.ext (proxy k)) := by
  have hr := Lib.N2_3R.measurable_restrictField W0_top
  have hD := P124.D4_6_proxy_repaired_of
  have i1 := ae_of_ae_map hr.aemeasurable (P124.localProxy_version.2.1 W0 _ whole_W0 W0_conn)
  have hG := SmallGammaGeodesics.CC.isGFFPlusCont_of_wp P40.wholePlaneLaw_normalized.1
  have i2 := (P124.localProxy_version.1 W0).2 S01.wholePlaneLaw id hG
  have i3 := hD.1.1.length S01.wholePlaneLaw id hG
  filter_upwards [i1, i2, i3] with k h3 h1 h2
  have : Below (points W0) 1 (wP W0 (fun _ => 1) (restrictField W0 k)) (P125.ext (proxy k)) := fun q => by
    have e1 : length (wP W0 (fun _ => 1) (restrictField W0 k)) q.1 0 1 =
      weightedLength (localProxy W0 (restrictField W0 k)) (fun _ => 1) q.1 := length_weighted h3 W0.isOpen continuousOn_const q
    have e2 : weightedLength (localProxy W0 (restrictField W0 k)) (fun _ => 1) q.1 ≤
      1 * length (localProxy W0 (restrictField W0 k)) q.1 0 1 := weightedLength_le_length fun _ _ => le_rfl
    have e3 : length ((proxy k).internal (points W0)) q.1 0 1 = length (P125.ext (proxy k)) q.1 0 1 :=
      P126.length_internal (proxy k) h2 (S := points W0) W0.isOpen (p := q.1) (a := 0) (b := 1) zero_le_one q.1.continuous.continuousOn q.2
    have e4 : length (localProxy W0 (restrictField W0 k)) q.1 0 1 = length ((proxy k).internal (points W0)) q.1 0 1 := by
      refine P126.length_congr fun s hs t ht _ => ?_
      rw [P02.restrictField_eq_restrictTo]
      exact h1 _ (q.2 s hs) _ (q.2 t ht)
    rw [e1, ← e3, ← e4]; exact e2
  have h5 := this.coarse0 one_ne_zero ENNReal.one_ne_top
  rw [one_mul] at h5
  exact h5

/-- The functional has all moments for the pinned field. -/
theorem cT_pinned {p : ℝ} (hp : 0 < p) : ∫⁻ h, cT (restrictField W0 h) ^ p ∂pinnedLaw ≠ ⊤ := by
  have hr := Lib.N2_3R.measurable_restrictField W0_top
  have g1 := P128.pinned_gauss.restrict W0_top
  have g2 := P93.W_gauss.restrict W0_top
  have p1 := g1.prob
  have p2 : IsProbabilityMeasure S01.wholePlaneLaw := g2.prob
  obtain ⟨ι, _, E, hE⟩ := kernel_expn
  obtain ⟨a1, a2, a3⟩ := noisy W0_conn (w := fun _ => 1) continuousOn_const hr pinned_W0 E false
  obtain ⟨-, -, b3⟩ := noisy W0_conn (w := fun _ => 1) continuousOn_const hr whole_W0 E true
  have nz : ∀ a : ℝ, ENNReal.ofReal (Real.exp a) ≠ 0 := fun a => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have pm : IsProbabilityMeasure ((pinnedLaw.prod (noise ι)).map fun p => restrictField W0 p.1 + regular W0 (E.fn false p.2)) :=
    (Measure.isProbabilityMeasure_map_iff a1.aemeasurable).2 inferInstance
  have m3 : AEMeasurable cT ((pinnedLaw.prod (noise ι)).map fun p => restrictField W0 p.1 + regular W0 (E.fn false p.2)) :=
    aem_cT (g := id) measurable_id (by rw [Measure.map_id]; exact a2)
  have l1 : ∀ᵐ p ∂pinnedLaw.prod (noise ι), cT (restrictField W0 p.1) ≤
      ENNReal.ofReal (Real.exp (xi0 * tot E.a p.2)) * cT (restrictField W0 p.1 + regular W0 (E.fn false p.2)) :=
    a3.mono fun q h => h.2.coarse0 (nz _) ENNReal.ofReal_ne_top
  have l2 : ∀ᵐ p ∂S01.wholePlaneLaw.prod (noise ι), cT (restrictField W0 p.1 + regular W0 (E.fn true p.2)) ≤
      ENNReal.ofReal (Real.exp (xi0 * tot E.a p.2)) * cT (restrictField W0 p.1) :=
    b3.mono fun q h => h.1.coarse0 (nz _) ENNReal.ofReal_ne_top
  have hT := transfer E g1 g2 (ker_mono (S03F2.ker_pin S03F1.circ_isPin) W0_top) (fun z hz w hw _ => by rw [hE z hz w hw]; ring) (T := cT) (a := xi0) hp.le
    (aem_cT hr pinned_W0) (aem_cT hr whole_W0) m3 l1 l2
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (fac_ne_top E.nonneg E.summ _) ?_) hT
  refine ne_top_of_le_ne_top (coarse_all.2 p hp) (lintegral_mono_ae ?_)
  exact cT_whole.mono fun k h => ENNReal.rpow_le_rpow h hp.le

end CriticalFK.P129
