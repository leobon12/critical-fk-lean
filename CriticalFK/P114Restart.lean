import CriticalFK.P114Lines
import CriticalFK.P114Dead

/-! P114: **the trace after a state in the chart of this state.** It is the image `cv` of the trace `η` of the shifted
driver, also at the times where `η` is real. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P114
open CriticalFK.S05
open P112 (Cht Marks)
open P106 (Gen drv dom)
open QuantumZipper (H fwdMap fwdMapInv fwdHull)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE (RealSwallowAt IsGeneratingTrace)

variable {γ : ℝ} {d : MarkedD} {g : Geometry} {s : ℝ≥0} {a b : ℝ}

/-- The restarted branch, with its trace. -/
theorem restart (hg : Gen g) (r : ℝ≥0) : ∃ g' : Geometry, Gen g' ∧ (∀ t, 0 ≤ t → shiftDrive (drv g) r t = drv g' t) ∧
    ∀ t, g.full (r + t) = extendFrom H (fwdMapInv (drv g) r) (g'.full t) := by
  obtain ⟨η, hη, hF⟩ := restart_full hg.cont hg.zero hg.gen r
  have hcη : Continuous (InteractingSLE.Sec7.shiftNN g.driver r) := by
    unfold InteractingSLE.Sec7.shiftNN; exact (hg.cont.comp (continuous_const.add continuous_id)).sub continuous_const
  have h0η := InteractingSLE.Sec7.shiftNN_zero g.driver r
  refine ⟨⟨η, fun _ => 0, InteractingSLE.Sec7.shiftNN g.driver r, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => none⟩,
    ⟨⟨IGBlueprint.Lib.N38_3Fin.gen_cont hη,
      InteractingSLE.Theorem14.SB.Lx.im_nonneg_of_isGeneratingTrace_top hη hcη.continuousOn h0η⟩, hη.1, hcη, h0η, hη⟩, fun t ht => ?_, hF⟩
  show g.driver ((r : ℝ) + t).toNNReal - g.driver (r : ℝ).toNNReal = g.driver (r + t.toNNReal) - g.driver r
  rw [Real.toNNReal_add r.coe_nonneg ht, Real.toNNReal_coe]

/-- **At the time a point is swallowed as the last one, the trace is at this point.** -/
theorem last_visit (hg : Gen g) (i : Bool) {Y : ℝ} (hY : 0 < Y) {ρ : ℝ≥0} (h : RealSwallowAt (drv g) (sg i * Y) ρ)
    (hal : ∀ y > Y, Alv (drv g) (sg i * y) ρ) : g.full ρ = ((sg i * Y : ℝ) : ℂ) := by
  cases i
  · have h1 : ∀ y : ℝ, sg false * y = y := fun y => by simp [sg]
    simp only [h1] at h hal ⊢
    exact lone_visit (w := g.driver) (η := g.full) hg.cont hg.zero hg.gen hY (ρ := ρ) ⟨h, hal⟩
  · have h1 : ∀ y : ℝ, sg true * y = -y := fun y => by simp [sg]
    simp only [h1] at h hal ⊢
    have hW : (fun s : ℝ => (-g.driver) s.toNNReal) = fun s => -(drv g s) := rfl
    have e : ∀ y t, Alv (fun s => -(drv g s)) y t ↔ Alv (drv g) (-y) t := fun y t => by
      have := alv_neg (W := drv g) (x := -y) (t := t); rwa [neg_neg] at this
    have := lone_visit (w := -g.driver) (η := fun t => InteractingSLE.LP.reflectC (g.full t)) hg.cont.neg (by simp [hg.zero])
      (InteractingSLE.LP.isGeneratingTrace_reflect hg.gen) hY (ρ := ρ) (by
        rw [hW]
        exact ⟨⟨h.1, fun t ht => (e _ _).2 (h.2.1 t ht), fun k => h.2.2 ((e _ _).1 k)⟩, fun y hy => (e _ _).2 (hal y hy)⟩)
    have h2 := congrArg InteractingSLE.LP.reflectC this
    simp only [InteractingSLE.LP.reflectC_reflectC] at h2
    rw [h2]; simp [InteractingSLE.LP.reflectC]

/-- The chart of a state at the real points. -/
theorem tch_real (hd : Marks d) (hg : Gen g) (hA : Aff d g s a b) (y : ℝ) :
    tch d g s (pp (tgt d g s) (a * y + b)) = Ma d (extendFrom H (fwdMapInv (drv g) s) (y : ℂ)) := by
  set F := fwdMapInv (drv g) s with hF
  set P := tch d g s (pp (tgt d g s) (a * y + b)) with hP
  have ht := (tgt_spec hd hg.tame hg.full0 s).1
  have hch := tch_cht hd hg.tame hg.full0 s
  have hne : (𝓝[H] (y : ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (InteractingSLE.closure_H ▸ (show (0 : ℝ) ≤ (y : ℂ).im by simp))
  have h1 : Tendsto (fun z => Ma d (F z)) (𝓝[H] (y : ℂ)) (𝓝 P) := by
    have h2 : Tendsto (fun z : ℂ => tch d g s (tgt d g s * S04.cayley (a * z + b))) (𝓝[H] (y : ℂ)) (𝓝 P) := by
      refine (hch.cont _ (mem_closedBall_zero_iff.2 (pp_norm ht _).le)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hA.lim (tendsto_id.mono_left nhdsWithin_le_nhds), ?_⟩)
      filter_upwards [self_mem_nhdsWithin] with z hz
      have h3 := P106.cayley_bij.mapsTo (show (a : ℂ) * z + b ∈ H by
        show 0 < ((a : ℂ) * z + b).im
        rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]; exact mul_pos hA.pos hz)
      rw [mem_ball_zero_iff] at h3
      rw [mem_closedBall_zero_iff, norm_mul, ht, one_mul]; exact h3.le
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using hA.map z hz
  obtain ⟨C, hC⟩ := QuantumZipper.R18.exists_norm_fwdMapInv_sub_le hg.drv_cont hg.drv_zero s.coe_nonneg
  set K : Set ℂ := Metric.closedBall 0 (‖(y : ℂ)‖ + 1 + C) ∩ {w | 0 ≤ w.im} with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hmem : ∀ᶠ z in 𝓝[H] (y : ℂ), F z ∈ K := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (y : ℂ) one_pos)] with z hz hz'
    refine ⟨mem_closedBall_zero_iff.2 ?_, show 0 ≤ (F z).im from le_of_lt (P106.inv_mem hg s hz).1⟩
    have h2 := hC z hz
    have h3 := norm_sub_norm_le (F z) z
    have h4 := norm_sub_norm_le z (y : ℂ)
    rw [Metric.mem_ball, dist_eq_norm] at hz'
    linarith
  have hcl : ∀ w ∈ K, MapClusterPt w (𝓝[H] (y : ℂ)) F → Ma d w = P := fun w hw hc => by
    obtain ⟨U, hU, hUw⟩ := mapClusterPt_iff_ultrafilter.1 hc
    exact tendsto_nhds_unique ((ma_diff hd hw.2).continuousAt.tendsto.comp hUw) (h1.mono_left hU)
  obtain ⟨w0, hw0, hc0⟩ := hKc.exists_mapClusterPt (le_principal_iff.2 (show K ∈ Filter.map F (𝓝[H] (y : ℂ)) from hmem))
  have hlim : Tendsto F (𝓝[H] (y : ℂ)) (𝓝 w0) := hKc.tendsto_nhds_of_unique_mapClusterPt hmem fun w hw hc =>
    ma_inj hd hw.2 hw0.2 ((hcl w hw hc).trans (hcl w0 hw0 hc0).symm)
  rw [← hcl w0 hw0 hc0]
  congr 1
  exact hlim.limUnder_eq.symm

/-- The restarted trace in the chart. -/
def cv (d : MarkedD) (g g' : Geometry) (s : ℝ≥0) (a b : ℝ) (t : ℝ≥0) : ℂ := tgt d g s * S04.cayley (a * g'.full t + b)

variable {g' : Geometry}

theorem cv_real {t : ℝ≥0} {y : ℝ} (h : g'.full t = y) : cv d g g' s a b t = pp (tgt d g s) (a * y + b) := by
  unfold cv pp; rw [h]; push_cast; rfl

theorem real_or (hg' : Gen g') (t : ℝ≥0) : g'.full t ∈ H ∨ ∃ y : ℝ, g'.full t = y := by
  rcases (hg'.tame.2 t).eq_or_lt with k | k
  · exact Or.inr ⟨(g'.full t).re, Complex.ext rfl (by simpa using k.symm)⟩
  · exact Or.inl k

theorem cv_ball (hd : Marks d) (hg : Gen g) (hA : Aff d g s a b) {t : ℝ≥0} (h : g'.full t ∈ H) : cv d g g' s a b t ∈ Metric.ball (0 : ℂ) 1 := by
  have h3 := P106.cayley_bij.mapsTo (show (a : ℂ) * g'.full t + b ∈ H by
    show 0 < ((a : ℂ) * g'.full t + b).im
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]; exact mul_pos hA.pos h)
  rw [mem_ball_zero_iff] at h3 ⊢
  unfold cv; rw [norm_mul, (tgt_spec hd hg.tame hg.full0 s).1, one_mul]; exact h3

theorem cv_le (hd : Marks d) (hg : Gen g) (hg' : Gen g') (hA : Aff d g s a b) (t : ℝ≥0) : ‖cv d g g' s a b t‖ ≤ 1 := by
  rcases real_or hg' t with h | ⟨y, h⟩
  · exact (mem_ball_zero_iff.1 (cv_ball hd hg hA h)).le
  · rw [cv_real h]; exact (pp_norm (tgt_spec hd hg.tame hg.full0 s).1 _).le

theorem cv_cont (hg' : Gen g') (hA : Aff d g s a b) : Continuous (cv d g g' s a b) := by
  refine continuous_const.mul (continuous_iff_continuousAt.2 fun t => ?_)
  have h1 : ContinuousAt (fun t => (a : ℂ) * g'.full t + b) t := ((continuous_const.mul hg'.tame.1).add continuous_const).continuousAt
  refine ContinuousAt.comp (g := S04.cayley) (f := fun t => (a : ℂ) * g'.full t + b) ?_ h1
  unfold S04.cayley
  refine (continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const) fun h => ?_
  have h2 := congrArg Complex.im h
  have h3 := mul_nonneg hA.pos.le (hg'.tame.2 t)
  simp at h2; linarith

/-- **The chart carries the restarted trace to the trace.** -/
theorem cv_trace (hd : Marks d) (hg : Gen g) (hA : Aff d g s a b) (hg' : Gen g')
    (hF : ∀ t, g.full (s + t) = extendFrom H (fwdMapInv (drv g) s) (g'.full t)) (t : ℝ≥0) :
    tch d g s (cv d g g' s a b t) = parentTrace d g (s + t) := by
  rw [ma_trace hd hg.tame, hF]
  rcases real_or hg' t with h | ⟨y, h⟩
  · have hF' := InteractingSLE.isConformalBijection_fwdMapInv hg.drv_cont hg.drv_zero s.coe_nonneg
    rw [InteractingSLE.extendFrom_H_eq hF'.1.continuousOn h]
    exact hA.map _ h
  · rw [cv_real h, h]; exact tch_real hd hg hA y

/-- What the trace after the state covers in the chart. -/
theorem pre_curve (hd : Marks d) (hg : Gen g) (hA : Aff d g s a b) (hg' : Gen g')
    (hF : ∀ t, g.full (s + t) = extendFrom H (fwdMapInv (drv g) s) (g'.full t)) {ρ : ℝ≥0} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (h : tch d g s z ∈ parentTrace d g '' Ioc s (s + ρ)) : ∃ t ∈ Icc 0 ρ, g'.full t ∈ H ∧ cv d g g' s a b t = z := by
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨t, rfl⟩ := exists_add_of_le hu.1.le
  have hch := tch_cht hd hg.tame hg.full0 s
  rw [← cv_trace hd hg hA hg' hF t] at e
  have hT := hch.bij.mapsTo hz
  rcases real_or hg' t with k | ⟨y, k⟩
  · exact ⟨t, ⟨zero_le, le_of_add_le_add_left hu.2⟩, k, hch.bij.injOn (cv_ball hd hg hA k) hz e⟩
  · rw [← e, cv_real k] at hT
    exact absurd hT (hch.off (pp_norm (tgt_spec hd hg.tame hg.full0 s).1 _))

/-- An open connected set which is cut off from the target exactly at the time `τ` lies in one recorded cut region. -/
theorem region_of (hd : Marks d) (hg : Gen g) (γ : ℝ) {τ : ℝ≥0} {N : Set ℂ} (ho : IsOpen N) (hne : N.Nonempty) (hc : IsPreconnected N)
    (h1 : ∀ u < τ, N ⊆ targetComponent d g u) (h2 : Disjoint N (targetComponent d g τ)) (h3 : N ⊆ complementAt d g τ) :
    ∃ n x, rawCut γ d g n = some x ∧ x.time = τ ∧ N ⊆ bornRegion d g (rationalPoint n) := by
  have hf : P100.Fair g := ⟨hg.tame, hg.full0⟩
  obtain ⟨m, hm⟩ := P112.exists_probe ho hne
  obtain ⟨q, hq⟩ : ∃ q, q = rationalPoint m := ⟨_, rfl⟩
  rw [← hq] at hm
  have hbirth : birthTime d g q = τ := by
    refine le_antisymm (iInf_le_of_le ⟨τ, disjoint_left.1 h2 hm⟩ le_rfl) (le_iInf fun ⟨s, hsq⟩ => ?_)
    by_contra hn
    exact hsq (h1 s (ENNReal.coe_lt_coe.1 (not_le.1 hn)) hm)
  have hbt : (birthTime d g q).toNNReal = τ := by rw [hbirth, ENNReal.toNNReal_coe]
  have hmem : q ∈ bornRegion d g q := mem_connectedComponentIn (by rw [hbt]; exact h3 hm)
  have hcq : P100.Cuts d g q := by
    refine ⟨(h3 hm).1, by rw [hbirth]; exact ENNReal.coe_lt_top, hmem, fun k => ?_⟩
    rw [k, hbt] at hmem
    exact disjoint_left.1 h2 hm hmem
  refine ⟨_, _, hcq.raw hd hf γ, ?_, ?_⟩
  · show (birthTime d g _).toNNReal = τ
    rw [hcq.birth_eq hd hf (hcq.probe hd hf), hbt]
  · rw [hcq.region_eq hd hf (hcq.probe hd hf)]
    exact hc.subset_connectedComponentIn hm (by rw [hbt]; exact h3)

end CriticalFK.P114
