import CriticalFK.P114Born
import CriticalFK.P100Match

/-! P114: **two real points swallowed at the same time give a recorded cut** at this time, from any time on. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P114
open CriticalFK.S05
open IGBlueprint (value half pt)
open P112 (Marks)
open P106 (Gen drv dom)
open QuantumZipper (H fwdMap fwdMapInv fwdHull)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE (RealSwallowAt)

variable {d : MarkedD} {g : Geometry}

/-- The restarted chain, as a geometry. -/
theorem exists_shift (hg : Gen g) (r : ℝ≥0) : ∃ g' : Geometry, Gen g' ∧ (∀ s, g'.driver s = g.driver (r + s) - g.driver r) ∧
    ∀ t, 0 ≤ t → shiftDrive (drv g) r t = drv g' t := by
  obtain ⟨η, hη⟩ := InteractingSLE.Sec7.Positive.exists_isGeneratingTrace_shiftNN_of_isGeneratingTrace hg.cont hg.zero hg.gen r
  have hc : Continuous (InteractingSLE.Sec7.shiftNN g.driver r) := by
    unfold InteractingSLE.Sec7.shiftNN; exact (hg.cont.comp (continuous_const.add continuous_id)).sub continuous_const
  refine ⟨⟨η, fun _ => 0, InteractingSLE.Sec7.shiftNN g.driver r, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => none⟩, ⟨⟨?_, ?_⟩, ?_, hc, ?_, hη⟩,
    fun s => rfl, fun t ht => ?_⟩
  · exact IGBlueprint.Lib.N38_3Fin.gen_cont hη
  · exact InteractingSLE.Theorem14.SB.Lx.im_nonneg_of_isGeneratingTrace_top hη hc.continuousOn (InteractingSLE.Sec7.shiftNN_zero _ _)
  · exact hη.1
  · exact InteractingSLE.Sec7.shiftNN_zero _ _
  · show g.driver ((r : ℝ) + t).toNNReal - g.driver (r : ℝ).toNNReal = g.driver (r + t.toNNReal) - g.driver r
    rw [Real.toNNReal_add r.coe_nonneg ht, Real.toNNReal_coe]

theorem hull_congr {W V : ℝ → ℝ} (h : ∀ t, 0 ≤ t → W t = V t) (T : ℝ) : fwdHull W T = fwdHull V T :=
  InteractingSLE.fwdHull_congr_drive h T

/-- The trace in the half-plane is in the hull. -/
theorem trace_hull (hg : Gen g) {t s : ℝ≥0} (hts : t ≤ s) (h : g.full t ∈ H) : g.full t ∈ fwdHull (drv g) s := by
  by_contra hn
  obtain ⟨z, -, e⟩ := P106.dom_comp hg s
  have h1 : g.full t ∈ dom g s := ⟨h, hn⟩
  rw [← e] at h1
  exact (connectedComponentIn_subset _ _ h1).2 ⟨t, ⟨zero_le, hts⟩, rfl⟩

/-- A real point which is visited is in the closure of the hull. -/
theorem visit_closure (hg : Gen g) {s : ℝ≥0} (hs : 0 < s) : g.full s ∈ closure (fwdHull (drv g) s) := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have hc := hg.tame.1.continuousAt (x := s)
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.1 hc ε hε
  obtain ⟨u, hu, hus⟩ : ∃ u, u < s ∧ (s : ℝ) - u < δ := by
    refine ⟨s - (min (s / 2) (δ.toNNReal / 2)), ?_, ?_⟩
    · exact tsub_lt_self hs (lt_min (half_pos hs) (half_pos (Real.toNNReal_pos.2 hδ)))
    · rw [NNReal.coe_sub ((min_le_left _ _).trans (half_le_self zero_le)), sub_sub_cancel]
      have : ((min (s / 2) (δ.toNNReal / 2) : ℝ≥0) : ℝ) ≤ δ / 2 := by
        refine (NNReal.coe_le_coe.2 (min_le_right _ _)).trans ?_
        rw [NNReal.coe_div, Real.coe_toNNReal _ hδ.le]; exact le_rfl
      linarith
  obtain ⟨v, hv, him⟩ := IGBlueprint.Lib.N38_3Fin.off_real hg.cont hg.zero hg.gen hu
  refine ⟨g.full v, trace_hull hg hv.2.le him, ?_⟩
  rw [dist_comm]
  refine hb ?_
  have a1 : (u : ℝ) < v := by exact_mod_cast hv.1
  have a2 : (v : ℝ) < s := by exact_mod_cast hv.2
  rw [NNReal.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]; linarith

/-- A half disk around a point between the two is swallowed exactly at the time `ρ`. -/
theorem half_disk (hg : Gen g) (i : Bool) {q q' : ℝ} (hq : 0 < q) (hqq : q < q') {ρ : ℝ≥0}
    (h : RealSwallowAt (drv g) (sg i * q) ρ) (h' : RealSwallowAt (drv g) (sg i * q') ρ) :
    ∃ x : ℝ, ∃ ε > 0, Metric.ball (x : ℂ) ε ∩ H ⊆ fwdHull (drv g) ρ ∧
      ∀ s : ℝ≥0, s < ρ → Disjoint (Metric.ball (x : ℂ) ε ∩ H) (fwdHull (drv g) s) := by
  have hW := hg.drv_cont
  have hW0 := hg.drv_zero
  obtain ⟨y, hy1, hy2, hy3⟩ : ∃ y, q < y ∧ y < q' ∧ g.full ρ ≠ ((sg i * y : ℝ) : ℂ) := by
    by_cases k : g.full ρ = ((sg i * ((2 * q + q') / 3) : ℝ) : ℂ)
    · refine ⟨(q + 2 * q') / 3, by linarith, by linarith, fun k' => ?_⟩
      have := mul_left_cancel₀ (sg_ne i) (Complex.ofReal_injective (k.symm.trans k')); linarith
    · exact ⟨_, by linarith, by linarith, k⟩
  have hy0 : 0 < y := hq.trans hy1
  have hx0 : sg i * y ≠ 0 := mul_ne_zero (sg_ne i) hy0.ne'
  have alive : ∀ s : ℝ≥0, s < ρ → Alv (drv g) (sg i * y) s := fun s hs =>
    alv_mono hW hW0 i s.coe_nonneg hq hy1.le (h.2.1 s ⟨s.coe_nonneg, by exact_mod_cast hs⟩)
  have dead : ¬ Alv (drv g) (sg i * y) ρ := fun k => h'.2.2 (alv_mono hW hW0 i ρ.coe_nonneg hy0 hy2.le k)
  have hK : IsClosed (g.full '' Icc 0 ρ) := (isCompact_Icc.image hg.tame.1).isClosed
  have hnot : ((sg i * y : ℝ) : ℂ) ∉ g.full '' Icc 0 ρ := by
    rintro ⟨s, hs, e⟩
    rcases hs.2.eq_or_lt with k | k
    · rw [k] at e; exact hy3 e
    · rcases eq_or_ne s 0 with rfl | h0
      · rw [hg.full0] at e; exact hx0 (Complex.ofReal_eq_zero.1 e.symm)
      · have h1 := (alv_iff hW hW0 hx0 s.coe_nonneg).1 (alive s k)
        rw [← e] at h1
        exact h1 (visit_closure hg (pos_iff_ne_zero.2 h0))
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hK.isOpen_compl _ hnot
  have hconv : IsPreconnected (Metric.ball ((sg i * y : ℝ) : ℂ) ε ∩ H) :=
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have dich : ∀ s : ℝ≥0, s ≤ ρ → Metric.ball ((sg i * y : ℝ) : ℂ) ε ∩ H ⊆ fwdHull (drv g) s ∨
      Disjoint (Metric.ball ((sg i * y : ℝ) : ℂ) ε ∩ H) (fwdHull (drv g) s) := fun s hs => by
    by_contra hn
    push Not at hn
    obtain ⟨hn1, hn2⟩ := hn
    obtain ⟨z, hz, hzK⟩ := not_subset.1 hn1
    obtain ⟨z', hz', hzK'⟩ := not_disjoint_iff.1 hn2
    have h1 := dom_component hg s (show z ∈ dom g s from ⟨hz.2, hzK⟩)
    have h2 := hconv.subset_connectedComponentIn hz (F := H \ g.full '' Icc 0 s) fun w hw =>
      ⟨hw.2, fun k => hb hw.1 (image_mono (Icc_subset_Icc_right hs) k)⟩
    rw [h1] at h2
    exact (h2 hz').2 hzK'
  refine ⟨sg i * y, ε, hε, (dich ρ le_rfl).resolve_right fun k => ?_, fun s hs => (dich s hs.le).resolve_left fun k => ?_⟩
  · have h1 : ((sg i * y : ℝ) : ℂ) ∈ closure (fwdHull (drv g) ρ) := by
      by_contra h1; exact dead ((alv_iff hW hW0 hx0 ρ.coe_nonneg).2 h1)
    obtain ⟨z, hz, hzd⟩ := Metric.mem_closure_iff.1 h1 ε hε
    exact disjoint_left.1 k ⟨by rwa [Metric.mem_ball, dist_comm], QuantumZipper.fwdHull_mono.2 _ hz⟩ hz
  · refine (alv_iff hW hW0 hx0 s.coe_nonneg).1 (alive s hs) (closure_mono k ?_)
    refine Metric.mem_closure_iff.2 fun δ hδ => ?_
    have hm : 0 < min ε δ / 2 := by positivity
    refine ⟨((sg i * y : ℝ) : ℂ) + (min ε δ / 2 : ℝ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hm.le]
      linarith [min_le_left ε δ]
    · show 0 < (((sg i * y : ℝ) : ℂ) + (min ε δ / 2 : ℝ) * Complex.I).im
      simpa using ⟨hε, hδ⟩
    · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hm.le]
      linarith [min_le_right ε δ]

/-- An open set of points which die exactly at the time `τ` gives a recorded cut. -/
theorem cut_of_open (hd : Marks d) (hg : Gen g) (γ : ℝ) {τ : ℝ≥0} {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty)
    (hUH : U ⊆ fwdHull (drv g) τ) (hal : ∀ s : ℝ≥0, s < τ → Disjoint U (fwdHull (drv g) s)) :
    ∃ n x, rawCut γ d g n = some x ∧ x.time = τ := by
  have hf : P100.Fair g := ⟨hg.tame, hg.full0⟩
  have hUH' : U ⊆ H := hUH.trans (QuantumZipper.fwdHull_mono.2 _)
  have him : IsOpen (Ma d '' U) := QuantumZipper.CA.isOpen_image_of_injOn QuantumZipper.isOpen_H
    (fun z hz => (ma_diff hd (le_of_lt hz)).differentiableWithinAt) (ma_bij hd).injOn hU hUH'
  have hop : IsOpen (Ma d '' U \ {parentTrace d g τ}) := him.sdiff isClosed_singleton
  have hne' : (Ma d '' U \ {parentTrace d g τ}).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hn
    obtain ⟨z, hz⟩ := hne.image (Ma d)
    have : Ma d '' U = {z} := (subset_singleton_iff_eq.1 (hn.trans (by rw [hn hz]))).resolve_left (nonempty_iff_ne_empty.1 ⟨z, hz⟩)
    rw [this] at him
    exact not_isOpen_singleton z him
  obtain ⟨m, hm⟩ := P112.exists_probe hop hne'
  obtain ⟨⟨w, hw, e⟩, hmt⟩ := hm
  have hwH := hUH' hw
  obtain ⟨q, hq⟩ : ∃ q, q = rationalPoint m := ⟨_, rfl⟩
  rw [← hq] at e hmt
  have hbirth : birthTime d g q = τ := by
    refine le_antisymm (iInf_le_of_le ⟨τ, ?_⟩ le_rfl) (le_iInf fun ⟨s, hsq⟩ => ?_)
    · rw [← e, mem_dom_iff hd hg _ hwH]; exact not_not.2 (hUH hw)
    · by_contra hn
      refine hsq ?_
      rw [← e, mem_dom_iff hd hg _ hwH]
      exact disjoint_left.1 (hal s (ENNReal.coe_lt_coe.1 (not_le.1 hn))) hw
  have hbt : (birthTime d g q).toNNReal = τ := by rw [hbirth, ENNReal.toNNReal_coe]
  have hD : q ∈ IGBlueprint.D := by rw [← e]; exact (ma_bij hd).mapsTo hwH
  have hmem : q ∈ bornRegion d g q := by
    refine mem_connectedComponentIn ⟨hD, ?_⟩
    rw [hbt]
    rintro ⟨t, ht, et⟩
    rcases ht.2.eq_or_lt with k | k
    · exact hmt (by rw [← et, k]; rfl)
    · rw [ma_trace hd hg.tame, ← e] at et
      have h1 := ma_inj hd (hg.tame.2 t) (show 0 ≤ w.im from le_of_lt hwH) et
      refine disjoint_left.1 (hal t k) hw ?_
      rw [← h1]; exact trace_hull hg le_rfl (by rw [h1]; exact hwH)
  have hc : P100.Cuts d g q := by
    refine ⟨hD, by rw [hbirth]; exact ENNReal.coe_lt_top, hmem, fun k => ?_⟩
    rw [k, hbt, ← e, mem_dom_iff hd hg _ hwH] at hmem
    exact hmem (hUH hw)
  refine ⟨_, _, hc.raw hd hf γ, ?_⟩
  show (birthTime d g _).toNNReal = τ
  rw [hc.birth_eq hd hf (hc.probe hd hf), hbt]

/-- **Two points swallowed at one time after `r` give a recorded cut at this time.** -/
theorem cut_of_two (hd : Marks d) (hg : Gen g) (γ : ℝ) (r : ℝ≥0) (i : Bool) {q q' : ℝ} (hq : 0 < q) (hqq : q < q') {ρ : ℝ≥0}
    (h : RealSwallowAt (shiftDrive (drv g) r) (sg i * q) ρ) (h' : RealSwallowAt (shiftDrive (drv g) r) (sg i * q') ρ) :
    ∃ n x, rawCut γ d g n = some x ∧ x.time = r + ρ := by
  obtain ⟨g', hg', -, hs⟩ := exists_shift hg r
  have conv : ∀ y : ℝ, RealSwallowAt (shiftDrive (drv g) r) y ρ → RealSwallowAt (drv g') y ρ := fun y hy =>
    ⟨hy.1, fun s hs' => (exists_congr fun v => InteractingSLE.isForwardSol_congr_drive hs).1 (hy.2.1 s hs'),
      fun k => hy.2.2 ((exists_congr fun v => InteractingSLE.isForwardSol_congr_drive hs).2 k)⟩
  obtain ⟨x, ε, hε, h1, h2⟩ := half_disk hg' i hq hqq (conv _ h) (conv _ h')
  have hW := hg.drv_cont
  have hW0 := hg.drv_zero
  have hF := InteractingSLE.isConformalBijection_fwdMapInv hW hW0 r.coe_nonneg
  set B := Metric.ball (x : ℂ) ε ∩ H
  have hBo : IsOpen B := Metric.isOpen_ball.inter QuantumZipper.isOpen_H
  have hmem : ∀ w ∈ B, ∀ u : ℝ≥0, fwdMapInv (drv g) r w ∈ fwdHull (drv g) ((r : ℝ) + u) ↔ w ∈ fwdHull (drv g') u := fun w hw u => by
    rw [InteractingSLE.ZhanGT4.A2ImgEnd.mem_fwdHull_add_iff hW hW0 r.coe_nonneg u.coe_nonneg hw.2, hull_congr hs]
  refine cut_of_open hd hg γ (U := fwdMapInv (drv g) r '' B) ?_ ?_ ?_ ?_
  · exact QuantumZipper.CA.isOpen_image_of_injOn QuantumZipper.isOpen_H hF.1 hF.2.injOn hBo inter_subset_right
  · refine Nonempty.image _ ⟨(x : ℂ) + (ε / 2 : ℝ) * Complex.I, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]
      linarith
    · show 0 < ((x : ℂ) + (ε / 2 : ℝ) * Complex.I).im
      simpa using hε
  · rintro _ ⟨w, hw, rfl⟩
    rw [NNReal.coe_add]; exact (hmem w hw ρ).2 (h1 hw)
  · intro s hsτ
    refine disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ hk
    rcases le_total r s with hrs | hrs
    · obtain ⟨u, rfl⟩ := exists_add_of_le hrs
      rw [NNReal.coe_add] at hk
      exact disjoint_left.1 (h2 u (lt_of_add_lt_add_left hsτ)) hw ((hmem w hw u).1 hk)
    · have hk' := QuantumZipper.fwdHull_mono.1 (by exact_mod_cast hrs : (s : ℝ) ≤ r) hk
      have := (hmem w hw 0).1 (by simpa using hk')
      rw [NNReal.coe_zero, MoT.S22G10.fwdHull_zero hg'.drv_cont] at this
      exact this

end CriticalFK.P114
