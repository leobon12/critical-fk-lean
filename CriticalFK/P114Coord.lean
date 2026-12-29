import CriticalFK.P114Run
import CriticalFK.P114Arc
import CriticalFK.P114Flow
import CriticalFK.P106Unique
import CriticalFK.P88Fields
import CriticalFK.P110Rel
import IGBlueprint.Lib.N1_1Aut
import QuantumZipper.Proofs.Thm18.R18RTMaskNeg

/-! P114: the chart of a state in the coordinates of the half-plane. The tip is at a real point `b`,
the target at infinity. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal NNReal
namespace CriticalFK.P114
open CriticalFK.S05
open P112 (Cht Marks)
open P106 (Gen drv dom)
open QuantumZipper (fwdMap fwdMapInv fwdHull)

variable {d : MarkedD} {g : Geometry}

/-- The parent chart on the half-plane. -/
def Ma (d : MarkedD) : ℂ → ℂ := P110.Mo d.1.2 (P101.mid d.1.2 d.2)

section Basic
variable (hd : Marks d)
include hd

theorem ma_chart {z : ℂ} (hz : 0 ≤ z.im) : value (parentChart d (pt z)) = Ma d z := by
  have := P101.unitChart_eq hd.1 hd.2.1 hd.2.2 hz
  unfold unitParentChart at this
  rwa [ite_eq_right (P101.cayley_ne_one _), P101.uncayley_cayley hz] at this

theorem ma_bij : BijOn (Ma d) QuantumZipper.H (Metric.ball 0 1) :=
  P110.mo_bij hd.1 (P101.mid_norm _ _) (P101.mid_im hd.1 hd.2.1 hd.2.2)

theorem ma_inj : InjOn (Ma d) {z | 0 ≤ z.im} := P110.mo_inj hd.1 (P101.mid_norm _ _) (P101.mid_im hd.1 hd.2.1 hd.2.2)

theorem ma_diff {z : ℂ} (hz : 0 ≤ z.im) : DifferentiableAt ℂ (Ma d) z := P110.mo_cont (P101.mid_im hd.1 hd.2.1 hd.2.2) hz

theorem ma_real (x : ℝ) : ‖Ma d x‖ = 1 :=
  P110.mo_real hd.1 (P101.mid_norm _ _) (P101.mid_im hd.1 hd.2.1 hd.2.2) (Complex.ofReal_im x)

theorem ma_infty : Tendsto (Ma d) (Bornology.cobounded ℂ) (𝓝 d.2) := by
  have := P110.mo_infty (x := d.1.2) (m := P101.mid d.1.2 d.2)
  rwa [P101.mid_sq hd.1 hd.2.1] at this

theorem ma_trace (hg : P103.Tame g) (s : ℝ≥0) : parentTrace d g s = Ma d (g.full s) := P112.trace_eq hd hg s

/-- The complement of the trace. -/
theorem compl_ma (hg : P103.Tame g) (s : ℝ≥0) :
    complementAt d g s = Ma d '' (QuantumZipper.H \ g.full '' Icc 0 s) := by
  have he : parentTrace d g '' Icc 0 s = Ma d '' (g.full '' Icc 0 s) := by
    rw [image_image]; exact image_congr fun t _ => ma_trace hd hg t
  unfold complementAt
  rw [he]
  ext w
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨z, hz, rfl⟩ := (ma_bij hd).surjOn h1
    exact ⟨z, ⟨hz, fun h3 => h2 (mem_image_of_mem _ h3)⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hn⟩, rfl⟩
    refine ⟨(ma_bij hd).mapsTo hz, ?_⟩
    rintro ⟨_, ⟨t, ht, rfl⟩, he⟩
    exact hn ⟨t, ht, ma_inj hd (hg.2 t) (show 0 ≤ z.im from le_of_lt hz) he⟩

end Basic

theorem iy_mem {y : ℝ} (hy : 0 < y) : (y : ℂ) * Complex.I ∈ QuantumZipper.H := by
  show 0 < ((y : ℂ) * Complex.I).im
  simpa using hy

theorem iy_infty : Tendsto (fun y : ℝ => (y : ℂ) * Complex.I) atTop (Bornology.cobounded ℂ) := by
  refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_abs_atTop_atTop.congr fun x => ?_)
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem dom_component (hg : Gen g) (s : ℝ≥0) {z : ℂ} (hz : z ∈ dom g s) :
    connectedComponentIn (QuantumZipper.H \ g.full '' Icc 0 s) z = dom g s := by
  obtain ⟨z0, -, he⟩ := P106.dom_comp hg s
  rw [← he] at hz ⊢
  exact (connectedComponentIn_eq hz).symm

/-- **The target component** for any pair of marks. -/
theorem target_ma (hd : Marks d) (hg : Gen g) (s : ℝ≥0) : targetComponent d g s = Ma d '' dom g s := by
  have hT := P112.target_spec hd hg.tame s
  set T := targetComponent d g s with hTd
  have hsub : dom g s ⊆ QuantumZipper.H \ g.full '' Icc 0 s := by
    obtain ⟨z, -, he⟩ := P106.dom_comp hg s
    rw [← he]; exact connectedComponentIn_subset _ _
  have hK : IsClosed (parentTrace d g '' Icc 0 s) := (trk hg.tame s).isClosed
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hK.isOpen_compl d.2 (by
    rintro ⟨t, -, ht⟩; exact P112.trace_ne hd hg.tame t ht)
  -- the domain near the target
  have hN : Metric.ball d.2 ε ∩ Metric.ball 0 1 ⊆ T := by
    have h1 : ∀ᶠ r : ℝ in 𝓝[<] 1, (r : ℂ) * d.2 ∈ Metric.ball d.2 ε := collar_tendsto d (Metric.ball_mem_nhds _ hε)
    obtain ⟨r, hr, hr'⟩ := (h1.and (collar_ev hd hg.tame s)).exists
    exact P112.comp_max hT.1 ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      (fun z hz => ⟨hz.2, hb hz.1⟩) ⟨hr, comp_sub_ball hd hg.tame s hr'⟩ hr'
  obtain ⟨M, hM⟩ := P106.dom_far hg s
  obtain ⟨z, hz, hzT⟩ : ∃ z ∈ dom g s, Ma d z ∈ T := by
    have h1 := ((ma_infty hd).comp iy_infty).eventually (Metric.ball_mem_nhds d.2 hε)
    obtain ⟨y, hy, hyM, hy0⟩ := (h1.and ((eventually_gt_atTop M).and (eventually_gt_atTop (0 : ℝ)))).exists
    have hyH := iy_mem hy0
    refine ⟨_, hM _ hyH ?_, hN ⟨hy, (ma_bij hd).mapsTo hyH⟩⟩
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hy0.le]; exact hyM
  have hc : ContinuousOn (Ma d) QuantumZipper.H := fun w hw => (ma_diff hd (le_of_lt hw)).continuousAt.continuousWithinAt
  refine Subset.antisymm ?_ ?_
  · -- the preimage is connected
    have hTc : T ⊆ Ma d '' (QuantumZipper.H \ g.full '' Icc 0 s) := by rw [← compl_ma hd hg.tame]; exact P112.comp_sub hT.1
    have hTb := comp_sub_ball hd hg.tame s
    have hd' : DifferentiableOn ℂ (Ma d) QuantumZipper.H := fun w hw => (ma_diff hd (le_of_lt hw)).differentiableWithinAt
    obtain ⟨i1, i2, i3, i4⟩ := P110.inv_facts QuantumZipper.isOpen_H hd' (ma_bij hd)
    have h1 : Function.invFunOn (Ma d) QuantumZipper.H '' T ⊆ dom g s := by
      rw [← dom_component hg s hz]
      refine IsPreconnected.subset_connectedComponentIn ((P112.comp_conn hT.1).image _ (i1.continuousOn.mono hTb))
        ⟨_, hzT, i3 _ hz.1⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hTc hw
      rwa [i3 x hx.1]
    intro w hw
    exact ⟨_, h1 ⟨w, hw, rfl⟩, i4 w (hTb hw)⟩
  · have hdc : IsPreconnected (dom g s) := by
      rw [← dom_component hg s hz]; exact isPreconnected_connectedComponentIn
    refine P112.comp_max hT.1 (hdc.image _ (hc.mono fun w hw => hw.1)) ?_ ⟨z, hz, rfl⟩ hzT
    show _ ⊆ complementAt d g s
    rw [compl_ma hd hg.tame]; exact image_mono hsub

/-- The chart of a state read in the half-plane. -/
def nrm (d : MarkedD) (g : Geometry) (s : ℝ≥0) (z : ℂ) : ℂ :=
  S04.uncayley ((starRingEnd ℂ) (tgt d g s) * inverseChart (tch d g s) (Ma d (fwdMapInv (drv g) s z)))

theorem star_mul {t : ℂ} (ht : ‖t‖ = 1) : (starRingEnd ℂ) t * t = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ht]; norm_num

theorem dom_bij (hg : Gen g) (s : ℝ≥0) : BijOn (fwdMapInv (drv g) s) QuantumZipper.H (dom g s) := by
  refine ⟨fun z hz => P106.inv_mem hg s hz, fun z hz w hw e => ?_, fun w hw => ?_⟩
  · rw [← QuantumZipper.RS.fwdMap_fwdMapInv hg.drv_cont hg.drv_zero s.coe_nonneg hz, e,
      QuantumZipper.RS.fwdMap_fwdMapInv hg.drv_cont hg.drv_zero s.coe_nonneg hw]
  · exact ⟨_, (P106.fwd_bij hg s).mapsTo hw, Lib.N5_4Fin.fwdMapInv_fwdMap hg.drv_cont hg.drv_zero s.coe_nonneg hw⟩

theorem inv_bij {U : Set ℂ} {F : ℂ → ℂ} (h : Cht U F) : BijOn (inverseChart F) U (Metric.ball 0 1) := by
  have k := fun w (hw : w ∈ U) => P112.inv_spec (isChart h) hw
  refine ⟨fun w hw => (k w hw).1, fun w hw w' hw' e => by rw [← (k w hw).2, e, (k w' hw').2], fun z hz => ?_⟩
  have h1 := h.bij.mapsTo hz
  exact ⟨_, h1, h.bij.injOn (k _ h1).1 hz (k _ h1).2⟩

theorem rot_bij {t : ℂ} (ht : ‖t‖ = 1) : BijOn (fun z => (starRingEnd ℂ) t * z) (Metric.ball 0 1) (Metric.ball 0 1) := by
  have h0 := star_mul ht
  have hn : ‖(starRingEnd ℂ) t‖ = 1 := by rw [Complex.norm_conj, ht]
  refine ⟨fun z hz => ?_, fun z _ w _ e => ?_, fun z hz => ⟨t * z, ?_, by show _ * (t * z) = z; rw [← mul_assoc, h0, one_mul]⟩⟩
  · rw [mem_ball_zero_iff] at hz ⊢; rw [norm_mul, hn, one_mul]; exact hz
  · exact mul_left_cancel₀ (fun k => by rw [k, zero_mul] at h0; exact zero_ne_one h0) e
  · rw [mem_ball_zero_iff] at hz ⊢; rw [norm_mul, ht, one_mul]; exact hz

theorem unc_bij : BijOn S04.uncayley (Metric.ball 0 1) QuantumZipper.H := by
  refine ⟨fun z hz => ?_, fun z hz w hw e => ?_, fun w hw => ⟨_, P106.cayley_bij.mapsTo hw, P101.uncayley_cayley (le_of_lt hw)⟩⟩
  · obtain ⟨w, hw, rfl⟩ := P106.cayley_bij.surjOn hz
    rwa [P101.uncayley_cayley (le_of_lt hw)]
  · obtain ⟨z', hz', rfl⟩ := P106.cayley_bij.surjOn hz
    obtain ⟨w', hw', rfl⟩ := P106.cayley_bij.surjOn hw
    rw [P101.uncayley_cayley (le_of_lt hz'), P101.uncayley_cayley (le_of_lt hw')] at e
    rw [e]

theorem unc_diff {z : ℂ} (hz : z ≠ 1) : DifferentiableAt ℂ S04.uncayley z := by
  have : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  exact (((differentiableAt_id.const_add 1).const_mul Complex.I)).div (differentiableAt_id.const_sub 1) this

theorem inv_diff {U : Set ℂ} {F : ℂ → ℂ} (h : Cht U F) : DifferentiableOn ℂ (inverseChart F) U := by
  have h1 := Lib.N28_2.differentiableOn_invFunOn_ball h.diff h.bij.injOn
  rw [h.bij.image_eq] at h1
  refine h1.congr fun w hw => ?_
  have h2 := P112.inv_spec (isChart h) hw
  have hm : w ∈ F '' Metric.ball 0 1 := h.bij.image_eq ▸ hw
  exact h.bij.injOn h2.1 (Function.invFunOn_mem hm) (h2.2.trans (Function.invFunOn_eq hm).symm)

/-- The inverse chart is continuous at the target. -/
theorem inv_tgt (hd : Marks d) (hg : P103.Tame g) (h0 : g.full 0 = 0) (s : ℝ≥0) :
    Tendsto (inverseChart (tch d g s)) (𝓝 d.2 ⊓ 𝓟 (targetComponent d g s)) (𝓝 (tgt d g s)) := by
  have h := tch_cht hd hg h0 s
  refine tendsto_nhds.2 fun O hO ht => ?_
  have hK : IsCompact (tch d g s '' (Metric.closedBall 0 1 \ O)) :=
    ((isCompact_closedBall (0 : ℂ) 1).diff hO).image_of_continuousOn (h.cont.mono sdiff_subset)
  have hn : d.2 ∉ tch d g s '' (Metric.closedBall 0 1 \ O) := by
    rintro ⟨x, ⟨hx1, hx2⟩, e⟩
    exact hx2 (tgt_one hd hg h0 s (mem_closedBall_zero_iff.1 hx1) e ▸ ht)
  filter_upwards [mem_inf_of_left (hK.isClosed.isOpen_compl.mem_nhds hn), mem_inf_of_right (mem_principal_self _)] with w h1 h2
  have h3 := P112.inv_spec (isChart h) h2
  by_contra k
  exact h1 ⟨_, ⟨Metric.ball_subset_closedBall h3.1, k⟩, h3.2⟩

theorem nrm_conf (hd : Marks d) (hg : Gen g) (s : ℝ≥0) :
    SupercriticalConformalCovariance.IsConformalBijection (nrm d g s) QuantumZipper.H QuantumZipper.H := by
  have h := tch_cht hd hg.tame hg.full0 s
  have h1 := dom_bij hg s
  have h2 : BijOn (Ma d) (dom g s) (targetComponent d g s) := by
    rw [target_ma hd hg s]; exact ((ma_bij hd).injOn.mono fun z hz => hz.1).bijOn_image
  have h4 := rot_bij (tgt_spec hd hg.tame hg.full0 s).1
  refine ⟨fun z hz => ?_, unc_bij.comp (h4.comp ((inv_bij h).comp (h2.comp h1)))⟩
  have k1 := h1.mapsTo hz
  have k2 := h2.mapsTo k1
  have k3 := (inv_bij h).mapsTo k2
  have k4 := h4.mapsTo k3
  have e1 : DifferentiableAt ℂ (fwdMapInv (drv g) s) z :=
    (QuantumZipper.RS.differentiableOn_fwdMapInv hg.drv_cont hg.drv_zero s.coe_nonneg).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)
  have hUo := (P103.comp_facts (trk hg.tame s) (P112.target_spec hd hg.tame s).1).1
  have e2 := (inv_diff h).differentiableAt (hUo.mem_nhds k2)
  have e3 : DifferentiableAt ℂ (fun z => (starRingEnd ℂ) (tgt d g s) * inverseChart (tch d g s) (Ma d (fwdMapInv (drv g) s z))) z :=
    (e2.comp z ((ma_diff hd (le_of_lt k1.1)).comp z e1)).const_mul _
  exact ((unc_diff (fun k => by rw [k] at k4; simp at k4)).comp z e3).differentiableWithinAt

theorem inv_far (hg : Gen g) (s : ℝ≥0) :
    Tendsto (fwdMapInv (drv g) s) (Bornology.cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (Bornology.cobounded ℂ) := by
  obtain ⟨C, hC⟩ := QuantumZipper.R18.exists_norm_fwdMapInv_sub_le hg.drv_cont hg.drv_zero s.coe_nonneg
  refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop_mono' _ (f₁ := fun z => ‖z‖ - C) ?_
    (tendsto_atTop_add_const_right _ _ (tendsto_norm_cobounded_atTop.mono_left inf_le_left)))
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
  have h1 := hC z hz
  have h2 := norm_sub_norm_le z (fwdMapInv (drv g) s z)
  rw [norm_sub_rev] at h2; linarith

theorem unc_far : Tendsto S04.uncayley (𝓝[≠] 1) (Bornology.cobounded ℂ) := by
  have h1 : Tendsto (fun z : ℂ => (1 - z)⁻¹) (𝓝[≠] 1) (Bornology.cobounded ℂ) := by
    refine tendsto_inv₀_nhdsNE_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Tendsto (fun z : ℂ => 1 - z) (𝓝 1) (𝓝 (1 - 1)) := Continuous.tendsto (by fun_prop) 1
      rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz; exact sub_ne_zero.2 (Ne.symm hz)
  have h2 : Tendsto (fun z : ℂ => Complex.I * (1 + z)) (𝓝[≠] 1) (𝓝 (Complex.I * (1 + 1))) :=
    (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
  refine tendsto_norm_atTop_iff_cobounded.1 ?_
  refine (h2.norm.pos_mul_atTop (by simp) (tendsto_norm_cobounded_atTop.comp h1)).congr fun z => ?_
  show ‖_‖ * ‖_‖ = ‖_‖
  rw [← norm_mul]; rfl

/-- **The chart of a state** in the half-plane is affine over the Loewner chart. -/
theorem chart_affine (hd : Marks d) (hg : Gen g) (s : ℝ≥0) : ∃ a b : ℝ, 0 < a ∧ ∀ z ∈ QuantumZipper.H,
    inverseChart (tch d g s) (Ma d (fwdMapInv (drv g) s z)) = tgt d g s * S04.cayley (a * z + b) ∧
    tch d g s (tgt d g s * S04.cayley (a * z + b)) = Ma d (fwdMapInv (drv g) s z) := by
  have h := tch_cht hd hg.tame hg.full0 s
  have ht := (tgt_spec hd hg.tame hg.full0 s).1
  have h0 := star_mul ht
  have hm : ∀ z ∈ QuantumZipper.H, Ma d (fwdMapInv (drv g) s z) ∈ targetComponent d g s := fun z hz => by
    rw [target_ma hd hg s]; exact mem_image_of_mem _ ((dom_bij hg s).mapsTo hz)
  have hb : ∀ z ∈ QuantumZipper.H, (starRingEnd ℂ) (tgt d g s) * inverseChart (tch d g s) (Ma d (fwdMapInv (drv g) s z)) ∈
      Metric.ball (0 : ℂ) 1 := fun z hz => (rot_bij ht).mapsTo ((inv_bij h).mapsTo (hm z hz))
  have hinf : Tendsto (nrm d g s) (Bornology.cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (Bornology.cobounded ℂ) := by
    refine unc_far.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · rw [← h0]
      refine Tendsto.const_mul _ ((inv_tgt hd hg.tame hg.full0 s).comp (tendsto_inf.2 ⟨(ma_infty hd).comp (inv_far hg s), ?_⟩))
      refine tendsto_principal.2 ?_
      filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz using hm z hz
    · filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz k
      have := hb z hz; rw [k] at this; simp at this
  obtain ⟨a, b, ha, hab⟩ := Lib.N1_1.affine_of_aut_H (nrm_conf hd hg s) hinf
  refine ⟨a, b, ha, fun z hz => ?_⟩
  have e : inverseChart (tch d g s) (Ma d (fwdMapInv (drv g) s z)) = tgt d g s * S04.cayley (a * z + b) := by
    have h1 : (tgt d g s) * ((starRingEnd ℂ) (tgt d g s)) = 1 := by rw [mul_comm]; exact h0
    rw [← hab z hz, nrm, P88.cayley_uncayley (P88.ne_one_of (mem_ball_zero_iff.1 (hb z hz))), ← mul_assoc, h1, one_mul]
  exact ⟨e, by rw [← e]; exact (P112.inv_spec (isChart h) (hm z hz)).2⟩

end CriticalFK.P114
