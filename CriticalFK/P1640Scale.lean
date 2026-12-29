import CriticalFK.P661J1
import CriticalFK.P872Plan

/-! P1640: the node limits do not change when the unit of perimeter is changed by a factor which tends to one. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1640
open S08 I01

/-- A quotient which tends to one. -/
abbrev Ratio {ι : Type*} (l : Filter ι) (P n : ι → ℝ) : Prop := Tendsto (fun k => P k / n k) l (𝓝 1)

section ratio
variable {P n : ℕ → ℝ} (hn : Tendsto n atTop atTop) (h : Ratio atTop P n)
include h

theorem ratio_symm : Ratio atTop n P := by
  have := h.inv₀ one_ne_zero
  rw [inv_one] at this
  exact this.congr fun k => inv_div _ _

include hn

theorem ratio_top : Tendsto P atTop atTop := by
  refine (h.pos_mul_atTop one_pos hn).congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0] with k hk
  exact div_mul_cancel₀ _ hk.ne'

theorem ratio_log : Tendsto (fun k => Real.log (P k) / Real.log (n k)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun k => Real.log (n k)) atTop atTop := Real.tendsto_log_atTop.comp hn
  have h2 : Tendsto (fun k => Real.log (P k / n k)) atTop (𝓝 0) := by
    simpa using h.log one_ne_zero
  have h3 : Tendsto (fun k => 1 + Real.log (P k / n k) / Real.log (n k)) atTop (𝓝 1) := by
    simpa using (h2.div_atTop h1).const_add 1
  refine h3.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0, (ratio_top hn h).eventually_gt_atTop 0, h1.eventually_gt_atTop 0] with k a b c
  rw [Real.log_div b.ne' a.ne']; field_simp; ring

theorem ratio_clock : Ratio atTop (fun k => F05.peelingTime (P k)) (fun k => F05.peelingTime (n k)) := by
  have h1 := h.div (ratio_log hn h) one_ne_zero
  rw [div_one] at h1
  have hl : Tendsto (fun k => Real.log (n k)) atTop atTop := Real.tendsto_log_atTop.comp hn
  have hl' : Tendsto (fun k => Real.log (P k)) atTop atTop := Real.tendsto_log_atTop.comp (ratio_top hn h)
  refine h1.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0, hl.eventually_gt_atTop 0, hl'.eventually_gt_atTop 0] with k a b c
  have := Real.pi_pos.ne'
  simp only [Pi.div_apply, F05.peelingTime]; field_simp

theorem ratio_area : Ratio atTop (fun k => pairAreaUnit (P k)) (fun k => pairAreaUnit (n k)) := by
  have h1 := ((ratio_log hn h).pow 2).div (h.pow 2) (by norm_num)
  rw [one_pow, div_one] at h1
  have hl : Tendsto (fun k => Real.log (n k)) atTop atTop := Real.tendsto_log_atTop.comp hn
  refine h1.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0, (ratio_top hn h).eventually_gt_atTop 0, hl.eventually_gt_atTop 0] with k a b c
  have := Real.pi_pos.ne'
  simp only [Pi.div_apply, pairAreaUnit]; field_simp

end ratio

theorem pairAreaUnit_pos {P : ℝ} (h : 0 < Real.log P) (hP : 0 < P) : 0 < pairAreaUnit P := by
  have := Real.pi_pos
  unfold pairAreaUnit; positivity

theorem path_bounded (w : S12.SidePath) (K : ℝ≥0) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≤ K, ‖w t‖ ≤ B := by
  have hloc : ∀ t : ℝ≥0, ∃ B : ℝ, ∀ᶠ s in 𝓝 t, ‖w s‖ ≤ B := by
    intro t
    obtain ⟨l, hl⟩ := w.cadlag.tendsto_nhdsLT t
    have hr : Tendsto w (𝓝[≥] t) (𝓝 (w t)) := continuousWithinAt_Ioi_iff_Ici.1 (w.cadlag.isRightContinuous t)
    have a := hl.norm.eventually_le_const (lt_add_one ‖l‖)
    have b := hr.norm.eventually_le_const (lt_add_one ‖w t‖)
    refine ⟨max (‖l‖ + 1) (‖w t‖ + 1), ?_⟩
    rw [← nhdsLT_sup_nhdsGE]
    exact eventually_sup.2 ⟨a.mono fun s h => h.trans (le_max_left _ _), b.mono fun s h => h.trans (le_max_right _ _)⟩
  choose B hB using hloc
  obtain ⟨s, -, hs⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := K)).elim_nhds_subcover (fun t => {r | ‖w r‖ ≤ B t}) fun t _ => hB t
  refine ⟨∑ t ∈ s, |B t|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun t ht => ?_⟩
  obtain ⟨u, hu, h⟩ := mem_iUnion₂.1 (hs (⟨zero_le, ht⟩ : t ∈ Icc 0 K))
  exact (show ‖w t‖ ≤ B u from h).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun t => |B t|) (fun _ _ => abs_nonneg _) hu))

/-- Space and clock multiplied by factors which tend to one. -/
theorem path_rescale {z z' : ℕ → S12.SidePath} {w : S12.SidePath} (h : Tendsto z atTop (𝓝 w)) {a : ℕ → ℝ} {ρ : ℕ → ℝ≥0}
    (ha : Tendsto a atTop (𝓝 1)) (hρ : Tendsto ρ atTop (𝓝 1)) (e : ∀ᶠ k in atTop, ∀ t, z' k t = a k • z k (ρ k * t)) :
    Tendsto z' atTop (𝓝 w) := by
  rw [GMCTilings.CadlagPath.tendsto_iff_forall_timeChange] at h ⊢
  intro ε hε K
  obtain ⟨B, hB, hw⟩ := path_bounded w K
  have hi : Tendsto (fun k => ((ρ k)⁻¹ : ℝ≥0)) atTop (𝓝 1) := by simpa using hρ.inv₀ one_ne_zero
  have hi' : Tendsto (fun k => (((ρ k)⁻¹ : ℝ≥0) : ℝ)) atTop (𝓝 1) := by exact_mod_cast (NNReal.continuous_coe.tendsto _).comp hi
  set δ := min 1 (ε / 4)
  have hδ : 0 < δ := by positivity
  have d1 : δ ≤ 1 := min_le_left _ _
  have d2 : δ ≤ ε / 4 := min_le_right _ _
  have s1 : Tendsto (fun k => |(((ρ k)⁻¹ : ℝ≥0) : ℝ) - 1| * (K + 1)) atTop (𝓝 0) := by
    simpa using ((hi'.sub_const 1).abs).mul_const ((K : ℝ) + 1)
  have s2 : Tendsto (fun k => |a k - 1| * B) atTop (𝓝 0) := by simpa using ((ha.sub_const 1).abs).mul_const B
  filter_upwards [h δ hδ K, e, s1.eventually_le_const (show 0 < ε / 4 by positivity), s2.eventually_le_const (show 0 < ε / 4 by positivity),
    hρ.eventually_ne one_ne_zero, ha.abs.eventually_le_const (show |(1:ℝ)| < 2 by norm_num)] with k ⟨l, l1, l2⟩ e s1 s2 h0 h2
  have hp : 0 < (ρ k)⁻¹ := inv_pos.2 (pos_iff_ne_zero.2 h0)
  let m : ℝ≥0 ≃o ℝ≥0 := l.trans (OrderIso.mulLeft₀ (ρ k)⁻¹ hp)
  have hm : ∀ t, m t = (ρ k)⁻¹ * l t := fun _ => rfl
  refine ⟨GMCTilings.truncIso m K, GMCTilings.abs_truncIso_sub_le fun t ht => ?_, fun t ht => ?_⟩
  · have a1 := l1 t
    have a2 : (l t : ℝ) ≤ K + 1 := by linarith [(abs_le.1 a1).2, NNReal.coe_le_coe.2 ht]
    rw [hm, NNReal.coe_mul, show (((ρ k)⁻¹ : ℝ≥0) : ℝ) * l t - t = (((ρ k)⁻¹ : ℝ≥0) - 1 : ℝ) * l t + (l t - t) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg (l t))]
    have := mul_le_mul_of_nonneg_left a2 (abs_nonneg ((((ρ k)⁻¹ : ℝ≥0) : ℝ) - 1))
    linarith
  · rw [GMCTilings.truncIso_apply, GMCTilings.truncFun_of_le _ ht, e, hm, mul_inv_cancel_left₀ h0]
    have b1 := l2 t ht
    rw [dist_eq_norm] at b1 ⊢
    rw [show a k • z k (l t) - w t = a k • (z k (l t) - w t) + (a k - 1) • w t by rw [smul_sub, sub_smul, one_smul]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have b2 := mul_le_mul h2 b1 (norm_nonneg _) zero_le_two
    have b3 := mul_le_mul_of_nonneg_left (hw t ht) (abs_nonneg (a k - 1))
    linarith

theorem callerPath_rescale {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) {P n : ℝ} (hP : 1 < P)
    (hn : 1 < n) (t : ℝ≥0) : callerPath x c P t = (n / P) • callerPath x c n (P163.clockMesh n / P163.clockMesh P * t) := by
  have mP := (P163.clockMesh_pos hP).ne'
  have mn := (P163.clockMesh_pos hn).ne'
  have hn0 : n ≠ 0 := by linarith
  have e : P163.clockMesh n / P163.clockMesh P * t / P163.clockMesh n = t / P163.clockMesh P := by field_simp
  rw [P661.callerPath_eq, P661.callerPath_eq, P661.sidesPath_apply hP, P661.sidesPath_apply hn, e]
  ext i
  fin_cases i <;> simp <;> field_simp

/-- **The nodes of the finite trees in another unit.** -/
theorem tree_rescale {x : ℕ → PalmSample} {n P : ℕ → ℝ} (hn : Tendsto n atTop atTop) (h : Ratio atTop P n) {a : S12.Address}
    {t : Unit ⊕ S12.PrimaryNode} (ht : Tendsto (fun k => finitePrimary (x k) (n k) (pairAreaUnit (n k)) a) atTop (𝓝 t)) :
    Tendsto (fun k => finitePrimary (x k) (P k) (pairAreaUnit (P k)) a) atTop (𝓝 t) := by
  have hP := ratio_top hn h
  rcases t with ⟨⟩ | v
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht.eventually (isOpen_range_inl.mem_nhds (mem_range_self ()))] with k ⟨_, hk⟩
    unfold finitePrimary at hk ⊢
    cases hc : finiteCaller (x k) a with
    | none => rfl
    | some c => rw [hc] at hk; cases hk
  let f : Unit ⊕ S12.PrimaryNode → S12.PrimaryNode := Sum.elim (fun _ => v) id
  have hf : Continuous f := continuous_const.sumElim continuous_id
  have h1 : Tendsto (fun k => f (finitePrimary (x k) (n k) (pairAreaUnit (n k)) a)) atTop (𝓝 v) := (hf.tendsto _).comp ht
  have hs : ∀ᶠ k in atTop, ∃ c, finiteCaller (x k) a = some c := by
    filter_upwards [ht.eventually (isOpen_range_inr.mem_nhds (mem_range_self v))] with k ⟨_, hk⟩
    unfold finitePrimary at hk
    cases hc : finiteCaller (x k) a with
    | none => rw [hc] at hk; cases hk
    | some c => exact ⟨c, rfl⟩
  suffices h2 : Tendsto (fun k => f (finitePrimary (x k) (P k) (pairAreaUnit (P k)) a)) atTop (𝓝 v) by
    refine ((continuous_inr.tendsto v).comp h2).congr' ?_
    filter_upwards [hs] with k ⟨c, hc⟩
    simp only [Function.comp_apply, finitePrimary, hc, f, Sum.elim_inr, id]
  have ofR : ∀ {g : ℕ → ℝ}, Tendsto g atTop (𝓝 1) → Tendsto (fun k => ENNReal.ofReal (g k)) atTop (𝓝 1) := fun h => by
    simpa using ENNReal.tendsto_ofReal h
  have hc := ratio_symm (ratio_clock hn h)
  have q1 := (continuous_fst.tendsto _).comp h1
  have r2 := (continuous_snd.tendsto _).comp h1
  have q2 := (continuous_fst.tendsto _).comp r2
  have r3 := (continuous_snd.tendsto _).comp r2
  have q3 := (continuous_fst.tendsto _).comp r3
  have r4 := (continuous_snd.tendsto _).comp r3
  have q4 := (continuous_fst.tendsto _).comp r4
  have r5 := (continuous_snd.tendsto _).comp r4
  have q5 := (continuous_fst.tendsto _).comp r5
  have r6 := (continuous_snd.tendsto _).comp r5
  have q6 := (continuous_fst.tendsto _).comp r6
  have r7 := (continuous_snd.tendsto _).comp r6
  have q7 := (continuous_fst.tendsto _).comp r7
  have q8 := (continuous_snd.tendsto _).comp r7
  have o1 := hn.eventually_gt_atTop 1
  have o2 := hP.eventually_gt_atTop 1
  refine Tendsto.prodMk_nhds (q1.congr' ?_) (Tendsto.prodMk_nhds (q2.congr' ?_) (Tendsto.prodMk_nhds (q3.congr' ?_)
    (Tendsto.prodMk_nhds (q4.congr' ?_) (Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ (q8.congr' ?_)))))))
  · filter_upwards [hs] with k ⟨c, hc⟩; simp [f, finitePrimary, hc, callerNode]
  · filter_upwards [hs] with k ⟨c, hc⟩; simp [f, finitePrimary, hc, callerNode]
  · filter_upwards [hs] with k ⟨c, hc⟩; simp [f, finitePrimary, hc, callerNode]
  · filter_upwards [hs] with k ⟨c, hc⟩; simp [f, finitePrimary, hc, callerNode]
  · have := ENNReal.Tendsto.mul (ofR hc) (.inl one_ne_zero) q5 (.inr ENNReal.one_ne_top)
    rw [one_mul] at this
    refine this.congr' ?_
    filter_upwards [hs, o1, o2] with k ⟨c, hc⟩ a b
    have a := P163.clock_pos a
    have b := P163.clock_pos b
    simp only [f, finitePrimary, hc, callerNode, Function.comp_apply, Sum.elim_inr, id]
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
  · have := ENNReal.Tendsto.mul (ofR (ratio_area hn h)) (.inl one_ne_zero) q6 (.inr ENNReal.one_ne_top)
    rw [one_mul] at this
    refine this.congr' ?_
    filter_upwards [hs, o1, o2] with k ⟨c, hc⟩ a b
    have a := pairAreaUnit_pos (Real.log_pos a) (by linarith)
    have b := pairAreaUnit_pos (Real.log_pos b) (by linarith)
    simp only [f, finitePrimary, hc, callerNode, Function.comp_apply, Sum.elim_inr, id]
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
  · refine path_rescale q7 (ratio_symm h) (ρ := fun k => P163.clockMesh (n k) / P163.clockMesh (P k)) ?_ ?_
    · have := (continuous_real_toNNReal.tendsto _).comp (ratio_clock hn h)
      rw [Real.toNNReal_one] at this
      refine this.congr' ?_
      filter_upwards [o1, o2] with k a b
      have a := P163.clock_pos a
      have b := P163.clock_pos b
      simp only [Function.comp_apply, P163.clockMesh]
      rw [← Real.toNNReal_div (by positivity)]; congr 1; field_simp
    · filter_upwards [hs, o1, o2] with k ⟨c, hc⟩ a b t
      simp only [f, finitePrimary, hc, callerNode, Function.comp_apply, Sum.elim_inr, id]
      exact callerPath_rescale _ c b a t
  · filter_upwards [hs] with k ⟨c, hc⟩; simp [f, finitePrimary, hc, callerNode]

end CriticalFK.P1640
