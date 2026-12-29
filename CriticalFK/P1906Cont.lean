import CriticalFK.P1906Total
import CriticalFK.P661J1
import CriticalFK.P1637Defs

/-! P1906: the tree of a pair is a continuous function of the common length. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1906
open I01 S48 P661
open P1637 (Core coreTree)

/-- **The limit path depends continuously on its length** (change of time by the factor of the lengths). -/
theorem limPath_continuousAt {v : S07.CornerPath} (hv : S07.CornerRegular v) {L : ℝ} (hL : 0 < L) : ContinuousAt (fun l => limPath v l) L := by
  obtain ⟨B, hB0, hB⟩ := path_bounded hv
  refine GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.2 fun ε hε T₀ => ?_
  set V := v.1.toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have zero : ∀ u : ℝ≥0, V ≤ u → v.2.val u = 0 := fun u hu => hv.2.2.2.2.2.1 u (by
    rw [← ENNReal.ofReal_toReal hv.2.1.ne]
    exact (ENNReal.ofReal_le_ofReal hu).trans_eq (ENNReal.ofReal_coe_nnreal))
  let L₀ : ℝ≥0 := Real.toNNReal L
  have hL₀ : (L₀ : ℝ) = L := Real.coe_toNNReal _ hL.le
  have hL0 : 0 < L₀ := Real.toNNReal_pos.2 hL
  let W : ℝ≥0 := Real.toNNReal V + 1
  have hW : (W : ℝ) = V + 1 := by simp [W, hV]
  have hd : 0 < min (ε / (2 * B)) (ε / (V + 1)) := by positivity
  filter_upwards [Metric.ball_mem_nhds L hd, lt_mem_nhds hL] with l hl hl0
  rw [Metric.mem_ball, Real.dist_eq] at hl
  have e1 : |l - L| * (2 * B) ≤ ε := by
    have := (hl.trans_le (min_le_left _ _)).le; rwa [le_div_iff₀ (by positivity)] at this
  have e2 : |l - L| * (V + 1) ≤ ε := by
    have := (hl.trans_le (min_le_right _ _)).le; rwa [le_div_iff₀ (by positivity)] at this
  let l₀ : ℝ≥0 := Real.toNNReal l
  have hl₀ : (l₀ : ℝ) = l := Real.coe_toNNReal _ hl0.le
  have hl1 : 0 < l₀ := Real.toNNReal_pos.2 hl0
  let m : ℝ≥0 ≃o ℝ≥0 := OrderIso.mulLeft₀ (l₀ * L₀⁻¹) (mul_pos hl1 (inv_pos.2 hL0))
  have hm : ∀ t, m t = l₀ * L₀⁻¹ * t := fun _ => rfl
  have hiL : Real.toNNReal L⁻¹ = L₀⁻¹ := Real.toNNReal_inv
  have hil : Real.toNNReal l⁻¹ = l₀⁻¹ := Real.toNNReal_inv
  refine ⟨GMCTilings.truncIso m (L₀ * W), GMCTilings.abs_truncIso_sub_le fun t ht => ?_, fun t _ => ?_⟩
  · have ht' : (t : ℝ) ≤ L * (V + 1) := by rw [← hL₀, ← hW]; exact_mod_cast ht
    rw [hm]
    push_cast
    rw [hl₀, hL₀, show l * L⁻¹ * (t : ℝ) - t = (l - L) * (t / L) by field_simp, abs_mul, abs_of_nonneg (a := (t : ℝ) / L) (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) e2
    rw [div_le_iff₀ hL]; linarith
  · rw [limPath_apply, limPath_apply, hiL, hil, GMCTilings.truncIso_apply]
    refine (dist_vec _ _ _ _).trans ?_
    rcases le_total t (L₀ * W) with ht | ht
    · rw [GMCTilings.truncFun_of_le _ ht, hm]
      have e : l₀⁻¹ * (l₀ * L₀⁻¹ * t) = L₀⁻¹ * t := by rw [← mul_assoc, inv_mul_cancel_left₀ hl1.ne']
      rw [e, ← sub_mul, ← sub_mul, abs_mul, abs_mul]
      have b := hB (L₀⁻¹ * t)
      calc _ ≤ |l - L| * B + |l - L| * B := add_le_add (mul_le_mul_of_nonneg_left b.1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left b.2 (abs_nonneg _))
        _ = |l - L| * (2 * B) := by ring
        _ ≤ ε := e1
    · rw [GMCTilings.truncFun_of_ge _ ht]
      have hVW : V ≤ (W : ℝ) := by rw [hW]; linarith
      have z1 : v.2.val (L₀⁻¹ * t) = 0 := by
        refine zero _ (hVW.trans ?_)
        have : W ≤ L₀⁻¹ * t := by rw [← inv_mul_cancel_left₀ hL0.ne' W]; exact mul_le_mul_right ht _
        exact_mod_cast this
      have z2 : v.2.val (l₀⁻¹ * (m (L₀ * W) + (t - L₀ * W))) = 0 := by
        refine zero _ (hVW.trans ?_)
        have : W ≤ l₀⁻¹ * (m (L₀ * W) + (t - L₀ * W)) := by
          have h1 : m (L₀ * W) = l₀ * W := by rw [hm, mul_assoc, inv_mul_cancel_left₀ hL0.ne']
          rw [h1, mul_add, inv_mul_cancel_left₀ hl1.ne']; exact le_self_add
        exact_mod_cast this
      rw [z1, z2]; simp [hε.le]

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- **The tree is continuous in the length.** -/
theorem coreTree_continuousAt {Φ : FanSpace T Z} {z : Bool → Z} (hz : ∀ s a, S07.CornerRegular (Φ.path (z s) a)) (b : Bool) {u : ℝ} (hu : 0 < u) :
    ContinuousAt (fun r => coreTree Φ (b, r, z)) u := by
  refine continuousAt_pi.2 fun A => continuous_inr.continuousAt.comp (f := fun r => treeLim Φ (b, r, z) A) ?_
  set s := (sideOf A).1
  set a := (sideOf A).2
  have h1 : ContinuousAt (fun r => limPath (Φ.path (z s) a) (r * Φ.size (z s) a)) u := by
    have h0 : 0 ≤ Φ.size (z s) a := sizeFrom_nonneg Φ _ _ _
    rcases h0.eq_or_lt with h0 | h0
    · simp only [← h0, mul_zero]; exact continuousAt_const
    · exact (limPath_continuousAt (hz s a) (mul_pos hu h0)).comp (f := fun r : ℝ => r * Φ.size (z s) a) (by fun_prop)
  have h2 : ContinuousAt (fun r => ENNReal.ofReal (r * Φ.size (z s) a * (Φ.path (z s) a).1.toReal)) u :=
    ENNReal.continuous_ofReal.continuousAt.comp (f := fun r : ℝ => r * Φ.size (z s) a * (Φ.path (z s) a).1.toReal) (by fun_prop)
  have h3 : ContinuousAt (fun r => ENNReal.ofReal ((r * Φ.size (z s) a) ^ 2 * (T.disk (Φ.node (z s) a)).totalArea)) u :=
    ENNReal.continuous_ofReal.continuousAt.comp (f := fun r : ℝ => (r * Φ.size (z s) a) ^ 2 * (T.disk (Φ.node (z s) a)).totalArea) (by fun_prop)
  exact continuousAt_const.prodMk (continuousAt_const.prodMk (continuousAt_const.prodMk (continuousAt_const.prodMk (h2.prodMk (h3.prodMk
    (h1.prodMk (continuousAt_const.prodMk continuousAt_const)))))))

end CriticalFK.P1906
#print axioms CriticalFK.P1906.coreTree_continuousAt
