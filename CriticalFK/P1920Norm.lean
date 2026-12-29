import CriticalFK.P660Close
import CriticalFK.P505

/-! P1920: the normalizer of the mixed code converges. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1920
open S03 P659 P660

theorem intensity_eq {P : ℝ} (hP : 0 < P) : codeIntensity P univ =
    ∫⁻ s in Ioi 0, ENNReal.ofReal (weightAt P (perim P s)) * (∑' l, if centralWindow (perim P s) l then rk (perim P s) l else 0) := by
  have h1 : codeIntensity P univ = indexLaw P univ := by
    rw [codeIntensity_mass P505.ring_law, indexLaw, Measure.sum_apply _ .univ]
    refine tsum_congr fun p => ?_
    split_ifs <;> simp
  have hm : Measurable fun q : ℝ × ℕ => (perim P q.1, q.2) := ((measurable_perim P).comp measurable_fst).prodMk measurable_snd
  rw [h1, ← index_eq hP, Measure.map_apply hm .univ, preimage_univ,
    withDensity_apply _ .univ, Measure.restrict_univ, lam_integral (measurable_finDens P)]
  refine lintegral_congr fun s => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun l => ?_
  unfold finDens
  dsimp only
  split_ifs <;> simp

theorem near_tendsto : Tendsto (fun k : ℕ => ∑' l, if centralWindow k l then rk k l else 0) atTop (𝓝 2) := by
  have h : ∀ k : ℕ, (∑' l, if centralWindow k l then rk k l else 0) = 2 - far k := by
    intro k
    have h2 : (∑' l, if centralWindow k l then rk k l else 0) + far k = 2 := by
      rw [far, ← ENNReal.tsum_add, ← rk_sum k]
      refine tsum_congr fun l => ?_
      by_cases hw : centralWindow k l <;> simp [hw]
    exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top (by simp) (far_le k)) h2
  simp only [h]
  have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (2 : ℝ≥0∞))) far_tendsto (.inl (by simp))
  simpa using this

def total : ℝ≥0∞ := ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (smooth s) * 2

theorem total_pos : total ≠ 0 := by
  unfold total
  rw [lintegral_mul_const _ measurable_smooth.ennreal_ofReal]
  refine mul_ne_zero ?_ (by simp)
  rw [ne_eq, lintegral_eq_zero_iff measurable_smooth.ennreal_ofReal]
  intro h
  have h1 : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), False := by
    filter_upwards [h] with s hs
    have := smooth_pos s
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hs
    linarith
  rw [ae_iff] at h1
  simp at h1

theorem total_top : total ≠ ⊤ := by
  unfold total
  rw [lintegral_mul_const _ measurable_smooth.ennreal_ofReal]
  refine ENNReal.mul_ne_top (ne_top_of_le_ne_top exp_finite ?_) (by simp)
  exact setLIntegral_mono (by fun_prop) fun s hs => ENNReal.ofReal_le_ofReal (smooth_le hs)

theorem intensity_tendsto : Tendsto (fun P : ℝ => codeIntensity P univ) atTop (𝓝 total) := by
  refine tendsto_of_seq_tendsto fun Q hQ => ?_
  have hpos : ∀ᶠ j in atTop, 0 < Q j := hQ.eventually_gt_atTop 0
  refine Tendsto.congr' (hpos.mono fun j hj => (intensity_eq hj).symm) ?_
  refine tendsto_lintegral_filter_of_dominated_convergence (fun s => ENNReal.ofReal (Real.exp (-s)) * 2) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun j => ((measurable_weight _).ennreal_ofReal.mul ?_)
    exact (Measurable.of_discrete (f := fun k : ℕ => ∑' l, if centralWindow k l then rk k l else 0)).comp (measurable_perim _)
  · refine hpos.mono fun j hj => Eventually.of_forall fun s => ?_
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (weight_le hj)) ?_
    rw [← rk_sum (perim (Q j) s)]
    exact ENNReal.tsum_le_tsum fun l => by split_ifs <;> simp
  · rw [lintegral_mul_const _ (by fun_prop)]
    exact ENNReal.mul_ne_top exp_finite (by simp)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
    refine ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal (weight_tendsto hQ hs)) (.inr (by simp))
      (near_tendsto.comp (perim_large hQ hs)) (.inr (by simp))

/-- The factor z(P). -/
def zed (P : ℝ) : ℝ := (codeIntensity P univ)⁻¹.toReal

theorem zed_eq {P : ℝ} (hP : 0 < P) : ENNReal.ofReal (zed P) = (codeIntensity P univ)⁻¹ :=
  ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 (codeIntensity_pos P505.ring_law hP).ne')

theorem zed_limit : 0 < (total⁻¹).toReal ∧ Tendsto zed atTop (𝓝 (total⁻¹).toReal) :=
  ⟨ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 total_top) (ENNReal.inv_ne_top.2 total_pos),
    (ENNReal.tendsto_toReal (ENNReal.inv_ne_top.2 total_pos)).comp intensity_tendsto.inv⟩

end CriticalFK.P1920
