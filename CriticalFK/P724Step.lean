import CriticalFK.P724Cell

/-! P724, part 11: the bad mass does not depend on the radius, hence it is 0. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P724
open S49 ST3 S10 MoT.S06P3 P626

theorem badM_eq (hU : S43.U6_1a) (δ : ℝ) : badM δ = dirU.prod mu (BadU δ) := by
  unfold badM dirP
  rw [nest_eq hU, Measure.map_prod_map _ _ (meas_restP p_le_u) (meas_GG hU),
    outer_map ((meas_restP p_le_u).prodMap (meas_GG hU)).aemeasurable]
  rfl

theorem badM_le_one (δ : ℝ) : badM δ ≤ 1 := prob_le_one

/-- One step outwards. -/
theorem step (hU : S43.U6_1a) : ∃ n, ∀ δ > 0, badM (δ / rr n) ≤ badM δ := by
  haveI := prob_PP hU
  let S (n : ℕ) : Set (Fld uW) := {h | ∀ δ > 0, badM (δ / rr n) ≤ dirU.prod (P202.fibre uW PP (layer h)) (BadU δ)}
  have hall := fib_bound hU
  obtain ⟨n, hn⟩ : ∃ n, mu (S n) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : mu (⋃ n, S n) = 0 := measure_iUnion_null hcon
    have h2 : ∀ᵐ h ∂mu, h ∈ ⋃ n, S n := hall.mono fun h ⟨n, hn⟩ => mem_iUnion.2 ⟨n, hn⟩
    have h3 : ∀ᵐ h ∂mu, h ∉ ⋃ n, S n := measure_eq_zero_iff_ae_notMem.1 h1
    obtain ⟨h, a, b⟩ := (h2.and h3).exists
    exact b a
  refine ⟨n, fun δ hδ => ?_⟩
  set N := toMeasurable (dirU.prod mu) (BadU δ) with hN
  have mN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hg : Measurable fun k => dirU ((fun Z => (Z, k)) ⁻¹' N) := measurable_measure_prodMk_right mN
  let J : Fld uW → ℝ≥0∞ := fun h => dirU.prod (P202.fibre uW PP (layer h)) N
  have hJ : J = fun h => ∫⁻ k, dirU ((fun Z => (Z, k)) ⁻¹' N) ∂P202.fibre uW PP (layer h) :=
    funext fun h => Measure.prod_apply_symm mN
  have mJ : Measurable J := by rw [hJ]; exact (hg.lintegral_kernel).comp (meas_layer hU)
  have e1 : badM δ = ∫⁻ h, J h ∂mu := by
    rw [badM_eq hU, ← measure_toMeasurable, ← hN, Measure.prod_apply_symm mN, disint (meas_layer hU) hg, hJ]
  have hsub (h : Fld uW) : dirU.prod (P202.fibre uW PP (layer h)) (BadU δ) ≤ J h := measure_mono (subset_toMeasurable _ _)
  have hlow : ∀ᵐ h ∂mu, badM δ ≤ J h := by
    filter_upwards [hall] with h hh
    obtain ⟨m, hm⟩ := hh
    refine (badM_mono ?_).trans ((hm δ hδ).trans (hsub h))
    exact (le_div_iff₀ (rr_mem m).1).2 (mul_le_of_le_one_right hδ.le (rr_mem m).2.le)
  by_contra hlt
  push Not at hlt
  set T : Set (Fld uW) := {h | badM (δ / rr n) ≤ J h} with hT
  have mT : MeasurableSet T := measurableSet_le measurable_const mJ
  have hTn : mu T ≠ 0 := fun h0 => hn (measure_mono_null (fun h hh => (hh δ hδ).trans (hsub h)) h0)
  have ha : badM δ ≠ ⊤ := ((badM_le_one δ).trans_lt ENNReal.one_lt_top).ne
  have h1 : ∫⁻ h, (badM δ + T.indicator (fun _ => badM (δ / rr n) - badM δ) h) ∂mu ≤ badM δ := by
    conv_rhs => rw [e1]
    refine lintegral_mono_ae ?_
    filter_upwards [hlow] with h hh
    by_cases hm : h ∈ T
    · rw [indicator_of_mem hm, add_tsub_cancel_of_le hlt.le]; exact hm
    · rw [indicator_of_notMem hm, add_zero]; exact hh
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_indicator_const mT] at h1
  have h2 : (badM (δ / rr n) - badM δ) * mu T = 0 := by
    have := ENNReal.le_sub_of_add_le_left ha h1
    rwa [tsub_self, nonpos_iff_eq_zero] at this
  rcases mul_eq_zero.1 h2 with h | h
  · exact absurd (tsub_eq_zero_iff_le.1 h) (not_le.2 hlt)
  · exact hTn h

/-- **No bad pairs in the disk.** -/
theorem badM_zero (hU : S43.U6_1a) (hl : E1_loops) (h1 : PlaneAE InnerRegular) (h2 : PlaneAE PlaneOuterRegular)
    (h3 : PlaneAE PlaneLengthsEqual) : badM 1 = 0 := by
  obtain ⟨n, hn⟩ := step hU
  obtain ⟨r0, r1⟩ := rr_mem n
  have hit (δ : ℝ) (hδ : 0 < δ) (k : ℕ) : badM (δ / rr n ^ k) ≤ badM δ := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine le_trans ?_ ih
      rw [pow_succ, ← div_div]
      exact hn _ (div_pos hδ (pow_pos r0 k))
  have hle (δ : ℝ) (hδ : 0 < δ) : badM 1 ≤ badM δ := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ r1
    refine (badM_mono ?_).trans (hit δ hδ k)
    exact (le_div_iff₀ (pow_pos r0 k)).2 (by rw [one_mul]; exact hk.le)
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  obtain ⟨δ, hδ, h⟩ := small_bad hl (P38.NestedDisk_of hU) h1 h2 h3 (ε := ε) hε
  rw [zero_add]
  exact (hle δ hδ).trans (h.trans_eq (ENNReal.ofReal_coe_nnreal))

end CriticalFK.P724
