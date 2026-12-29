import CriticalFK.P618Plane
import CriticalFK.P618Pole
import CriticalFK.P618Product
import CriticalFK.P618Vitali

/-! P618: the intensity of the loops around 0 in the plane is `1/π²`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Classical

namespace CriticalFK.P618
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior mapCollection)
open S08 (ChainShape chainCampbell)

/-- Integrals against the Campbell measure. -/
theorem campbell_int (ν : Measure LoopCollection) {G : ℝ × ChainShape → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G x ∂chainCampbell ν = ∫⁻ Γ, ∑' i : Occurrence Γ, (if S08.surroundsZero (occurrenceLoop i) then
      G (S08.logRadius (occurrenceLoop i), S08.normalizedMap (occurrenceLoop i), S08.loopSpan (occurrenceLoop i), S08.nextDrop Γ (occurrenceLoop i))
        else 0) ∂ν := by
  rw [P170.chainCampbell_eq, Measure.lintegral_bind P170.measurable_chainKernel.aemeasurable hG.aemeasurable]
  refine lintegral_congr fun Γ => ?_
  unfold P170.chainKernel
  rw [lintegral_sum_measure]
  refine tsum_congr fun i => ?_
  simp only
  split_ifs
  · rw [lintegral_dirac' _ hG]
  · rw [lintegral_zero_measure]

/-- The same for functions of the radius and the span. -/
theorem campbell_Sm (ν : Measure LoopCollection) {G : ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G (x.1, x.2.2.1) ∂chainCampbell ν = ∫⁻ Γ, Sm (fun L => G (S08.logRadius L, S08.loopSpan L)) Γ ∂ν := by
  rw [campbell_int ν (G := fun x => G (x.1, x.2.2.1)) (by fun_prop)]
  rfl

theorem lp_le (h : S43.U6_1a) (L : Loop) : lp L ≤ ENNReal.ofReal (phi tau) * lw L := psi_le (tau_exit h) _

instance whole_prob : IsProbabilityMeasure S49.whole := inferInstanceAs (IsProbabilityMeasure (S49.wholeP : Measure LoopCollection))

/-- The lower bound. -/
theorem lp_ge (h : S43.U6_1a) (hE : S49.E1_loops) : 1 ≤ ∫⁻ Γ, Sm lp Γ ∂S49.whole := by
  obtain ⟨C, hC, hb⟩ := disk_bounds h
  set a := ENNReal.ofReal (phi tau) with ha
  have hat : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpow : Tendsto (fun x : ℝ => ENNReal.ofReal (x ^ (-bb))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_rpow_neg_atTop bb_pos)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hδ : (0 : ℝ≥0∞) < ((ε / 4 : NNReal) : ℝ≥0∞) := ENNReal.coe_pos.2 (by positivity)
  set δ : ℝ≥0∞ := ((ε / 4 : NNReal) : ℝ≥0∞) with hδdef
  have h4 : δ + (δ + (δ + δ)) = ε := by
    rw [hδdef, ← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_add]; congr 1; ext; push_cast; ring
  -- the truncation
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℕ, 0 < M ∧ (M : ℝ≥0∞)⁻¹ * (a ^ 2 * C) ≤ δ := by
    have ht : Tendsto (fun M : ℕ => (M : ℝ≥0∞)⁻¹ * (a ^ 2 * C)) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.mul_const (b := a ^ 2 * C) ENNReal.tendsto_inv_nat_nhds_zero (Or.inr (ENNReal.mul_ne_top (ENNReal.pow_ne_top hat) hC))
      rwa [zero_mul] at this
    obtain ⟨M, h1, h2⟩ := ((eventually_gt_atTop 0).and (ht.eventually (gt_mem_nhds hδ))).exists
    exact ⟨M, h1, h2.le⟩
  -- the window
  obtain ⟨n, hn⟩ : ∃ n : ℕ, a * (C * ENNReal.ofReal ((Real.exp ((n : ℝ) + 1) / 2) ^ (-bb))) ≤ δ := by
    have h1 : Tendsto (fun n : ℕ => Real.exp ((n : ℝ) + 1) / 2) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).atTop_div_const two_pos
    have ht : Tendsto (fun n : ℕ => a * (C * ENNReal.ofReal ((Real.exp ((n : ℝ) + 1) / 2) ^ (-bb)))) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (a := a) (ENNReal.Tendsto.const_mul (a := C) (hpow.comp h1) (Or.inr hC)) (Or.inr hat)
      rwa [mul_zero, mul_zero] at this
    obtain ⟨n, h2⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
    exact ⟨n, h2.le⟩
  -- the radius
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℝ, ∀ R ≥ R₁, 1 ≤ R → psi tau (Real.log R) ≤ δ := by
    have ht : Tendsto (fun R : ℝ => a * ENNReal.ofReal (R ^ (-bb))) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (a := a) hpow (Or.inr hat)
      rwa [mul_zero] at this
    obtain ⟨R₁, h1⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hδ))
    refine ⟨R₁, fun R hR hR1 => (psi_le (tau_exit h) _).trans (le_trans ?_ (h1 R hR).le)⟩
    gcongr
    refine (wt_le _).trans (le_of_eq ?_)
    rw [Real.rpow_def_of_pos (by linarith)]; congr 1; ring
  obtain ⟨R, hRR, hR1, ν, hν, hW⟩ := near_trunc h hE measurable_lp ((n : ℝ) + 1) (by positivity) M hM0
    (show (0 : ℝ) < ((ε / 4 : NNReal) : ℝ) from NNReal.coe_pos.2 (by positivity)) R₁
  obtain ⟨-, b2, b3, b4⟩ := hb R (by linarith) ν hν
  set ρ := Real.exp ((n : ℝ) + 1) with hρ
  have hMne : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast hM0.ne'
  have m1 : Measurable fun Γ => min (Sm (ins ρ lp) Γ) (M : ℝ≥0∞) := (measurable_Sm (measurable_lp.indicator (measurableSet_in _))).min measurable_const
  have m2 : Measurable fun Γ => (M : ℝ≥0∞)⁻¹ * (a ^ 2 * Sm lw Γ ^ 2) := (((measurable_Sm measurable_lw).pow_const 2).const_mul _).const_mul _
  have m3 : Measurable (Sm (out ρ lw)) := measurable_Sm (measurable_lw.indicator (measurableSet_in ρ).compl)
  have hpt : ∀ Γ, Sm lp Γ ≤ min (Sm (ins ρ lp) Γ) M + ((M : ℝ≥0∞)⁻¹ * (a ^ 2 * Sm lw Γ ^ 2) + a * Sm (out ρ lw) Γ) := fun Γ => by
    rw [Sm_split ρ lp Γ, ← add_assoc]
    refine add_le_add ((le_min_add_sq hMne (ENNReal.natCast_ne_top M)).trans ?_) ?_
    · gcongr
      rw [← mul_pow]
      gcongr
      rw [← Sm_smul]
      exact Sm_mono (fun L => (indicator_le_self _ _ _).trans (lp_le h L)) Γ
    · rw [← Sm_smul]
      refine Sm_mono (fun L => ?_) Γ
      unfold out
      by_cases hL : L ∈ {L : Loop | L.trace ⊆ S43.disk ρ}ᶜ
      · rw [indicator_of_mem hL, indicator_of_mem hL]; exact lp_le h L
      · rw [indicator_of_notMem hL]; exact bot_le
  calc 1 ≤ psi tau (Real.log R) + ∫⁻ Γ, Sm lp Γ ∂(ν : Measure LoopCollection) := (b4 hR1).2
    _ ≤ δ + ((∫⁻ Γ, min (Sm (ins ρ lp) Γ) M ∂(ν : Measure LoopCollection)) + ((M : ℝ≥0∞)⁻¹ * (a ^ 2 * C) +
          a * (C * ENNReal.ofReal ((ρ / 2) ^ (-bb))))) := by
        refine add_le_add (hR₁ R hRR hR1) ((lintegral_mono hpt).trans ?_)
        rw [lintegral_add_left m1, lintegral_add_left m2, lintegral_const_mul _ (((measurable_Sm measurable_lw).pow_const 2).const_mul _),
          lintegral_const_mul _ ((measurable_Sm measurable_lw).pow_const 2), lintegral_const_mul _ m3]
        gcongr
        exact b3 ρ (Real.exp_pos _)
    _ ≤ δ + (((∫⁻ Γ, Sm lp Γ ∂S49.whole) + δ) + (δ + δ)) := by
        gcongr
        refine hW.1.trans (add_le_add (lintegral_mono fun Γ => (min_le_left _ _).trans (Sm_mono (fun L => indicator_le_self _ _ _) Γ)) (le_of_eq ?_))
        rw [ENNReal.ofReal_coe_nnreal]
    _ = (∫⁻ Γ, Sm lp Γ ∂S49.whole) + (δ + (δ + (δ + δ))) := by ring
    _ = _ := by rw [h4]

variable (h : S43.U6_1a) (hW : S43.WholePlane) (hM : S43.WholePlaneMobius) (hN : S49.LoopNames) (hE : S49.E1_loops)
include h hW hM hN hE

/-- Bounds in the plane. -/
theorem plane_bounds : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∫⁻ Γ, Sm lw Γ ∂S49.whole ≤ C ∧
    ∀ ρ : ℝ, 0 < ρ → ∫⁻ Γ, Sm (out ρ lw) Γ ∂S49.whole ≤ C * ENNReal.ofReal ((ρ / 2) ^ (-bb)) := by
  obtain ⟨C, hC, hb⟩ := disk_bounds h
  have hp := no_pole hW hM hN
  exact ⟨C, hC, plane_le h hE hp measurable_lw fun R hR ν hν => (hb R (by linarith) ν hν).1,
    fun ρ hρ => plane_le h hE hp (measurable_lw.indicator (measurableSet_in ρ).compl) fun R hR ν hν => (hb R (by linarith) ν hν).2.2.1 ρ hρ⟩

theorem lp_eq : ∫⁻ Γ, Sm lp Γ ∂S49.whole = 1 := by
  obtain ⟨C, -, hb⟩ := disk_bounds h
  exact le_antisymm (plane_le h hE (no_pole hW hM hN) measurable_lp fun R hR ν hν => ((hb R (by linarith) ν hν).2.2.2 hR).1) (lp_ge h hE)

/-- The strip. -/
def strip : Set (ℝ × ChainShape) := {x | x.1 ∈ Ico 0 1}
omit h hW hM hN hE in
theorem measurableSet_strip : MeasurableSet strip := measurable_fst measurableSet_Ico

theorem strip_finite : chainCampbell S49.whole strip ≠ ⊤ := by
  obtain ⟨C, hC, hb, -⟩ := plane_bounds h hW hM hN hE
  have e : chainCampbell S49.whole strip = ∫⁻ x, (Ico (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) x.1 ∂chainCampbell S49.whole := by
    rw [← lintegral_indicator_one measurableSet_strip]; rfl
  rw [e, campbell_Sm S49.whole (G := fun p => (Ico (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) p.1) ((measurable_one.indicator measurableSet_Ico).comp measurable_fst)]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := Real.exp bb)) hC) ?_
  refine le_trans (lintegral_mono fun Γ => ?_) ((lintegral_const_mul _ (measurable_Sm measurable_lw)).trans_le (mul_le_mul_right hb _))
  rw [← Sm_smul]
  refine Sm_mono (fun L => ?_) Γ
  by_cases hL : S08.logRadius L ∈ Ico (0 : ℝ) 1
  · rw [indicator_of_mem hL, Pi.one_apply, lw, wt, if_pos hL.1, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
    have := mul_le_mul_of_nonneg_left hL.2.le bb_pos.le
    linarith
  · rw [indicator_of_notMem hL]; exact bot_le

theorem campbell_prod : chainCampbell S49.whole = (volume : Measure ℝ).prod (((chainCampbell S49.whole).restrict strip).map Prod.snd) :=
  shift_product (fun a => campbell_shift (all_nice hW hM hN) (whole_dil hM hN a)) (strip_finite h hW hM hN hE)

/-- **The intensity.** -/
theorem strip_mass : chainCampbell S49.whole strip = ENNReal.ofReal (1 / Real.pi ^ 2) := by
  set I := chainCampbell S49.whole strip with hI
  have hf := strip_finite h hW hM hN hE
  set Q := ((chainCampbell S49.whole).restrict strip).map Prod.snd with hQ
  have hQu : Q univ = I := by
    rw [hQ, Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
  have hQf : IsFiniteMeasure Q := ⟨by rw [hQu]; exact hf.lt_top⟩
  have h1 : ∫⁻ x, psi tau x.1 ∂chainCampbell S49.whole = 1 := by
    rw [campbell_Sm S49.whole (G := fun p => psi tau p.1) ((measurable_psi tau).comp measurable_fst)]
    exact lp_eq h hW hM hN hE
  have h2 : ∫⁻ x, psi tau x.1 ∂chainCampbell S49.whole = ENNReal.ofReal (Real.pi ^ 2) * I := by
    have hmψ : Measurable fun x : ℝ × ChainShape => psi tau x.1 := (measurable_psi tau).comp measurable_fst
    rw [campbell_prod h hW hM hN hE, lintegral_prod _ hmψ.aemeasurable]
    simp only [lintegral_const]
    rw [← hQ, hQu, lintegral_mul_const _ (measurable_psi tau), lint_psi (tau_exit h)]
  have hpi : (0 : ℝ) < Real.pi ^ 2 := by positivity
  rw [one_div, ENNReal.ofReal_inv_of_pos hpi]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm, ← h2, h1])

#print axioms strip_mass
end CriticalFK.P618
