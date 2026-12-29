import CriticalFK.P348Kernel
import CriticalFK.P348Transfer
import CriticalFK.S15StatementsTrials

/-! P348: the statement U8.2-trials: the kernel clause and Proposition 8.1. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P348
open MoT.S03S2 S10 S15

/-- **Proposition 8.1** (all-point conclusion for arbitrary local samplers). -/
theorem aligned_shell : AlignedShellConclusion := by
  intro U R Rlocal g K α hg hm hUR hU hKR hUc hK hα V _ _ cat draw hc hd hv
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · refine ⟨1 / 2, 1, 1, 1, 0, by norm_num, by norm_num, one_pos, one_pos, one_pos, fun E hE => ?_⟩
    intro t I G hI hG hf
    refine ⟨fun _ _ => ∅, fun _ => measurable_const, ?_⟩
    have := P342.exterior_prob Rlocal
    have hp : IsProbabilityMeasure (shellLaw Rlocal) := by unfold shellLaw; infer_instance
    have e : ∀ N, {ω : ShellSample | successfulCover t g ∅ 1 1 1 0 N (G N) ω ∅} = univ := fun N => by
      refine eq_univ_of_forall fun ω => ⟨by simp, by simp, fun i z => by simp⟩
    simp only [e, measure_univ]
    exact tendsto_const_nhds
  obtain ⟨x0, hx0, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  set Rl : ℝ := ‖x0‖ with hRl
  have hKl : ∀ x ∈ K, ‖x‖ ≤ Rl := fun x hx => hmax hx
  have hRlR : Rl < Rlocal := mem_ball_zero_iff.1 (hKR hx0)
  have hRl0 : 0 ≤ Rl := norm_nonneg _
  obtain ⟨F⟩ := exists_fix (R := R) (α := α) (Rl := Rl) hg hUR hU hUc hα hRl0 hc hd hv
  have hμ := F.mesh.1
  have hbase : 2 ≤ g.base := hg.2.2.2.2.2.2.1
  have hRo : 0 < g.outerCircle := by have := F.e.hRo; rwa [F.hRo] at this
  have hne : (points U).Nonempty := by
    refine ⟨(((g.inner + g.outer) / 2 : ℝ) : ℂ), ?_⟩
    obtain ⟨h1, h2, h3, -⟩ := hg
    rw [hU]
    change g.inner < ‖_‖ ∧ ‖_‖ < g.outer
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; constructor <;> linarith
  have hq : (0 : ℝ) < F.q := by exact_mod_cast F.hq
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Rw : ℝ := min ((Rl + Rlocal) / 2) (Rl + 1) with hRw
  have hRw1 : Rl < Rw := lt_min (by linarith) (by linarith)
  have hRw0 : 0 < Rw := by linarith
  have hRw2 : Rw < Rlocal := (min_le_left _ _).trans_lt (by linarith)
  have hRwb : Rw < F.Rb := by have := min_le_right ((Rl + Rlocal) / 2) (Rl + 1); have := F.hRb; have := F.e.hϱ; linarith
  refine ⟨F.q₀, Real.log 2 / 9, α / (2 * F.q), F.w / 4, mult g.enlargement g.gridMesh F.L, F.hq₀.1, F.hq₀.2, by positivity, by positivity, by positivity,
    fun E hE => ?_⟩
  intro t I G hI hG hfail
  obtain ⟨N₁, href⟩ := F.ref hα hm
  obtain ⟨N₂, hin⟩ := F.in_all hU hRw1
  have hpe := P342.exterior_prob Rlocal
  have hps : IsProbabilityMeasure (shellLaw Rlocal) := by unfold shellLaw; infer_instance
  have hpd := P53.disk_probability 0 F.hRb0
  have hpo : IsProbabilityMeasure (omLaw F.Rb) := by unfold omLaw; infer_instance
  have mΦ : Measurable fun ω : ShellSample => (gaugePair (Dk Rw) ω.1, ω.2) := ((P342.measurable_gaugePair _).comp measurable_fst).prodMk measurable_snd
  have mΨ : Measurable fun s : Om F.Rb => (readPair (Dk Rw) s.1, s.2) := ((measurable_readPair hRwb.le).comp measurable_fst).prodMk measurable_snd
  have hrate : Tendsto (fun N : ℕ => ENNReal.ofReal (Real.exp (-(Fix.yy N / 4))) * F.Cf) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => Real.exp (-(Fix.yy N / 4))) atTop (𝓝 0) := by
      refine (tend_exp (a := Real.log 2 / 4) (by positivity)).congr fun N => ?_
      congr 1; unfold Fix.yy; ring
    have h3 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (b := F.Cf) (Or.inr F.Cf_fin)
    simpa using h3
  refine ⟨fun N ω => if N₂ ≤ N then F.SW E N (G N) (gaugePair (Dk Rw) ω.1, ω.2) else ∅, fun N => ?_, ?_⟩
  · by_cases h : N₂ ≤ N
    · simp only [if_pos h]; exact (F.meas_SW hne hE (hin N h (G N))).comp mΦ
    · simp only [if_neg h]; exact measurable_const
  · refine to_one mΦ mΨ (gauge_ac hRw0 hRwb hRw2) hrate (N₀ := max N₁ N₂) (B := fun N => F.BN K E N (G N))
      (fun N hN => F.meas_BN hne hE K (hin N (le_of_max_le_right hN) (G N))) (fun N hNI hN => ?_) (fun N hN => ?_)
    · exact (measure_mono (F.big hne hRwb.le (hin N (le_of_max_le_right hN) (G N)))).trans
        (href N (le_of_max_le_left hN) E hE (G N) (hG N hNI) (hfail N hNI) K hKl)
    · ext ω
      have e : (if N₂ ≤ N then F.SW E N (G N) (gaugePair (Dk Rw) ω.1, ω.2) else ∅) = F.SW E N (G N) (gaugePair (Dk Rw) ω.1, ω.2) :=
        if_pos (le_of_max_le_right hN)
      rw [mem_setOf_eq]
      beta_reduce
      rw [e]
      exact F.gauge hne (hin N (le_of_max_le_right hN) (G N)) ω

/-- **U8.2-trials.** -/
theorem U8_2_trials_of : CriticalFK.S15.U8_2_trials :=
  ⟨fun E V _ _ _ P _ n κ _ selected bad q h1 h2 h3 r hr e => kernel_clause E V P n κ selected bad q h1 h2 h3 r hr e, aligned_shell⟩

end CriticalFK.P348
