import CriticalFK.P570OutputBound

/-! (9.11), p.170, for the actual outputs. The constant is fixed before the tolerance. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P570
open I01

/-- (9.11) for the actual outputs. Inputs beside the four of (9.10): the covers, which give the small circuits
that join certificates; edge mesh and closed attainability are not used. -/
theorem E9_11_of_covers (h6 : CriticalFK.I01.L9_6_actual) (hj : CriticalFK.I01.U9_5c_joint_actual)
    (hv : CriticalFK.I01.Visits_actual) (ha : CriticalFK.I01.U9_5a_actual)
    (hs : CoverInput) : CriticalFK.I01.E9_11_actual := by
  intro ξ D hD Ω _ _ x hu h0 h1 hg
  obtain ⟨hV, hC⟩ := h6 ξ D hD Ω x hu h0 h1 hg
  obtain ⟨hE, hpos, hreg⟩ := regular_ae hs hD x h1
  have hCr : ((((x.val.comparison ξ D).C 0).toNNReal : ℝ≥0) : ℝ) = upperReal x.val ξ D := rfl
  have hfac : 0 < outputFactor x.val ξ D := by
    obtain ⟨⟨h1, h2, h3, h4, -⟩, -⟩ := hV
    have hw : 0 < S18.weight ξ.val (modification x.val ξ D).1.offset := Real.rpow_pos_of_pos two_pos _
    unfold outputFactor
    positivity
  refine ⟨outputFactor x.val ξ D, hfac, fun η₀ hη₀ => ?_⟩
  have k := known h6 hj hv ha ξ D hD Ω x hu h0 h1 hg η₀ hη₀
  have hA := k.safe.2.2.2.2.2.2.2.2.2.1
  have hη2 : 2 * (visitChoice x.val ξ D η₀).1 < upperReal x.val ξ D := by
    have := k.eta_lt.trans_le (min_le_right _ _); linarith
  have hu1 := (ha ξ D hD Ω x _ (shifted_safe k.safe (a := 9 * (visitWitness x.val ξ D η₀).A / 10)
    (b := 18 * (visitWitness x.val ξ D η₀).A / 10) (by linarith) (by linarith) (by linarith))
    (upperReal x.val ξ D) _ (by linarith [k.eta_pos]) hη2).2
  have hu2 := (ha ξ D hD Ω x _ (shifted_safe k.safe (a := 12 * (visitWitness x.val ξ D η₀).A / 10)
    (b := 24 * (visitWitness x.val ξ D η₀).A / 10) (by linarith) (by linarith) (by linarith))
    (upperReal x.val ξ D) _ (by linarith [k.eta_pos]) hη2).2
  have hover := field_ae k.ext k.covers.2.2.2.2.1
  filter_upwards [small_eventually k.safe k.eta_pos (C := upperReal x.val ξ D) (fun N => (k.errors.1 N).1)
    k.errors.2.2.1, eventually_ge_atTop 1] with N hsm hN
  rw [outLaw_eq]
  filter_upwards [sample_ae k.ext hu1, sample_ae k.ext hu2, sample_ae k.ext hreg, hover] with ω g1 g2 g3 g4
  refine ⟨fun hn => ?_, fun hr => ?_⟩
  · rw [S18.VisitInput.outputWeight]
    refine Finset.sum_eq_zero fun e _ => indicator_of_notMem (fun h => hn ?_) _
    rw [eligible_eq] at h
    exact h.2
  · rw [relaxed_eq] at hr
    have hr' := measurableCore_subset _ _ hr
    have huniq : ∃ γ₀ : C(ℝ, prototypeChart.1), ∀ γ, S18.ArcGeodesic (visitMetric x.val ξ D ω)
        (visitWitness x.val ξ D η₀).W (visitWitness x.val ξ D η₀).p₀ (visitWitness x.val ξ D η₀).p₁
        ((visitWitness x.val ξ D η₀).length (visitMetric x.val ξ D ω)).toReal γ → γ = γ₀ := by
      rcases relaxed_windows k.safe k.eta_pos hη2 hsm hr' with h | h
      exacts [⟨_, g1 h⟩, ⟨_, g2 h⟩]
    refine (output_bound k hCr hE hpos hN g3 hsm huniq (g4 N) hr').trans (ENNReal.ofReal_le_ofReal ?_)
    rw [A_eq]
    have := k.eta_lt.trans_le (min_le_left _ _)
    gcongr

theorem E9_11_actual_of (h6 : CriticalFK.I01.L9_6_actual) (hj : CriticalFK.I01.U9_5c_joint_actual)
    (hv : CriticalFK.I01.Visits_actual) (ha : CriticalFK.I01.U9_5a_actual)
    (hs : CriticalFK.I01.OrdinaryShortcutInput) : CriticalFK.I01.E9_11_actual :=
  E9_11_of_covers h6 hj hv ha (coverInput_of hs)

end CriticalFK.P570
