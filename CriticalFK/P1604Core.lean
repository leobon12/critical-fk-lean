import CriticalFK.P1604Zero
import CriticalFK.P1433
import CriticalFK.P1413Class
import CriticalFK.P348Class

/-! P1604: near a compact set without the marks 0 and 1 the field of the critical sphere with a Gaussian height has the
SAME null sets as the ordinary field with a free height. One direction is `P1413.state_free`. For the other one the set
where the density does not vanish is invariant under all smooth shifts (`P1433.Gap2_of`), hence trivial. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1604
open S01 MoT.S03S2 LQGMetric.MarkovZB

/-- The field of the sphere with its height. -/
def real : Measure PlaneField := ((ST2.Pcrit : Measure ST2.State).prod (gaussianReal 0 1)).map
  fun p => shift (ST2.localField 2 p.1.1) p.2

theorem measurable_realMap : Measurable fun p : ST2.State × ℝ => shift (ST2.localField 2 p.1.1) p.2 :=
  Lib.N25_2.measurable_shiftMap.comp (((P11.measurable_localField 2).comp
    (continuous_fst.measurable.comp measurable_fst)).prodMk measurable_snd)

instance real_prob : IsProbabilityMeasure real :=
  (Measure.isProbabilityMeasure_map_iff measurable_realMap.aemeasurable).2 inferInstance

theorem real_smooth {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    real.map (fun h => h + regular ⊤ f) ≪ real := P1433.Gap2_of f hf hc

theorem l28 : S01.L2_8 := P266.limit_law.2

variable {V : Window}

/-- The first direction. -/
theorem real_ac (ρ : Test V) (hK : IsCompact (closure (points V))) (hV : closure (points V) ⊆ points sampledPlaneWindow)
    (hne : (points V).Nonempty) (hρ : (∫ z : ℂ, ρ z) = 1) :
    real.map (restrictField V) ≪ S15.ordinaryHeightLaw V ρ := by
  have mR : Measurable (restrictField (U := ⊤) V) := Lib.N2_3R.measurable_restrictField le_top
  refine Measure.AbsolutelyContinuous.mk fun F hF h0 => ?_
  have h1 := P1413.state_free P266.limit_law.1 P1433.ends P1433.l22 l28 ρ hK hV hne hρ hF h0
  rw [measure_eq_zero_iff_ae_notMem, ae_map_iff (p := fun k => k ∉ F) mR.aemeasurable hF.compl, real,
    ae_map_iff (p := fun h => restrictField V h ∉ F) measurable_realMap.aemeasurable (mR hF.compl)]
  refine (Measure.ae_prod_iff_ae_ae ((mR.comp measurable_realMap) hF.compl)).2 (h1.mono fun s hs => ?_)
  refine ((P35.ae_congr_class P1413.gaussian_class).2 hs).mono fun c hc => ?_
  change restrictField V (shift _ c) ∉ F
  rwa [P02.restrictField_shift_general le_top]

/-- **The other direction.** -/
theorem ac_real (ρ : Test V) (hK : IsCompact (closure (points V))) (hV : closure (points V) ⊆ points sampledPlaneWindow)
    (hne : (points V).Nonempty) (hρ : (∫ z : ℂ, ρ z) = 1) :
    S15.ordinaryHeightLaw V ρ ≪ real.map (restrictField V) := by
  obtain ⟨r, hr, hVr⟩ : ∃ r : ℝ, 0 < r ∧ closure (points V) ⊆ Metric.ball 0 r := by
    obtain ⟨s, h⟩ := hK.isBounded.subset_ball 0
    exact ⟨max s 1, lt_max_of_lt_right one_pos, h.trans (Metric.ball_subset_ball (le_max_left _ _))⟩
  let D : Window := diskWindow 0 r
  have hVD : V ≤ D := subset_closure.trans hVr
  have hG := P53.disk_greenian 0 hr
  have hP : IsProbabilityMeasure (zb D) := P53.disk_probability 0 hr
  have mR : Measurable (restrictField (U := ⊤) V) := Lib.N2_3R.measurable_restrictField le_top
  have mD : Measurable (restrictField (U := D) V) := Lib.N2_3R.measurable_restrictField hVD
  set ν := real.map (restrictField V) with hν
  set m := (zb D).map (restrictField V) with hm
  have hνp : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff mR.aemeasurable).2 inferInstance
  have hmp : IsProbabilityMeasure m := (Measure.isProbabilityMeasure_map_iff mD.aemeasurable).2 inferInstance
  have hcl : S14.SameFieldClass (S15.ordinaryHeightLaw V ρ) m := P348.height_class hr hK hVr hne ρ hρ
  have hνm : ν ≪ m := (real_ac ρ hK hV hne hρ).trans hcl.1
  refine hcl.1.trans ?_
  -- the set where the density does not vanish
  let p := ν.rnDeriv m
  have mp : Measurable p := Measure.measurable_rnDeriv ν m
  have hd : m.withDensity p = ν := Measure.withDensity_rnDeriv_eq ν m hνm
  let B : Set (Fld V) := {k | p k ≠ 0}
  have hB : MeasurableSet B := (mp (measurableSet_singleton 0)).compl
  have null_iff : ∀ {F : Set (Fld V)}, MeasurableSet F → (ν F = 0 ↔ ∀ᵐ k ∂m, k ∈ B → k ∉ F) := by
    intro F hF
    rw [← hd, withDensity_apply_eq_zero mp, measure_eq_zero_iff_ae_notMem]
    exact eventually_congr (ae_of_all _ fun k => not_and)
  have hBc : ν Bᶜ = 0 := (null_iff hB.compl).2 (ae_of_all _ fun k hk h => h hk)
  -- one direction of the invariance
  have one : ∀ {f : ℂ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f → ∀ᵐ k ∂m, k ∈ B → P1413.bump V f k ∈ B := by
    intro f hf hc
    have mb := P1413.measurable_bump V f
    have h1 : ν.map (P1413.bump V f) ≪ ν := by
      have h := (real_smooth hf hc).map mR
      rw [Measure.map_map mR (Lib.N25_2.measurable_add_fld _)] at h
      have e : restrictField V ∘ (fun h : PlaneField => h + regular ⊤ f) = P1413.bump V f ∘ restrictField (U := ⊤) V := by
        funext h
        change restrictField V (h + regular ⊤ f) = restrictField V h + regular V f
        rw [rest_add le_top, rest_reg le_top (hf.continuous.locallyIntegrable.locallyIntegrableOn _)]
      rwa [e, ← Measure.map_map mb mR] at h
    have h2 := h1 hBc
    rw [Measure.map_apply mb hB.compl] at h2
    exact ((null_iff (mb hB.compl)).1 h2).mono fun k hk hkB => not_not.1 (hk hkB)
  have hA : MeasurableSet (restrictField (U := D) V ⁻¹' B) := mD hB
  have eθ : ∀ (θ : zsSub (D : Set ℂ)) (h : Fld D), restrictField V (h + regular D θ.1) = P1413.bump V θ.1 (restrictField V h) := by
    intro θ h
    rw [rest_add hVD, rest_reg hVD (theta_loc θ)]; rfl
  have hinv : ∀ θ : zsSub (D : Set ℂ), ∀ᵐ h ∂zb D, (h ∈ restrictField (U := D) V ⁻¹' B ↔
      h + regular D θ.1 ∈ restrictField (U := D) V ⁻¹' B) := by
    intro θ
    have a1 := ae_of_ae_map mD.aemeasurable (one θ.2.1 θ.2.2.1)
    have a2 := ae_of_ae_map mD.aemeasurable (one (f := fun z => -θ.1 z) θ.2.1.neg θ.2.2.1.neg)
    have a3 := ae_of_ae_map (Lib.N25_2.measurable_add_fld _).aemeasurable ((shift_ac hG.2 hG.1 θ).ae_le a2)
    filter_upwards [a1, a3] with h b1 b2
    change restrictField V h ∈ B ↔ restrictField V (h + regular D θ.1) ∈ B
    change restrictField V (h + regular D θ.1) ∈ B → P1413.bump V (fun z => -θ.1 z) (restrictField V (h + regular D θ.1)) ∈ B at b2
    rw [eθ] at b2 ⊢
    refine ⟨b1, fun hb => ?_⟩
    have b3 := b2 hb
    have e : P1413.bump V (fun z => -θ.1 z) (P1413.bump V θ.1 (restrictField V h)) = restrictField V h := by
      have := P1413.bump_neg (V := V) (g := fun z => -θ.1 z) θ.2.1.continuous.neg (restrictField V h)
      simpa only [neg_neg] using this
    rwa [e] at b3
  have hmA : zb D (restrictField (U := D) V ⁻¹' B) = m B := (Measure.map_apply mD hB).symm
  have h1 : m B = 1 := by
    rcases zero_one hG.2 hG.1 hA hinv with h | h
    · exfalso
      rw [hmA] at h
      have h2 := hνm h
      have h3 := measure_univ_le_add_compl (μ := ν) B
      rw [h2, hBc, measure_univ, add_zero] at h3
      exact absurd h3 (by simp)
    · rwa [hmA] at h
  have h2 : ∀ᵐ k ∂m, k ∈ B := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff hB).2 h1
  refine Measure.AbsolutelyContinuous.mk fun F hF h0 => ?_
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h2, (null_iff hF).1 h0] with k a b using b a

end CriticalFK.P1604
#print axioms CriticalFK.P1604.ac_real
