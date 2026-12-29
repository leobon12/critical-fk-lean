import CriticalFK.P356Whole
import CriticalFK.P54NonDirac

/-! U8.6b and U8.6pack. The maximum bound of U8.6pack comes from a negative moment of the mass and
a positive fractional moment of the zero-boundary mass; the independent masses are read from one
atomless coordinate of the field. No packing is used. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open MoT.Anc (ballW)
open scoped ENNReal NNReal Classical
namespace CriticalFK.P356
open P94 (ExpTail)

abbrev refLaw : Measure (Fld S16.unitWindow) :=
  S01.wholePlaneLaw.map (restrictField S16.unitWindow)

theorem measurable_rest : Measurable (restrictField S16.unitWindow : PlaneField → _) :=
  Lib.N2_3R.measurable_restrictField le_top

instance refLaw_prob : IsProbabilityMeasure refLaw := by
  have := P52.wholePlane_probability
  exact (Measure.isProbabilityMeasure_map_iff measurable_rest.aemeasurable).2 inferInstance

theorem measurable_mass {W : Window} : Measurable fun h : Fld W =>
    S01.criticalChaos h (Metric.ball (0 : ℂ) (1/4)) :=
  (Measure.measurable_coe measurableSet_ball).comp (P53.measurable_criticalChaos _)

theorem measurable_unitMass : Measurable S16.unitMass := measurable_mass.ennreal_toReal

theorem unitMass_nonneg (h : Fld S16.unitWindow) : 0 ≤ S16.unitMass h := ENNReal.toReal_nonneg

theorem ofReal_unitMass (h : Fld S16.unitWindow) :
    ENNReal.ofReal (S16.unitMass h) = S01.criticalChaos h (Metric.ball (0 : ℂ) (1/4)) := by
  refine ENNReal.ofReal_toReal (ne_of_lt (lt_of_le_of_lt
    (measure_mono Metric.ball_subset_closedBall)
    ((P53.criticalChaos_localMeasure h).2 _ (isCompact_closedBall _ _) ?_)))
  rw [points_unit]
  exact Metric.closedBall_subset_ball (by norm_num)

theorem ref_tails : Up refLaw (fun h => ENNReal.ofReal (S16.unitMass h)) ∧
    Lo refLaw (fun h => ENNReal.ofReal (S16.unitMass h)) := by
  obtain ⟨⟨C, c, hC, hc, h1⟩, ⟨D, d, hD, hd, h2⟩⟩ := whole_tails
  simp only [ofReal_unitMass]
  refine ⟨⟨C, c, hC, hc, fun b => ?_⟩, ⟨D, d, hD, hd, fun b => ?_⟩⟩
  · rw [Measure.map_apply measurable_rest (measurableSet_lt measurable_const measurable_mass)]
    exact h1 b
  · rw [Measure.map_apply measurable_rest (measurableSet_lt measurable_mass measurable_const)]
    exact h2 b

theorem dir_up : ∀ W : Window, W = ballW 0 1 → IsProbabilityMeasure (gffLaw W fun _ => 0) ∧
    Up (gffLaw W fun _ => 0) (fun h => S01.criticalChaos h (Metric.ball (0 : ℂ) (1/4))) := by
  rintro _ rfl
  obtain ⟨p, hp, h⟩ := dirichlet_pos
  exact ⟨(disk_facts one_pos).1, up_of_moment measurable_mass hp h⟩

theorem ref_pos : ∀ᵐ h ∂refLaw, 0 < S16.unitMass h := by
  have h := (L2_2_proved S16.unitWindow refLaw refLaw_prob
    (P52.wholePlane_restrict_localAC _)).1.2.1
  filter_upwards [h] with h hh
  rw [← ENNReal.ofReal_pos, ofReal_unitMass]
  refine hh.2.2 _ Metric.isOpen_ball ?_ ⟨0, Metric.mem_ball_self (by norm_num)⟩
  rw [points_unit]
  exact Metric.ball_subset_ball (by norm_num)

theorem U8_6b_of : CriticalFK.S16.U8_6b := by
  obtain ⟨hU, hL⟩ := ref_tails
  refine ⟨ref_pos, ?_, ?_, fun k => log_moments measurable_unitMass unitMass_nonneg hU hL k⟩
  · obtain ⟨c, hc, h⟩ := moment_of_up hU
    have hs : 0 < min (c / 2) (1 / 2) := by positivity
    refine ⟨min (c / 2) (1 / 2), hs, (min_le_right _ _).trans_lt (by norm_num), ?_⟩
    refine ⟨(measurable_unitMass.pow_const _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun h => Real.rpow_nonneg (unitMass_nonneg h) _)]
    simp only [← ENNReal.ofReal_rpow_of_nonneg (unitMass_nonneg _) hs.le]
    exact h _ hs ((min_le_left _ _).trans_lt (by linarith))
  · obtain ⟨C, s, hC, hs, h1⟩ := hU
    obtain ⟨D, c, hD, hc, h2⟩ := hL
    refine ⟨s, c, C + D + 1, 1, 1, 0, hs, hc, by positivity, one_pos, one_pos, le_rfl,
      fun m => ⌈Real.exp (2 * c * m)⌉₊, fun m hm => ⟨?_, ?_, ?_⟩⟩
    · rw [one_mul]; exact Nat.le_ceil _
    · refine (measure_mono fun h hh => ?_).trans ((h1 m).trans (ENNReal.ofReal_le_ofReal ?_))
      · have h3 : m < Real.log (S16.unitMass h) := hh
        have h4 : 0 < S16.unitMass h := (unitMass_nonneg h).lt_of_ne fun h0 => by
          rw [← h0, Real.log_zero] at h3; linarith
        exact (ENNReal.ofReal_lt_ofReal_iff h4).2 ((Real.lt_log_iff_exp_lt h4).1 h3)
      · rw [neg_mul]; gcongr; linarith
    · refine (measure_mono fun h hh => ?_).trans ((h2 m).trans (ENNReal.ofReal_le_ofReal ?_))
      · have h3 : Real.log (S16.unitMass h) < -m := hh
        have h4 : 0 < S16.unitMass h := (unitMass_nonneg h).lt_of_ne fun h0 => by
          rw [← h0, Real.log_zero] at h3; linarith
        exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).2 ((Real.log_lt_iff_lt_exp h4).1 h3)
      · have h5 : 0 ≤ (1 - 1 : ℝ) ^ ⌈Real.exp (2 * c * m)⌉₊ := by rw [sub_self]; positivity
        have h6 : D * Real.exp (-(c * m)) ≤ (C + D + 1) * Real.exp (-(c * m)) := by
          gcongr; linarith
        rw [neg_mul]; linarith

theorem exists_copies (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∃ V : ℕ → Fld S16.unitWindow → ℝ, (∀ n, Measurable (V n)) ∧
      (∀ n, refLaw.map (V n) = ν) ∧ iIndepFun V refLaw := by
  have hne : (points S16.unitWindow).Nonempty := by
    rw [points_unit]; exact ⟨0, Metric.mem_ball_self one_pos⟩
  obtain ⟨ρ, -⟩ := P40.exists_pin S16.unitWindow hne
  obtain ⟨ψ, hψ⟩ := P54.pinnedReference_null_fiber S16.unitWindow
    (by rw [points_unit]; exact Metric.isBounded_ball) hne ρ
  have hev := LQGMetric.measurable_distOn_apply ψ
  refine exists_iid (T := fun h => S01.pin ρ h ψ) (hev.comp (P40.measurable_pin ρ))
    (fun a => ?_) ν
  have h1 := hψ a
  have hS : MeasurableSet {h : Fld S16.unitWindow | h ψ = a} := hev (measurableSet_singleton a)
  have hm : Measurable fun h : PlaneField => S01.pin ρ (restrictField S16.unitWindow h) :=
    (P40.measurable_pin ρ).comp measurable_rest
  rw [S01.pinnedReference, Measure.map_apply hm hS] at h1
  have hS' : MeasurableSet ((fun h : Fld S16.unitWindow => S01.pin ρ h ψ) ⁻¹' {a}) :=
    (hev.comp (P40.measurable_pin ρ)) (measurableSet_singleton a)
  rw [refLaw, Measure.map_apply measurable_rest hS']
  exact h1

theorem U8_6pack_of : CriticalFK.S16.U8_6pack := by
  obtain ⟨-, D, q, hD, hq, hlo⟩ := ref_tails
  obtain ⟨hprob, C, s, hC, hs, hup⟩ := dir_up S16.unitWindow unit_eq
  have hν : IsProbabilityMeasure ((gffLaw S16.unitWindow fun _ => 0).map S16.unitMass) :=
    (Measure.isProbabilityMeasure_map_iff measurable_unitMass.aemeasurable).2 hprob
  obtain ⟨V, hV, hVl, hVi⟩ := exists_copies ((gffLaw S16.unitWindow fun _ => 0).map S16.unitMass)
  refine ⟨1 / q + 3 / s, 1, 1, by positivity, one_pos, one_pos, fun c hc _ => ?_⟩
  set C₀ : ℝ := 1 / q + 3 / s with hC₀
  have hq1 : 1 ≤ q * C₀ := by
    have h1 : q * C₀ = 1 + 3 * q / s := by rw [hC₀]; field_simp
    rw [h1]; linarith [show 0 < 3 * q / s by positivity]
  have hs1 : 3 ≤ s * C₀ := by
    have h1 : s * C₀ = 3 + s / q := by rw [hC₀]; field_simp; ring
    rw [h1]; linarith [show 0 < s / q by positivity]
  let N : ℝ → ℕ := fun m => ⌈Real.exp (2 * c * m)⌉₊
  let H : ℝ → Set (Fld S16.unitWindow) := fun m => ⋂ j : Fin (N m),
    {h | 1 * Real.exp (-(4 + 2 * C₀) * c * m) * V j h ≤ S16.unitMass h}
  refine ⟨D + 2 * C + 1, 0, by positivity, N, fun m j => V j, H, fun m hm => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [one_mul]; exact Nat.le_ceil _
  · exact MeasurableSet.iInter fun j =>
      measurableSet_le ((hV j).const_mul _) measurable_unitMass
  · set a : ℝ := (2 + C₀) * (c * m) with ha
    have hcm : 0 ≤ c * m := mul_nonneg hc.le hm
    have hsub : (H m)ᶜ ⊆ {h | ENNReal.ofReal (S16.unitMass h) < ENNReal.ofReal (Real.exp (-a))} ∪
        ⋃ j : Fin (N m), V j ⁻¹' Ioi (Real.exp a) := by
      intro h hh
      by_contra hc'
      rw [mem_union, not_or] at hc'
      refine hh (mem_iInter.2 fun j => ?_)
      have h1 : Real.exp (-a) ≤ S16.unitMass h := by
        by_contra hlt
        exact hc'.1 ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).2 (not_le.1 hlt))
      have h2 : V j h ≤ Real.exp a := by
        by_contra hlt
        exact hc'.2 (mem_iUnion.2 ⟨j, not_le.1 hlt⟩)
      show 1 * Real.exp (-(4 + 2 * C₀) * c * m) * V j h ≤ S16.unitMass h
      calc _ ≤ 1 * Real.exp (-(4 + 2 * C₀) * c * m) * Real.exp a := by gcongr
        _ = Real.exp (-a) := by rw [one_mul, ← Real.exp_add]; congr 1; rw [ha]; ring
        _ ≤ _ := h1
    have hV1 : ∀ j : Fin (N m), refLaw (V j ⁻¹' Ioi (Real.exp a)) ≤
        ENNReal.ofReal (C * Real.exp (-(3 * (c * m)))) := by
      intro j
      rw [← Measure.map_apply (hV j) measurableSet_Ioi, hVl,
        Measure.map_apply measurable_unitMass measurableSet_Ioi]
      refine (measure_mono fun h hh => ?_).trans ((hup a).trans (ENNReal.ofReal_le_ofReal ?_))
      · show ENNReal.ofReal (Real.exp a) < S01.criticalChaos h (Metric.ball (0 : ℂ) (1/4))
        rw [← ofReal_unitMass]
        exact (ENNReal.ofReal_lt_ofReal_iff ((Real.exp_pos _).trans hh)).2 hh
      · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
        have : 3 * (c * m) ≤ s * C₀ * (c * m) := mul_le_mul_of_nonneg_right hs1 hcm
        have h0 : 0 ≤ s * (c * m) := by positivity
        rw [ha]; nlinarith
    have hN : (N m : ℝ) ≤ 2 * Real.exp (2 * (c * m)) := by
      have h1 := (Nat.ceil_lt_add_one (Real.exp_pos (2 * c * m)).le).le
      have h2 : 1 ≤ Real.exp (2 * c * m) := Real.one_le_exp (by nlinarith)
      rw [show 2 * (c * m) = 2 * c * m by ring]
      show (⌈Real.exp (2 * c * m)⌉₊ : ℝ) ≤ _
      linarith
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans
      ((add_le_add (hlo a) ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hV1)))).trans ?_))
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : Real.exp (-(q * a)) ≤ Real.exp (-(c * m)) := Real.exp_le_exp.2 (by
      have : 1 * (c * m) ≤ q * C₀ * (c * m) := mul_le_mul_of_nonneg_right hq1 hcm
      have h0 : 0 ≤ q * (c * m) := by positivity
      rw [ha]; nlinarith)
    have e2 : Real.exp (2 * (c * m)) * Real.exp (-(3 * (c * m))) = Real.exp (-(c * m)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e3 : (N m : ℝ) * (C * Real.exp (-(3 * (c * m)))) ≤ 2 * C * Real.exp (-(c * m)) := by
      rw [← e2]
      calc _ ≤ 2 * Real.exp (2 * (c * m)) * (C * Real.exp (-(3 * (c * m)))) := by gcongr
        _ = _ := by ring
    rw [show -c * m = -(c * m) by ring]
    have := mul_le_mul_of_nonneg_left e1 hD
    linarith [Real.exp_pos (-(c * m))]
  · exact fun j => ⟨hV j, hVl j⟩
  · exact hVi.precomp Fin.val_injective
  · have hHm : MeasurableSet (H m) := MeasurableSet.iInter fun j =>
      measurableSet_le ((hV j).const_mul _) measurable_unitMass
    exact ae_restrict_of_forall_mem hHm fun h hh j => mem_iInter.1 hh j

end CriticalFK.P356
