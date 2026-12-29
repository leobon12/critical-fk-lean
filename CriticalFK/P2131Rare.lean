import CriticalFK.P2131Hide
import CriticalFK.P1836
import CriticalFK.P705Blue

/-! P2131: rarely a long loop has a small side (`rare`): proof, see `P2131Hide`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P2131
open I01 ST3 S09 P704 P1830 P1836

variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω}

theorem low_mean (hx : IsSurface κ x) (a : ℝ) (j : ℕ) : ∫⁻ ω, onSample (lift (lowOf a)) (x.primary.finite j ω) ∂x.primary.law =
    x.primary.law {ω | central (x.primary.finite j ω) < a} := by
  have h1 : MeasurableSet {ω | central (x.primary.finite j ω) < a} := finite_measurable hx j (central_measurable a)
  rw [← lintegral_indicator_one h1]
  refine lintegral_congr fun ω => ?_
  rw [low_central]; rfl

/-- The mean of the average, for functions of the loop. -/
theorem markov (hx : IsSurface κ x) (h : ∀ k (c : ST1.F (ST4.size k)), ST1.Interface (ST1.representative c).1.val (ST1.representative c).2 → ℝ≥0∞) (j : ℕ)
    {t : ℝ≥0∞} (h0 : t ≠ 0) (ht : t ≠ ⊤) : x.primary.law {ω | t⁻¹ ≤ average (x.primary.scale j) (lift h) (bare x j ω)} ≤
      t * ∫⁻ ω, onSample (lift h) (x.primary.finite j ω) ∂x.primary.law := by
  have h1 := mul_meas_ge_le_lintegral (μ := x.primary.law) ((average_measurable (lift_borel h) (x.primary.scale j)).comp (bare_measurable hx j)) t⁻¹
  rw [stage_mean (lift_borel h) hx j]
  calc _ = t * (t⁻¹ * x.primary.law {ω | t⁻¹ ≤ average (x.primary.scale j) (lift h) (bare x j ω)}) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul]
    _ ≤ _ := by gcongr; exact h1

/-- If the low loops carry half of the weight, their average is at least 1/2. -/
theorem low_half {P a K : ℝ} (hP : 1 < P) {b : Bare} (hb : massAt P b ≠ 0) (h1 : levelAt P a b ≤ K) (h2 : 2 * K < totalAt P b) :
    2⁻¹ ≤ average P (lift (lowOf a)) b := by
  have ht : 0 < totalAt P b := total_pos hP hb
  have h0 (i : Loops b) : 0 ≤ heftAt P b i := heft_nonneg (by linarith) _ _
  have e1 : ∑ c : Loops b, ENNReal.ofReal (heftAt P b c) * lowOf a b.1 b.2.1 c = ENNReal.ofReal (totalAt P b - levelAt P a b) := by
    have e : totalAt P b - levelAt P a b = ∑ c : Loops b, if side b c < a then heftAt P b c else 0 := by
      rw [totalAt, levelAt, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases h : side b c < a
      · rw [ite_eq_right (not_le.2 h), ite_eq_left h, sub_zero]
      · rw [ite_eq_left (not_lt.1 h), ite_eq_right h, sub_self]
    rw [e, ENNReal.ofReal_sum_of_nonneg fun c _ => by split_ifs; exacts [h0 c, le_rfl]]
    refine Finset.sum_congr rfl fun c _ => ?_
    change _ * (if side b c < a then (1 : ℝ≥0∞) else 0) = _
    split_ifs <;> simp
  rw [average_lift _ hP, e1, ← ENNReal.ofReal_inv_of_pos ht, ← ENNReal.ofReal_mul (inv_nonneg.2 ht.le),
    show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ by rw [ENNReal.ofReal_inv_of_pos two_pos]; simp]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inv_mul_eq_div, le_div_iff₀ ht]
  linarith

/-- One long loop with small side gives a large average. -/
theorem hid_one {P ε a U : ℝ} (hP : 1 < P) {b : Bare} (hU : totalAt P b ≤ U) {c : Loops b}
    (h1 : ε * P ≤ S03.bluePerimeter (ST1.representative b.2.1) c) (h2 : side b c < a) (h3 : 0 < heftAt P b c) :
    (ENNReal.ofReal U)⁻¹ ≤ average P (lift (hidOf P ε a)) b := by
  rw [average_lift _ hP]
  have e1 : (1 : ℝ≥0∞) = ENNReal.ofReal (heftAt P b c) * hidOf P ε a b.1 b.2.1 c := by
    have e2 : hidOf P ε a b.1 b.2.1 c = ENNReal.ofReal (heftAt P b c)⁻¹ := ite_eq_left ⟨h1, h2⟩
    rw [e2, ← ENNReal.ofReal_mul h3.le, mul_inv_cancel₀ h3.ne', ENNReal.ofReal_one]
  calc (ENNReal.ofReal U)⁻¹ = (ENNReal.ofReal U)⁻¹ * 1 := (mul_one _).symm
    _ ≤ (ENNReal.ofReal (totalAt P b))⁻¹ * ∑ c : Loops b, ENNReal.ofReal (heftAt P b c) * hidOf P ε a b.1 b.2.1 c := by
      gcongr
      rw [e1]
      exact Finset.single_le_sum (f := fun c : Loops b => ENNReal.ofReal (heftAt P b c) * hidOf P ε a b.1 b.2.1 c) (fun _ _ => zero_le) (Finset.mem_univ c)

/-- What holds at almost every sample. -/
structure Fair (x : RawSurfaceData Ω) (ω : Ω) : Prop where
  spatial : x.SpatialComparison ω
  marked : P705.GoodMarked (x.sphere ω)
  atoms : ∀ z, ((x.sphere ω).1.1.1.2 : Measure ST3.Sphere) {z} = 0
  length : ∀ i : Occurrence (x.sphere ω).1.1.2, 0 < intrinsicLength (x.sphere ω).1.1.1 (occurrenceLoop i)

theorem fair_ae (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (hx : IsSurface κ x) : ∀ᵐ ω ∂x.primary.law, Fair x ω := by
  have h3 : ∀ᵐ y ∂sphereSamplingLaw, ∀ i : Occurrence y.1.2, 0 < intrinsicLength y.1.1 (occurrenceLoop i) :=
    (P189.length_core h9.1 P192.intrinsic_version_closed).2.2.2
  filter_upwards [comparison_ae hx, sphere_ae hx (P705.good_marked hC h9), sphere_ae hx P705.no_atoms, sphere_ae hx (P192.marked_of_sample h3)] with ω a b c d
  exact ⟨a, b, c, d⟩

theorem level_measurable (P a : ℝ) : Measurable (levelAt P a) :=
  map_measurable fun k c => ∑ i : ST1.Interface (ST1.representative c).1.val (ST1.representative c).2,
    if a ≤ sideOf k c i then heft P (S03.bluePerimeter (ST1.representative c) i) (S03.redPerimeter (ST1.representative c) i) else 0

variable (hx : IsSurface κ x) (hf : ∀ᵐ ω ∂x.primary.law, Fair x ω)
include hx hf

/-- The central loop has rarely a small side. -/
theorem central_rare {η : ℝ≥0∞} (hη : η ≠ 0) : ∃ a : ℝ, 0 < a ∧ ∀ᶠ j in atTop, x.primary.law {ω | central (x.primary.finite j ω) < a} ≤ η := by
  have hp : IsProbabilityMeasure x.primary.law := (P589.surface_core κ x hx).1
  obtain ⟨n, hn⟩ := uniform (μ := x.primary.law) (S := fun n j => {ω | central (x.primary.finite j ω) < 1 / ((n : ℝ) + 1)})
    (fun n j => finite_measurable hx j (central_measurable _))
    (fun n m j hnm ω hω => lt_of_lt_of_le (b := 1 / ((m : ℝ) + 1)) hω (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm))) (by
      filter_upwards [hf] with ω h
      obtain ⟨ε, hε, h1⟩ := central_side h.spatial h.marked
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact ⟨n, h1.mono fun j hj hc => lt_irrefl _ ((hn.trans_le hj).trans hc)⟩) hη
  exact ⟨_, by positivity, hn⟩

/-- The total weight is rarely large. -/
theorem total_rare {η : ℝ≥0∞} (hη : η ≠ 0) : ∃ U : ℝ, 0 < U ∧ ∀ᶠ j in atTop, x.primary.law {ω | U < totalAt (x.primary.scale j) (bare x j ω)} ≤ η := by
  have hp : IsProbabilityMeasure x.primary.law := (P589.surface_core κ x hx).1
  have hP := scale_atTop hx
  have h4 : η / 4 ≠ 0 := by simp [hη]
  have h2 : η / 2 ≠ 0 := by simp [hη]
  obtain ⟨a, ha, h1⟩ := central_rare hx hf h4
  obtain ⟨n, hn⟩ := uniform (μ := x.primary.law) (S := fun n j => {ω | (n : ℝ) < levelAt (x.primary.scale j) a (bare x j ω)})
    (fun n j => measurableSet_lt measurable_const ((level_measurable _ a).comp (bare_measurable hx j)))
    (fun n m j hnm ω hω => lt_of_le_of_lt (b := (m : ℝ)) (Nat.cast_le.2 hnm) hω) (by
      filter_upwards [hf] with ω h
      obtain ⟨K, hK⟩ := level_bounded h.spatial h.atoms hP (scale_nonneg hx) h.length ha
      obtain ⟨n, hn⟩ := exists_nat_ge K
      exact ⟨n, hK.mono fun j hj hc => lt_irrefl _ (hc.trans_le (hj.trans hn))⟩) h2
  refine ⟨2 * (n + 1), by positivity, ?_⟩
  filter_upwards [h1, hn, hP.eventually_gt_atTop 1] with j b1 b2 b3
  have h5 := markov hx (lowOf a) j two_ne_zero ENNReal.ofNat_ne_top
  rw [low_mean hx] at h5
  calc _ ≤ x.primary.law ({ω | (n : ℝ) < levelAt (x.primary.scale j) a (bare x j ω)} ∪
        {ω | 2⁻¹ ≤ average (x.primary.scale j) (lift (lowOf a)) (bare x j ω)}) := by
        refine measure_mono_ae ?_
        filter_upwards [mass_ae hx] with ω h6 (h7 : _ < _)
        rcases lt_or_ge (n : ℝ) (levelAt (x.primary.scale j) a (bare x j ω)) with h8 | h8
        · exact Or.inl h8
        · exact Or.inr (low_half b3 (h6 j) h8 (by linarith))
    _ ≤ η / 2 + 2 * (η / 4) := (measure_union_le _ _).trans (add_le_add b2 (h5.trans (by gcongr)))
    _ = η := by
        rw [show (2 : ℝ≥0∞) * (η / 4) = η / 2 by
          rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_div_assoc, ENNReal.mul_div_mul_left _ _ two_ne_zero ENNReal.ofNat_ne_top]]
        exact ENNReal.add_halves η

/-- **Rarely a long loop has a small side.** -/
theorem rare {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : η ≠ 0) : ∃ a : ℝ, 0 < a ∧ ∀ᶠ j in atTop, x.primary.law {ω | ∃ c : Loops (bare x j ω),
    ε * x.primary.scale j ≤ S03.bluePerimeter (ST1.representative (bare x j ω).2.1) c ∧ 0 < heftAt (x.primary.scale j) (bare x j ω) c ∧
      side (bare x j ω) c < a} ≤ η := by
  have hP := scale_atTop hx
  wlog ht : η ≠ ⊤ generalizing η
  · obtain ⟨a, ha, h⟩ := this one_ne_zero ENNReal.one_ne_top
    exact ⟨a, ha, h.mono fun j hj => by rw [not_not.1 ht]; exact le_top⟩
  have h2 : η / 2 ≠ 0 := by simp [hη]
  have h4 : η / 4 ≠ 0 := by simp [hη]
  have h4t : η / 4 ≠ ⊤ := ENNReal.div_ne_top ht (by norm_num)
  obtain ⟨U, hU, h1⟩ := total_rare hx hf h2
  have hU0 : ENNReal.ofReal U ≠ 0 := (ENNReal.ofReal_pos.2 hU).ne'
  obtain ⟨C, hC, h3⟩ := stage_tail hx
  set θ := (η / 4).toReal with hθ
  have hθ0 : 0 < θ := ENNReal.toReal_pos h4 h4t
  set M := max 1 (U * C / θ) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := by linarith
  have hMU : U * (C / M) ≤ θ := by
    rw [← mul_div_assoc, div_le_iff₀ hM0, ← div_le_iff₀' hθ0]; exact le_max_right _ _
  obtain ⟨D, hD, h5⟩ := inv_mid hε hM1
  have hUD : ENNReal.ofReal U * ENNReal.ofReal D ≠ 0 := mul_ne_zero hU0 (ENNReal.ofReal_pos.2 hD).ne'
  have hUDt : ENNReal.ofReal U * ENNReal.ofReal D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  obtain ⟨a, ha, h6⟩ := central_rare hx hf (η := η / 4 / (ENNReal.ofReal U * ENNReal.ofReal D)) (ENNReal.div_ne_zero.2 ⟨h4, hUDt⟩)
  refine ⟨a, ha, ?_⟩
  filter_upwards [h1, h3, hP.eventually h5, h6, hP.eventually_gt_atTop 1] with j b1 b2 b3 b4 b5
  have h7 := markov hx (hidOf (x.primary.scale j) ε a) j hU0 ENNReal.ofReal_ne_top
  have h8 : ∫⁻ ω, onSample (lift (hidOf (x.primary.scale j) ε a)) (x.primary.finite j ω) ∂x.primary.law ≤
      ENNReal.ofReal (C / M) + ENNReal.ofReal D * x.primary.law {ω | central (x.primary.finite j ω) < a} := by
    refine (lintegral_mono fun ω => hid_central b3 (x.primary.finite j ω)).trans ?_
    have m1 : Measurable fun ω => onSample (lift (lowOf a)) (x.primary.finite j ω) :=
      (onSample_measurable (lift_borel _)).comp (finite_measurable hx j)
    rw [lintegral_add_right _ (m1.const_mul _), lintegral_const_mul _ m1, low_mean hx]
    gcongr
    exact b2 M hM1
  calc _ ≤ x.primary.law ({ω | U < totalAt (x.primary.scale j) (bare x j ω)} ∪
        {ω | (ENNReal.ofReal U)⁻¹ ≤ average (x.primary.scale j) (lift (hidOf (x.primary.scale j) ε a)) (bare x j ω)}) := by
        refine measure_mono_ae ?_
        filter_upwards [mass_ae hx] with ω _ ⟨c, c2, c3, c4⟩
        rcases lt_or_ge U (totalAt (x.primary.scale j) (bare x j ω)) with c5 | c5
        · exact Or.inl c5
        · exact Or.inr (hid_one b5 c5 c2 c4 c3)
    _ ≤ η / 2 + (η / 4 + η / 4) := (measure_union_le _ _).trans (add_le_add b1 (h7.trans ((mul_le_mul_right h8 _).trans ?_)))
    _ = η := by
        rw [show η / 4 + η / 4 = η / 2 by
          rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_div_assoc, ENNReal.mul_div_mul_left _ _ two_ne_zero ENNReal.ofNat_ne_top]]
        exact ENNReal.add_halves η
  rw [mul_add]
  refine add_le_add ?_ ?_
  · rw [← ENNReal.ofReal_mul hU.le, ← ENNReal.ofReal_toReal h4t]
    exact ENNReal.ofReal_le_ofReal hMU
  · rw [← mul_assoc]
    exact (mul_le_mul_right b4 _).trans ENNReal.mul_div_le

end CriticalFK.P2131
