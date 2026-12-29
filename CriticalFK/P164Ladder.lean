import CriticalFK.S08StatementsRoutes
import CriticalFK.F04BoundaryPolarity
import CriticalFK.F04PairMarkov
import CriticalFK.F04RawCauchy
import CriticalFK.F04CauchySmallBall

/-! The ladder assertion. A fixed nonzero point is absent from the closed range
of a symmetric Cauchy path on every compact time interval, and the path is
unbounded below, so that the closed descending range is seen in compact time. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P164

theorem rawCauchyLaw_spec : F04.IsCauchyPairLaw S07.rawCauchyLaw := by
  have h : ∃ P : Measure S07.RawPath, S07.IsRawCauchyLaw P := F04.raw_cauchy_exists
  unfold S07.rawCauchyLaw
  rw [dite_eq_left h]
  exact h.choose_spec

lemma measurable_coordinate (a : S07.Side) : Measurable (S07.coordinate a) := by
  cases a
  · exact measurable_fst
  · exact measurable_snd

lemma coord_measurable (a : S07.Side) (t : ℝ≥0) :
    Measurable (fun w : F04.CadlagPath => S07.coordinate a (w.val t)) :=
  (measurable_coordinate a).comp ((measurable_pi_apply t).comp measurable_subtype_coe)

lemma coord_cadlag (a : S07.Side) (w : F04.CadlagPath) :
    IsCadlag (fun t => S07.coordinate a (w.val t)) := by
  cases a
  · exact w.2.continuous_comp continuous_fst
  · exact w.2.continuous_comp continuous_snd

lemma coord_levy {P : Measure F04.CadlagPath} (hP : F04.IsCauchyPairLaw P) (a : S07.Side) :
    MoT.Lev.IsLevy (fun t w => S07.coordinate a (w.val t)) P := by
  cases a
  · exact hP.2.1
  · exact hP.2.2.1

lemma coord_law {P : Measure F04.CadlagPath} (hP : F04.IsCauchyPairLaw P) (a : S07.Side)
    (t : ℝ≥0) : HasLaw (fun w => S07.coordinate a (w.val t))
      (cauchyMeasure 0 (F04.cauchyTimeScale t)) P := by
  cases a
  · exact hP.2.2.2.2.1 t
  · exact hP.2.2.2.2.2 t

/-- Every fixed nonzero level is separated from the path on compact times. -/
theorem raw_avoids {P : Measure F04.CadlagPath} (hP : F04.IsCauchyPairLaw P) (a : S07.Side)
    {c : ℝ} (hc : c ≠ 0) :
    ∀ᵐ w ∂P, ∀ M : ℝ≥0, ∃ ε : ℝ, 0 < ε ∧
      ∀ t ≤ M, ε ≤ |S07.coordinate a (w.val t) - c| := by
  let _ := hP.1
  have hJ : Measurable (fun p : ℝ≥0 × F04.CadlagPath => S07.coordinate a (p.2.val p.1)) :=
    (measurable_coordinate a).comp (F04.measurable_cadlag_evaluation.comp measurable_swap)
  filter_upwards [F04.Boundary.scalar_avoids_all_times (coord_levy hP a) hJ
    (fun w => coord_cadlag a w) (coord_law hP a) hc] with w hw
  exact hw.2

/-- Bounded below at all integer times, by a real constant. -/
def boundedBelow : Set (ℝ≥0 → ℝ) := {x | ∃ K : ℕ, ∀ n : ℕ, -(K : ℝ) ≤ x n}

lemma measurableSet_boundedBelow : MeasurableSet boundedBelow := by
  have : boundedBelow = ⋃ K : ℕ, ⋂ n : ℕ, {x : ℝ≥0 → ℝ | -(K : ℝ) ≤ x n} := by
    ext x; simp [boundedBelow]
  rw [this]
  exact .iUnion fun K => .iInter fun n =>
    measurableSet_le measurable_const (measurable_pi_apply _)

/-- The Cauchy law of time `t` charges the far negative half line, uniformly. -/
lemma negative_mass {K : ℝ} (hK : 0 ≤ K) {t : ℝ≥0} (ht : 0 < t) (hKt : 2 * K ≤ t) :
    ENNReal.ofReal (1 / (4 * (1 + (Real.pi / 2) ^ 2))) ≤
      (cauchyMeasure 0 (F04.cauchyTimeScale t)) (Iio (-K)) := by
  have ht' : (0 : ℝ) < t := ht
  have h := F04.SmallBall.interval_lower ht (a := -(t : ℝ)) (b := -K)
    (c := 1 / (2 * (1 + (Real.pi / 2) ^ 2) * (t : ℝ))) (by positivity) (by linarith)
    (fun u hu => F04.SmallBall.density_lower ht (abs_le.mpr ⟨hu.1.le, by linarith [hu.2]⟩))
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (h.trans (measure_mono Ioo_subset_Iio_self))
  have hc : 0 < 1 + (Real.pi / 2) ^ 2 := by positivity
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The scalar path is almost surely unbounded below. -/
theorem raw_unbounded {P : Measure F04.CadlagPath} (hP : F04.IsCauchyPairLaw P) (a : S07.Side) :
    ∀ᵐ w ∂P, (fun t => S07.coordinate a (w.val t)) ∉ boundedBelow := by
  let _ := hP.1
  let X : ℝ≥0 → F04.CadlagPath → ℝ := fun t w => S07.coordinate a (w.val t)
  have hm : ∀ t, Measurable (X t) := coord_measurable a
  let B : Set F04.CadlagPath := {w | (fun t => X t w) ∈ boundedBelow}
  let q : ℝ := 1 / (4 * (1 + (Real.pi / 2) ^ 2))
  have hq : 0 < q := by positivity
  have hq1 : ENNReal.ofReal q ≤ 1 := by
    apply ENNReal.ofReal_le_one.mpr
    dsimp [q]
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg (Real.pi / 2)]
  let BK : ℕ → Set F04.CadlagPath := fun K => {w | ∀ n : ℕ, -(K : ℝ) ≤ X n w}
  have hstep : ∀ K, P (BK K) ≤ (1 - ENNReal.ofReal q) * P B := by
    intro K
    let T : ℕ := 2 * K + 1
    have hT : (0 : ℝ≥0) < (T : ℝ≥0) := by positivity
    have hi := F04.Markov.scalar_past_future (coord_levy hP a) hm (T : ℝ≥0)
    have hsub : BK K ⊆
        (fun w (s : Iic (T : ℝ≥0)) => X s w) ⁻¹' {x | -(K : ℝ) ≤ x ⟨(T : ℝ≥0), mem_Iic.mpr le_rfl⟩} ∩
        (fun w (u : ℝ≥0) => X ((T : ℝ≥0) + u) w - X (T : ℝ≥0) w) ⁻¹' boundedBelow := by
      intro w hw
      refine ⟨hw T, ?_⟩
      obtain ⟨L, hL⟩ := exists_nat_ge ((K : ℝ) + X (T : ℝ≥0) w)
      refine ⟨L, fun n => ?_⟩
      have := hw (T + n)
      push_cast at this
      change -(L : ℝ) ≤ X ((T : ℝ≥0) + n) w - X (T : ℝ≥0) w
      linarith
    have hfut : (fun w (u : ℝ≥0) => X ((T : ℝ≥0) + u) w - X (T : ℝ≥0) w) ⁻¹' boundedBelow ⊆ B := by
      rintro w ⟨L, hL⟩
      let S : ℝ := ∑ n ∈ Finset.range T, |X (n : ℝ≥0) w|
      obtain ⟨L', hL'⟩ := exists_nat_ge ((L : ℝ) + |X (T : ℝ≥0) w| + S)
      have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
      refine ⟨L', fun n => ?_⟩
      change -(L' : ℝ) ≤ X (n : ℝ≥0) w
      rcases lt_or_ge n T with h | h
      · have h1 : |X (n : ℝ≥0) w| ≤ S := Finset.single_le_sum
          (f := fun n : ℕ => |X (n : ℝ≥0) w|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr h)
        have := neg_abs_le (X (n : ℝ≥0) w)
        have h2 := abs_nonneg (X (T : ℝ≥0) w)
        have h3 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
        linarith
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
        have h1 : -(L : ℝ) ≤ X ((T : ℝ≥0) + m) w - X (T : ℝ≥0) w := hL m
        have := neg_abs_le (X (T : ℝ≥0) w)
        push_cast
        linarith
    have hpast : P ((fun w (s : Iic (T : ℝ≥0)) => X s w) ⁻¹'
        {x | -(K : ℝ) ≤ x ⟨(T : ℝ≥0), mem_Iic.mpr le_rfl⟩}) ≤ 1 - ENNReal.ofReal q := by
      have he : (fun w (s : Iic (T : ℝ≥0)) => X s w) ⁻¹'
          {x | -(K : ℝ) ≤ x ⟨(T : ℝ≥0), mem_Iic.mpr le_rfl⟩} = (X (T : ℝ≥0) ⁻¹' Iio (-(K : ℝ)))ᶜ := by
        ext w; simp
      rw [he, prob_compl_eq_one_sub ((hm _) measurableSet_Iio)]
      apply tsub_le_tsub_left
      have hlaw := (coord_law hP a (T : ℝ≥0)).measure_eq (measurableSet_Iio (a := -(K : ℝ)))
      exact (negative_mass (Nat.cast_nonneg K) hT (by push_cast [T]; linarith)).trans_eq hlaw.symm
    calc P (BK K) ≤ _ := measure_mono hsub
      _ = _ := hi.measure_inter_preimage_eq_mul _ _
        (measurableSet_le measurable_const (measurable_pi_apply _)) measurableSet_boundedBelow
      _ ≤ _ := mul_le_mul' hpast (measure_mono hfut)
  have hB : B = ⋃ K, BK K := by
    ext w; simp only [B, BK, boundedBelow, mem_iUnion]; rfl
  have hmono : Monotone BK := fun K L hKL w hw n =>
    (neg_le_neg (Nat.cast_le.mpr hKL)).trans (hw n)
  have hle : P B ≤ (1 - ENNReal.ofReal q) * P B := by
    conv_lhs => rw [hB, hmono.measure_iUnion]
    exact iSup_le hstep
  have h0 : P B = 0 := by
    by_contra hne
    have hlt : (1 - ENNReal.ofReal q) * P B < 1 * P B :=
      ENNReal.mul_lt_mul_left hne (measure_ne_top P B)
        (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.ofReal_pos.mpr hq).ne')
    rw [one_mul] at hlt
    exact absurd hle (not_le.mpr hlt)
  exact measure_eq_zero_iff_ae_notMem.mp h0

/-- The symmetric Cauchy ladder assertion, with no hypothesis. -/
theorem U5_11_ladder_of : S08.U5_11_ladder := by
  intro a u hu
  filter_upwards [raw_avoids rawCauchyLaw_spec a (neg_ne_zero.mpr hu.ne'),
    raw_unbounded rawCauchyLaw_spec a] with w hav hun hcl
  let x : ℝ≥0 → ℝ := fun t => S07.coordinate a (w.val t)
  obtain ⟨K, hK⟩ := exists_nat_ge (u + 1)
  have hn : ∃ n : ℕ, x n < -(K : ℝ) := by
    by_contra h
    push Not at h
    exact hun ⟨K, h⟩
  obtain ⟨N, hN⟩ := hn
  obtain ⟨ε, hε, hsep⟩ := hav (N : ℝ≥0)
  obtain ⟨h, ⟨t, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp hcl (min ε (min 1 u)) (by positivity)
  set m := sInf (Set.range (fun s : Set.Icc (0 : ℝ≥0) t => S07.coordinate a (w.val s))) with hmdef
  rw [Real.dist_eq, sub_neg_eq_add, lt_min_iff, lt_min_iff] at hd
  obtain ⟨hd1, hd2, hd3⟩ := hd
  by_cases hb : BddBelow (Set.range (fun s : Set.Icc (0 : ℝ≥0) t => S07.coordinate a (w.val s)))
  · rcases le_or_gt (N : ℝ≥0) t with hNt | hNt
    · have h1 : m ≤ x N := csInf_le hb ⟨⟨N, zero_le, hNt⟩, rfl⟩
      have := (abs_lt.mp hd2).1
      linarith
    · have hne : (Set.range (fun s : Set.Icc (0 : ℝ≥0) t =>
          S07.coordinate a (w.val s))).Nonempty := ⟨_, ⟨⟨0, le_rfl, zero_le⟩, rfl⟩⟩
      obtain ⟨_, ⟨s, rfl⟩, hs⟩ := exists_lt_of_csInf_lt hne
        (show m < m + (ε - |u + m|) by linarith)
      have h1 : m ≤ S07.coordinate a (w.val s) := csInf_le hb ⟨s, rfl⟩
      have h2 := hsep s (s.2.2.trans hNt.le)
      have h3 : |S07.coordinate a (w.val s) - -u| ≤
          |S07.coordinate a (w.val s) - m| + |u + m| := by
        rw [show S07.coordinate a (w.val s) - -u =
          (S07.coordinate a (w.val s) - m) + (u + m) by ring]
        exact abs_add_le _ _
      rw [abs_of_nonneg (sub_nonneg.mpr h1)] at h3
      linarith
  · rw [hmdef, Real.sInf_of_not_bddBelow hb, add_zero, abs_of_pos hu] at hd3
    exact lt_irrefl _ hd3

#print axioms U5_11_ladder_of

end CriticalFK.P164
