import CriticalFK.P1507Green
import CriticalFK.P1507Exit
import CriticalFK.P1507Kernel
import CriticalFK.P1507Path
import CriticalFK.P33Paper
import CriticalFK.P33Likelihood
import CriticalFK.P393
import CriticalFK.P1298Fibre

/-! P1507. For every end point in a compact set the short words with a large excursion are
negligible against all words with this end point. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1507
open I01 P1297

lemma tail : P33.LogTail P33.rawWeight := P393.logTail_of P73.E3_3_of

lemma endpoint_ofReal (n : ℕ) (z : ℤ × ℤ) :
    S12.endpointLaw n {z} = ENNReal.ofReal (P33.endMass P33.rawWeight n z) := by
  rw [P33.ofReal_endMass tail, S12.endpointLaw,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton z)]
  rfl

/-- All words with the end point z have at least the macroscopic mass. -/
lemma total_ge {A : ℝ} : ∃ c P₀ : ℝ, 0 < c ∧ ∀ P ≥ P₀, ∀ z : ℤ × ℤ,
    |(z.1 : ℝ) / P| ≤ A → |(z.2 : ℝ) / P| ≤ A →
      ENNReal.ofReal (c * (F05.peelingTime P / P ^ 2)) ≤
        ∑' u, if wordEndpoint u = z then freeWeight P u else 0 := by
  obtain ⟨c, P₁, hc, H⟩ := P33.joint_mass_ge tail (A := 2) one_pos one_lt_two
    (isCompact_closedBall (0 : ℝ × ℝ) A)
  obtain ⟨P₂, h2⟩ := eventually_atTop.1 (P33.tendsto_peelingTime.eventually_ge_atTop 2)
  refine ⟨Real.exp (-1 / 2) * c / 2, max P₁ (max P₂ 2), by positivity, fun P hP z hz1 hz2 => ?_⟩
  have hP1 : 1 < P := by linarith [(le_max_right P₂ 2).trans ((le_max_right _ _).trans hP)]
  have hT := h2 P ((le_max_left _ _).trans ((le_max_right _ _).trans hP))
  have hzK : S12.scaledEndpoint P z ∈ Metric.closedBall (0 : ℝ × ℝ) A := by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    exact ⟨hz1, hz2⟩
  set T := F05.peelingTime P with hTdef
  have hT0 : 0 < T := by linarith
  let I := Finset.Icc ⌈T⌉₊ ⌊2 * T⌋₊
  have hI : ∀ n ∈ I, T ≤ n ∧ (n : ℝ) ≤ 2 * T := fun n hn =>
    ⟨Nat.ceil_le.1 (Finset.mem_Icc.1 hn).1,
      (Nat.le_floor_iff (by positivity)).1 (Finset.mem_Icc.1 hn).2⟩
  have hcard : T / 2 ≤ (I.card : ℝ) := by
    have a1 := Nat.ceil_lt_add_one hT0.le
    have a2 := Nat.lt_floor_add_one (2 * T)
    have a3 : ⌈T⌉₊ ≤ ⌊2 * T⌋₊ + 1 := by
      have : (⌈T⌉₊ : ℝ) ≤ ⌊2 * T⌋₊ + 1 := by linarith
      exact_mod_cast this
    rw [Nat.card_Icc, Nat.cast_sub a3]; push_cast; linarith
  have hterm : ∀ n ∈ I, ENNReal.ofReal (Real.exp (-1 / 2) * (c / P ^ 2)) ≤
      ENNReal.ofReal (Real.exp (-1 / 2)) * S12.endpointLaw n {z} := by
    intro n hn
    rw [endpoint_ofReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (H P ((le_max_left _ _).trans hP) hP1 n ⟨?_, ?_⟩ z hzK) (Real.exp_pos _).le)
    · exact (le_div_iff₀ hT0).2 (by linarith [(hI n hn).1])
    · exact (div_le_iff₀ hT0).2 (hI n hn).2
  calc _ ≤ ∑ n ∈ I, ENNReal.ofReal (Real.exp (-1 / 2) * (c / P ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        calc _ = T / 2 * (Real.exp (-1 / 2) * (c / P ^ 2)) := by ring
          _ ≤ _ := by gcongr
    _ ≤ ∑ n ∈ I, ENNReal.ofReal (Real.exp (-1 / 2)) * S12.endpointLaw n {z} :=
        Finset.sum_le_sum hterm
    _ = ∑' u : List S08.RawMove, ∑ n ∈ I, ENNReal.ofReal (Real.exp (-1 / 2)) *
          (if u.length = n ∧ wordEndpoint u = z then rawWordWeight u else 0) := by
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [ENNReal.tsum_mul_left, rawWords_endpoint_sum P1298.raw_law]
    _ ≤ _ := by
        refine ENNReal.tsum_le_tsum fun u => ?_
        by_cases hz : wordEndpoint u = z
        · simp only [hz, and_true, ite_true, mul_ite, mul_zero]
          rw [Finset.sum_ite_eq]
          by_cases hu : u.length ∈ I
          · rw [ite_eq_left hu, freeWeight]
            refine mul_le_mul_left ?_ _
            obtain ⟨b1, b2⟩ := hI _ hu
            have b3 : u.length ≠ 0 := by
              intro h0; rw [h0, Nat.cast_zero] at b1; linarith
            rw [S13.positiveCountMass, ite_eq_right b3]
            apply ENNReal.ofReal_le_ofReal
            apply Real.exp_le_exp.2
            have b4 : 1 ≤ (u.length : ℝ) / T := (le_div_iff₀ hT0).2 (by linarith)
            have b5 : (u.length : ℝ) / T ≤ 2 := (div_le_iff₀ hT0).2 b2
            have b6 : ((u.length : ℝ) / T - 1) ^ 2 ≤ 1 := by nlinarith
            linarith
          · rw [ite_eq_right hu]; exact zero_le
        · simp [hz]

theorem ratio {A η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) : ∃ a P₀ : ℝ, 0 < a ∧ ∀ P ≥ P₀,
    ∀ z : ℤ × ℤ, |(z.1 : ℝ) / P| ≤ A → |(z.2 : ℝ) / P| ≤ A →
      (∑' u : List S08.RawMove, if wordEndpoint u = z ∧
        (u.length : ℝ) / F05.peelingTime P < a ∧ ¬ Flat η P u then freeWeight P u else 0) ≤
      ENNReal.ofReal ε * ∑' u, if wordEndpoint u = z then freeWeight P u else 0 := by
  obtain ⟨c, P₁, hc, H1⟩ := total_ge (A := A)
  obtain ⟨a, P₂, ha, -, H2⟩ := green_le tail (half_pos hη) (show 0 < ε * c by positivity)
  refine ⟨a, max (max P₁ P₂) (Real.exp 1), ha, fun P hP z hz1 hz2 => ?_⟩
  obtain ⟨hP0, -, hT, -, -⟩ := time_bounds ((le_max_right _ _).trans hP)
  set T := F05.peelingTime P with hTdef
  have h1 := H1 P ((le_max_left _ _).trans ((le_max_left _ _).trans hP)) z hz1 hz2
  set N := ⌈a * T⌉₊ with hN
  set B := ENNReal.ofReal (ε * c * (T / P ^ 2)) with hB
  -- the walk from a far point
  have far : ∀ s x, η / 2 * P ≤ |(co s x : ℝ)| → (∑' u : List S08.RawMove,
      if u.length < N ∧ wordEndpoint u = x then rawWordWeight u else 0) ≤ B := by
    intro s x hx
    rw [below_sum P1298.raw_law]
    simp_rw [endpoint_ofReal]
    rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => P33.endMass_nonneg n x]
    exact ENNReal.ofReal_le_ofReal (H2 P ((le_max_right _ _).trans ((le_max_left _ _).trans hP)) N
      (fun n hn => Nat.lt_ceil.1 hn) s x hx)
  have hcount : ∀ n, S13.positiveCountMass T n ≤ 1 := by
    intro n
    unfold S13.positiveCountMass
    split_ifs
    · exact zero_le
    · rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.exp_le_one_iff]
      have := sq_nonneg ((n : ℝ) / T - 1)
      linarith
  have hfree : ∀ u, freeWeight P u ≤ rawWordWeight u := fun u =>
    mul_le_of_le_one_left zero_le (hcount _)
  have hlen : ∀ u : List S08.RawMove, (u.length : ℝ) / T < a → u.length < N := fun u hu =>
    Nat.lt_ceil.2 ((div_lt_iff₀ hT).1 hu)
  have hnum : (∑' u : List S08.RawMove, if wordEndpoint u = z ∧
      (u.length : ℝ) / T < a ∧ ¬ Flat η P u then freeWeight P u else 0) ≤ B := by
    by_cases hz : ∃ s, η / 2 * P ≤ |(co s z : ℝ)|
    · obtain ⟨s, hs⟩ := hz
      refine le_trans (ENNReal.tsum_le_tsum fun u => ?_) (far s z hs)
      by_cases hu : wordEndpoint u = z ∧ (u.length : ℝ) / T < a ∧ ¬ Flat η P u
      · rw [ite_eq_left hu, ite_eq_left ⟨hlen u hu.2.1, hu.1⟩]; exact hfree u
      · rw [ite_eq_right hu]; exact zero_le
    · push Not at hz
      let F : Set (ℤ × ℤ) := {y | ∃ s, η * P < |(co s y : ℝ)|}
      have hF : ∀ s ∈ F, (∑' u : List S08.RawMove,
          if u.length < N ∧ s + wordEndpoint u = z then rawWordWeight u else 0) ≤ B := by
        rintro y ⟨s, hy⟩
        refine le_trans (le_of_eq (tsum_congr fun u => ?_)) (far s (z - y) ?_)
        · simp only [eq_sub_iff_add_eq']
        · have e : co s z = co s (z - y) + co s y := by rw [← co_add, sub_add_cancel]
          have h3 := hz s
          rw [e, Int.cast_add] at h3
          have h4 := abs_sub_abs_le_abs_add (co s y : ℝ) (co s (z - y) : ℝ)
          rw [add_comm (co s y : ℝ)] at h4
          linarith
      refine le_trans (ENNReal.tsum_le_tsum fun u => ?_)
        (visits_le P1298.raw_law F z N B hF N le_rfl 0)
      by_cases hu : wordEndpoint u = z ∧ (u.length : ℝ) / T < a ∧ ¬ Flat η P u
      · rw [ite_eq_left hu, ite_eq_left]
        · exact hfree u
        · refine ⟨hlen u hu.2.1, by rw [zero_add]; exact hu.1, ?_⟩
          have h5 := hu.2.2
          unfold Flat at h5
          rw [not_forall] at h5
          obtain ⟨k, hk⟩ := h5
          refine ⟨k, ?_⟩
          rw [zero_add]
          rw [not_and_or, not_le, not_le, abs_div, abs_div, abs_of_pos hP0, lt_div_iff₀ hP0,
            lt_div_iff₀ hP0] at hk
          exact hk.elim (fun g => ⟨.left, g⟩) (fun g => ⟨.right, g⟩)
      · rw [ite_eq_right hu]; exact zero_le
  refine hnum.trans (le_trans (le_of_eq ?_) (mul_le_mul_right h1 (ENNReal.ofReal ε)))
  rw [← ENNReal.ofReal_mul hε.le, hB, mul_assoc]

end CriticalFK.P1507
