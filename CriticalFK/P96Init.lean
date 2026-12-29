import CriticalFK.P96Pivot

/-! P96. Domination by block suprema of any width, and the first time block. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
open LQGMetric LQGMetric.CircleAvg DFGPS

namespace CriticalFK.P96
open CriticalFK.P05

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}

lemma block_dom (hH : IsCircleAvgVersion h P H) {ρ ε : ℝ} (hρ : 0 < ρ)
    (hε : ρ / 2 ≤ ε ∧ ε ≤ ρ) {x w : ℂ} {R : ℝ≥0} (hx : ‖x - w‖ ≤ ρ * R) (ω : Ω) :
    |H ε x ω - H (4 * ρ) w ω| ≤ blockSup H ρ w R ω := by
  let i : BlkIdx R := ⟨(ε / ρ, ρ⁻¹ • (x - w)), by
    constructor
    · constructor
      · change (1 / 2 : ℝ) ≤ ε / ρ
        rw [le_div_iff₀ hρ]
        linarith [hε.1]
      · change ε / ρ ≤ 1
        exact (div_le_one hρ).2 hε.2
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hρ.le)]
      refine (mul_le_mul_of_nonneg_left hx (inv_nonneg.2 hρ.le)).trans (le_of_eq ?_)
      rw [← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul]⟩
  have hi : circleBlock H ρ w i ω = H ε x ω - H (4 * ρ) w ω := by
    change H (ρ * (ε / ρ)) (w + ρ • (ρ⁻¹ • (x - w))) ω - H (4 * ρ) w ω = _
    rw [mul_div_cancel₀ _ hρ.ne', smul_inv_smul₀ hρ.ne', add_sub_cancel]
  rw [← hi]
  exact le_ciSup (isCompact_range (circleBlock_cont hH hρ w R ω).abs).bddAbove i

/-- One dyadic block of radii, all real centres in `[-1,1]`: exponential tail of rate `√2`. -/
theorem init_block (hh : IsWholePlaneGFF h P) (hH : IsCircleAvgVersion h P H)
    (hm : ∀ r, 0 < r → ∀ z, Measurable (H r z)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ,
      P {ω | ∃ ε : ℝ, (ρ / 2 ≤ ε ∧ ε ≤ ρ) ∧ ∃ x : ℂ, ‖x‖ ≤ 1 ∧ b < H ε x ω - H 4 0 ω} ≤
        ENNReal.ofReal (C * Real.exp (-√2 * b)) := by
  let R : ℝ≥0 := ⟨ρ⁻¹, by positivity⟩
  obtain ⟨C, hC, hM⟩ := blockSup_exp_moment hh hH hm R
  have h4ρ : 0 < 4 * ρ := by positivity
  obtain ⟨hXm, hXl, -⟩ := inc_law hh hH h4ρ (show (0:ℝ) < 4 by norm_num) 0 0
  set v := (incCov 0 (4 * ρ) 0 4 0 (4 * ρ) 0 4).toNNReal
  set S := blockSup H ρ 0 R
  set X := fun ω => H (4 * ρ) 0 ω - H 4 0 ω
  have hSm : Measurable S := blockSup_measurable hH hm hρ 0 R
  have hXm' : Measurable X := (hm _ h4ρ _).sub (hm _ (by norm_num) _)
  have hs2 : (√2 : ℝ) ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  refine ⟨C + Real.exp (v * (2 * √2) ^ 2 / 2), by positivity, fun b => ?_⟩
  let g : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (√2 * (S ω + X ω - b)))
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hsub : {ω | ∃ ε : ℝ, (ρ / 2 ≤ ε ∧ ε ≤ ρ) ∧ ∃ x : ℂ, ‖x‖ ≤ 1 ∧ b < H ε x ω - H 4 0 ω} ⊆
      {ω | 1 ≤ g ω} := by
    rintro ω ⟨ε, hε, x, hx, hb⟩
    have hx' : ‖x - 0‖ ≤ ρ * R := by
      change ‖x - 0‖ ≤ ρ * ρ⁻¹
      rw [mul_inv_cancel₀ hρ.ne', sub_zero]; exact hx
    have h1 := (le_abs_self _).trans (block_dom hH hρ hε hx' ω)
    apply ENNReal.one_le_ofReal.2
    apply Real.one_le_exp_iff.2
    apply mul_nonneg (Real.sqrt_nonneg _)
    change 0 ≤ blockSup H ρ 0 R ω + (H (4 * ρ) 0 ω - H 4 0 ω) - b
    linarith
  have hbd : ∀ ω, g ω ≤ ENNReal.ofReal (Real.exp (-√2 * b)) *
      (ENNReal.ofReal (Real.exp (3 * S ω)) + ENNReal.ofReal (Real.exp ((2 * √2) * X ω))) := by
    intro ω
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    have e : Real.exp (√2 * (S ω + X ω - b)) =
        Real.exp (-√2 * b) * (Real.exp (√2 * S ω) * Real.exp (√2 * X ω)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [e]
    have hS0 : 0 ≤ S ω := blockSup_nonneg hH hρ 0 R ω
    have e1 : Real.exp (√2 * S ω) ^ 2 ≤ Real.exp (3 * S ω) := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.2
      push_cast
      nlinarith
    have e2 : Real.exp (√2 * X ω) ^ 2 = Real.exp ((2 * √2) * X ω) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [← e2]
    nlinarith [sq_nonneg (Real.exp (√2 * S ω) - Real.exp (√2 * X ω)),
      sq_nonneg (Real.exp (√2 * S ω)), sq_nonneg (Real.exp (√2 * X ω)), e1]
  have h1 := mul_meas_ge_le_lintegral₀ (μ := P) hg.aemeasurable 1
  rw [one_mul] at h1
  calc _ ≤ ∫⁻ ω, g ω ∂P := (measure_mono hsub).trans h1
    _ ≤ _ := lintegral_mono hbd
    _ = ENNReal.ofReal (Real.exp (-√2 * b)) *
        ((∫⁻ ω, ENNReal.ofReal (Real.exp (3 * S ω)) ∂P) +
          ENNReal.ofReal (Real.exp (v * (2 * √2) ^ 2 / 2))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (by fun_prop),
          lintegral_exp_gauss hXm hXl]
    _ ≤ ENNReal.ofReal (Real.exp (-√2 * b)) *
        (ENNReal.ofReal C + ENNReal.ofReal (Real.exp (v * (2 * √2) ^ 2 / 2))) := by
        gcongr; exact hM ρ hρ 0
    _ = _ := by
        rw [← ENNReal.ofReal_add hC (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1; ring

/-- First failing time block for a barrier of slope `s ≥ 0`. -/
lemma first_block {X : Type*} (F : ℝ → X → ℝ) (K : Set X) {d s b : ℝ} (hd : 0 < d)
    (hinit : ∀ t ∈ Icc (0 : ℝ) (3 * d), ∀ x ∈ K, F t x ≤ s * t + b)
    (hbad : ∃ t ≥ (0 : ℝ), ∃ x ∈ K, s * t + b < F t x) :
    ∃ n : ℕ, ∃ t ∈ Icc (((n : ℝ) + 3) * d) (((n : ℝ) + 4) * d),
      ∃ x ∈ K, s * t + b < F t x ∧
      ∀ u ∈ Icc (0 : ℝ) (((n : ℝ) + 1) * d), ∀ y ∈ K, F u y ≤ s * u + b := by
  classical
  let A : ℕ → Prop := fun n => ∃ t ∈ Icc (0 : ℝ) (((n : ℝ) + 4) * d),
    ∃ x ∈ K, s * t + b < F t x
  have hex : ∃ n, A n := by
    obtain ⟨t, ht, x, hx, htx⟩ := hbad
    obtain ⟨n, hn⟩ := exists_nat_gt (t / d)
    refine ⟨n, t, ⟨ht, ?_⟩, x, hx, htx⟩
    have := (div_lt_iff₀ hd).1 hn
    nlinarith
  let n := Nat.find hex
  have hpast : ∀ u ∈ Icc (0 : ℝ) (((n : ℝ) + 3) * d), ∀ y ∈ K, F u y ≤ s * u + b := by
    intro u hu y hy
    by_cases hn : n = 0
    · exact hinit u ⟨hu.1, by simpa [hn] using hu.2⟩ y hy
    · by_contra! hfail
      have hm : n - 1 < Nat.find hex := Nat.sub_lt (Nat.pos_of_ne_zero hn) (by decide)
      apply Nat.find_min hex hm
      refine ⟨u, ⟨hu.1, ?_⟩, y, hy, hfail⟩
      have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
      rw [Nat.cast_sub hn1, Nat.cast_one]
      nlinarith [hu.2]
  obtain ⟨t, ht, x, hx, htx⟩ := Nat.find_spec hex
  have htlow : ((n : ℝ) + 3) * d ≤ t := by
    by_contra! hlt
    have := hpast t ⟨ht.1, hlt.le⟩ x hx
    linarith
  exact ⟨n, t, ⟨htlow, ht.2⟩, x, hx, htx, fun u hu y hy =>
    hpast u ⟨hu.1, by nlinarith [hu.2]⟩ y hy⟩

end CriticalFK.P96
