import CriticalFK.P580Budget

/-! P580: the grid is much finer than the units of the shorter range, and the perimeter unit is much
smaller than the perimeter of the disk (p. 180). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P580
open I01

variable {c : S20.ScaleParameters} {s : ℕ → S20.LargeParameters}

theorem exp_small (hs : S20.AdmissibleSequence c s) {d : ℝ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, Real.exp (-(d * (s n).N)) < ε := by
  have hN : Tendsto (fun n => ((s n).N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.2.2.2.1
  exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hN.const_mul_atTop hd)).eventually_lt_const hε

theorem grid_small (hs : S20.AdmissibleSequence c s) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ i ∈ S20.logLevels c (s n), (testGrid c (s n) : ℝ) < η * levelTime c (s n) i := by
  have hd : 0 < c.exponents.b - c.bMinus := by linarith [hs.1.2.2.2.1]
  filter_upwards [levelTime_large hs (2/η), exp_small hs hd hη,
    P398.units hs 0] with n h1 h2 h3 i hi
  obtain ⟨hy1,hy2⟩ := level_interval hs.1 hi
  have hy := interval_sub hs.1 (s n) (level_interval hs.1 hi)
  have hT : 0 < (s n).T := (h3 _ hy.1 hy.2).1
  have h4 := h1 i hi
  rw [div_le_iff₀ hη] at h4
  unfold testGrid S19.gridSpacing
  rw [Nat.cast_max, Nat.cast_one]
  refine max_lt (by linarith) ((Nat.floor_le (mul_nonneg hT.le (Real.exp_pos _).le)).trans_lt ?_)
  have h5 : Real.exp (-(c.exponents.b * (s n).N)) ≤
      Real.exp (-((c.exponents.b - c.bMinus) * (s n).N)) *
        Real.exp (-(Real.log c.shellRatio * i)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  calc S19.timeWidth (s n).T (c.exponents.b * (s n).N)
      = (s n).T * Real.exp (-(c.exponents.b * (s n).N)) := rfl
    _ ≤ (s n).T * (Real.exp (-((c.exponents.b - c.bMinus) * (s n).N)) *
        Real.exp (-(Real.log c.shellRatio * i))) := mul_le_mul_of_nonneg_left h5 hT.le
    _ < (s n).T * (η * Real.exp (-(Real.log c.shellRatio * i))) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h2 (Real.exp_pos _)) hT
    _ = _ := by unfold levelTime S20.tangentTime; ring

theorem perimeter_bounds (hs : S20.AdmissibleSequence c s) {K : ℝ} (hK : 0 < K) :
    ∀ᶠ n in atTop, ∀ i ∈ S20.logLevels c (s n),
      K ≤ levelPerimeter c (s n) i ∧ K * levelPerimeter c (s n) i ≤ (s n).p := by
  have hd : 0 < c.aPlus := by linarith [hs.1.2.1, hs.1.1.2.2.2.2.2.2.2.1]
  have hpi := P398.pi_sq_bounds
  filter_upwards [levelTime_large hs 1, P398.logs_large hs 0 (5*K), P398.units hs 0,
    exp_small hs hd (show 0 < 1/(2*K) by positivity)] with n h1 h2 h3 h4 i hi
  obtain ⟨hy1,hy2⟩ := level_interval hs.1 hi
  have hy := interval_sub hs.1 (s n) (level_interval hs.1 hi)
  constructor
  · obtain ⟨-,h5⟩ := h2 _ hy
    have h6 := h1 i hi
    change K ≤ 2 / Real.pi ^ 2 * levelTime c (s n) i * Real.log (levelTime c (s n) i)
    change 5*K ≤ Real.log (levelTime c (s n) i) at h5
    have h7 : (1:ℝ)/5 ≤ 2 / Real.pi ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    calc K = 1/5 * 1 * (5*K) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul h7 h6 zero_le_one (by linarith)) h5 (by positivity)
        (mul_nonneg (by linarith) (by linarith))
  · obtain ⟨-,-,-,-,-,h5⟩ := h3 _ hy.1 hy.2
    have h6 : Real.exp (-(Real.log c.shellRatio * i)) ≤ 1/(2*K) :=
      (Real.exp_le_exp.2 (by linarith)).trans h4.le
    have hp : (0:ℝ) ≤ (s n).p := Nat.cast_nonneg _
    calc K * levelPerimeter c (s n) i
        ≤ K * (2 * (s n).p * Real.exp (-(Real.log c.shellRatio * i))) :=
          mul_le_mul_of_nonneg_left h5 hK.le
      _ ≤ K * (2 * (s n).p * (1/(2*K))) := by gcongr
      _ = _ := by field_simp

end CriticalFK.P580
