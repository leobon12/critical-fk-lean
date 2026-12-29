import CriticalFK.P581Limit

/-! P581: the units of the sampled level, of its integer shifts and of the levels which are assigned
to a probe (pp. 180, 197). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P581
open I01

variable {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
  {interval : ℕ → ℕ}

/-- Units of a sampled point. -/
def rad (s : ℕ → S20.LargeParameters) (p : ℕ × Point c) : ℝ := levelTime c (s p.1) p.2.2
def unit (s : ℕ → S20.LargeParameters) (p : ℕ × Point c) : ℝ := levelPerimeter c (s p.1) p.2.2

theorem ratio_ge (hs : S20.AdmissibleSequence c s) : (2:ℝ) ≤ c.shellRatio := by
  exact_mod_cast hs.1.2.2.2.2.2.2.2

theorem level_shift (hR : (2:ℝ) ≤ c.shellRatio) (S : S20.LargeParameters) (i : ℤ) (m : ℕ) :
    levelTime c S (i+m) * (c.shellRatio:ℝ)^m = levelTime c S i := by
  have h0 : (0:ℝ) < c.shellRatio := by linarith
  unfold levelTime S20.tangentTime
  rw [mul_assoc]
  congr 1
  rw [show ((c.shellRatio:ℝ)^m) = Real.exp (Real.log c.shellRatio * m) by
    rw [Real.exp_mul, Real.exp_log h0, Real.rpow_natCast], ← Real.exp_add]
  congr 1
  push_cast; ring

theorem rad_large (hs : S20.AdmissibleSequence c s) (M : ℝ) (x : PassageArray c.moment) :
    ∀ᶠ p in near c buffers s interval x, M ≤ rad s p :=
  near_ev (Q := fun n z => M ≤ levelTime c (s n) z.2)
    ((levelTime_large hs M).mono fun _ h _ hz => h _ hz.1) x

theorem unit_large (hs : S20.AdmissibleSequence c s) (M : ℝ) (x : PassageArray c.moment) :
    ∀ᶠ p in near c buffers s interval x, M ≤ unit s p :=
  near_ev (Q := fun n z => M ≤ levelPerimeter c (s n) z.2)
    ((perimeter_bounds hs (lt_max_of_lt_right one_pos : 0 < max M 1)).mono fun _ h _ hz =>
      (le_max_left _ _).trans (h _ hz.1).1) x

theorem unit_ratio (hs : S20.AdmissibleSequence c s) (m : ℕ) (x : PassageArray c.moment) :
    Tendsto (fun p => unit s p / levelPerimeter c (s p.1) (p.2.2+m)) (near c buffers s interval x)
      (𝓝 ((c.shellRatio:ℝ)^m)) := by
  have hR := ratio_ge hs
  have h0 : (0:ℝ) < c.shellRatio := by linarith
  have h1 : Tendsto (fun p => levelPerimeter c (s p.1) (p.2.2+m) / unit s p) (near c buffers s interval x)
      (𝓝 (((c.shellRatio:ℝ)^m)⁻¹)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    refine near_ev (Q := fun n z => dist (levelPerimeter c (s n) (z.2+m) / levelPerimeter c (s n) z.2)
      ((c.shellRatio:ℝ)^m)⁻¹ < ε) ?_ x
    filter_upwards [P398.shifts hs (m * Real.log c.shellRatio) 0 hε] with n hn z hz
    have h := (hn _ (interval_sub hs.1 _ (level_interval hs.1 hz.1))).1
    rw [P398.ratio_exp (by exact_mod_cast hR)] at h
    rw [Real.dist_eq]
    have e : levelPerimeter c (s n) (z.2+m) = S20.tangentPerimeter (s n)
        (Real.log c.shellRatio * z.2 + m * Real.log c.shellRatio) := by
      unfold levelPerimeter; congr 1; push_cast; ring
    rw [e]; exact h
  have h2 := h1.inv₀ (by positivity)
  simpa using h2

/-- The scales of the levels assigned to the probe `i`. -/
theorem level_facts (hs : S20.AdmissibleSequence c s) (K : ℕ) : ∀ᶠ n in atTop,
    ∀ i ∈ S20.logLevels c (s n), 0 ≤ i ∧
      (S20.shellScales c (s n)).r i.toNat = levelTime c (s n) i ∧
      (S20.shellScales c (s n)).P i.toNat = levelPerimeter c (s n) i ∧
      ∀ j ∈ S21.assignedNat K 0 i.toNat,
        (⌈levelTime c (s n) i⌉₊ : ℝ) ≤ (S20.shellScales c (s n)).r (j+1) ∧
        2 * (S20.shellScales c (s n)).r j ≤ 2 * (c.shellRatio:ℝ)^K * levelTime c (s n) i ∧
        0 ≤ (S20.shellScales c (s n)).P (j+1) ∧
        (S20.shellScales c (s n)).P j ≤ 2 * (c.shellRatio:ℝ)^K * levelPerimeter c (s n) i := by
  have hR := ratio_ge hs
  have hR' : 2 ≤ c.shellRatio := by exact_mod_cast hR
  have hR0 : (0:ℝ) < c.shellRatio := by linarith
  have hlog : 0 < Real.log c.shellRatio := Real.log_pos (by linarith)
  filter_upwards [levelTime_large hs 1, P398.logs_large hs 0 (K * Real.log c.shellRatio)]
    with n h1 h2 i hi
  have hv := hs.1
  have h0 : 0 ≤ i := by
    have h3 := (Finset.mem_Icc.1 hi).1
    refine le_trans ?_ h3
    refine Int.ceil_nonneg (div_nonneg (mul_nonneg ?_ (Nat.cast_nonneg _)) hlog.le)
    linarith [(P398.valid_facts hv).2.2.2.2.2.1]
  have hcast : ((i.toNat : ℕ) : ℝ) = i := by exact_mod_cast Int.toNat_of_nonneg h0
  have er : ∀ j : ℕ, (S20.shellScales c (s n)).r j = levelTime c (s n) j := by
    intro j; rw [P398.shell_r hR', levelTime]; congr 1; push_cast; ring
  have eP : ∀ j : ℕ, (S20.shellScales c (s n)).P j = levelPerimeter c (s n) j := by
    intro j; rw [P398.shell_P hR', levelPerimeter]; congr 1; push_cast; ring
  have hi' : ((i.toNat : ℕ) : ℤ) = i := Int.toNat_of_nonneg h0
  refine ⟨h0, by rw [er, hi'], by rw [eP, hi'], fun j hj => ?_⟩
  obtain ⟨h4,h5,h6⟩ := Finset.mem_filter.1 hj
  rw [hi'] at h5 h6
  have h7 := h1 i hi
  have hrpos : 0 < levelTime c (s n) i := by linarith
  -- the level `j` is `k` levels above
  obtain ⟨k,hk⟩ : ∃ k : ℕ, i = j + k := ⟨(i-j).toNat, by omega⟩
  have hkK : k ≤ K := by omega
  have hk3 : 3 ≤ k := by omega
  have e1 := level_shift hR (s n) j k
  have e2 := level_shift hR (s n) (j+1) (k-1)
  rw [← hk] at e1
  rw [show ((j:ℤ)+1+((k-1 : ℕ):ℤ)) = i by omega] at e2
  have hpow : (c.shellRatio:ℝ)^k ≤ (c.shellRatio:ℝ)^K := pow_le_pow_right₀ (by linarith) hkK
  have hpow2 : (2:ℝ) ≤ (c.shellRatio:ℝ)^(k-1) :=
    hR.trans (le_self_pow₀ (by linarith) (by omega))
  have ht1 : levelTime c (s n) ((j+1 : ℕ):ℤ) = levelTime c (s n) i * (c.shellRatio:ℝ)^(k-1) := by
    rw [e2]; push_cast; rfl
  have hj0 : 0 < levelTime c (s n) j := by rw [← e1]; positivity
  have hj1 : 1 ≤ levelTime c (s n) ((j+1 : ℕ):ℤ) := by rw [ht1]; nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [er, ht1]
    have := Nat.ceil_lt_add_one hrpos.le
    nlinarith
  · rw [er, ← e1]
    nlinarith [mul_le_mul_of_nonneg_left hpow hrpos.le]
  · rw [eP]
    change 0 ≤ 2 / Real.pi ^ 2 * levelTime c (s n) ((j+1 : ℕ):ℤ) * Real.log (levelTime c (s n) ((j+1 : ℕ):ℤ))
    exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (Real.log_nonneg hj1)
  · rw [eP]
    change 2 / Real.pi ^ 2 * levelTime c (s n) j * Real.log (levelTime c (s n) j) ≤
      2 * (c.shellRatio:ℝ)^K * (2 / Real.pi ^ 2 * levelTime c (s n) i * Real.log (levelTime c (s n) i))
    have h8 := (h2 _ (interval_sub hv _ (level_interval hv hi))).2
    change K * Real.log c.shellRatio ≤ Real.log (levelTime c (s n) i) at h8
    have h9 : Real.log (levelTime c (s n) j) ≤ 2 * Real.log (levelTime c (s n) i) := by
      rw [← e1, Real.log_mul hrpos.ne' (by positivity), Real.log_pow]
      have : (k:ℝ) * Real.log c.shellRatio ≤ K * Real.log c.shellRatio :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hkK) hlog.le
      linarith
    have h10 : 0 ≤ Real.log (levelTime c (s n) i) := Real.log_nonneg h7
    have h11 : levelTime c (s n) j ≤ (c.shellRatio:ℝ)^K * levelTime c (s n) i := by
      rw [← e1]; nlinarith [mul_le_mul_of_nonneg_left hpow hrpos.le]
    have hc : (0:ℝ) ≤ 2 / Real.pi ^ 2 := by positivity
    calc _ ≤ 2 / Real.pi ^ 2 * ((c.shellRatio:ℝ)^K * levelTime c (s n) i) *
          (2 * Real.log (levelTime c (s n) i)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h11 hc) h9 (by
          rw [← e1]; exact Real.log_nonneg (by
            have : (1:ℝ) ≤ (c.shellRatio:ℝ)^k := one_le_pow₀ (by linarith)
            nlinarith)) (by positivity)
      _ = _ := by ring

theorem reading_main (z : Point c) (n : ℕ) (a : Fin c.moment) :
    (passageReading c (s n) z 0 a).main = S20.observeTangent (labelPath z.1.1.main) (z.1.2 a)
      (levelTime c (s n) z.2) (levelPerimeter c (s n) z.2) := by
  simp only [passageReading, add_zero]; rfl

/-- Transfer of a property of the finite main paths from the limit record. -/
theorem near_main (hs : S20.AdmissibleSequence c s) (x : PassageArray c.moment) (a : Fin c.moment)
    {Q : S20.IntegerPath → ℤ → ℝ → ℝ → Prop} (h : P580.Near (x 0 a).main Q) :
    ∀ᶠ p in near c buffers s interval x,
      Q (labelPath p.2.1.1.main) (p.2.1.2 a) (rad s p) (unit s p) := by
  obtain ⟨r₀,-,h⟩ := h
  have hc : Continuous fun y : PassageArray c.moment => (y 0 a).main :=
    P574.continuous_main.comp ((continuous_apply a).comp (continuous_apply 0))
  filter_upwards [(hc.continuousAt.tendsto.comp (near_reading x)).eventually h, rad_large hs r₀ x,
    unit_large hs 1 x] with p h1 h2 h3
  refine h1 _ _ _ _ h2 (by linarith) ?_
  exact (reading_main p.2 p.1 a).symm

/-- The aperture readings at shift `m`. -/
theorem near_aperture (x : PassageArray c.moment) (m : ℕ) (a : Fin c.moment) (i : Fin 2) (past : Bool) :
    Tendsto (fun p : ℕ × Point c => apertureReading p.2.1.1 p.2.1.2 (levelTime c (s p.1) (p.2.2+m))
        (levelPerimeter c (s p.1) (p.2.2+m)) a i past) (near c buffers s interval x)
      (𝓝 ((x m a).aperture i past)) := by
  have hc : Continuous fun y : PassageArray c.moment => (y m a).aperture i past :=
    ((continuous_apply past).comp ((continuous_apply i).comp
      (continuous_snd.comp (P574.baseHomeo c.moment).continuous))).comp
        ((continuous_apply a).comp (continuous_apply (m:ℤ)))
  exact hc.continuousAt.tendsto.comp (near_reading x)

end CriticalFK.P581
