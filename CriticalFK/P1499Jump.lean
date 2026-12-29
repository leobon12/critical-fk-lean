import CriticalFK.P1499Raw

/-! P1499: one step of a prescribed size of the order `P` has probability of the order `1/r`. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Classical BigOperators ENNReal Topology
namespace CriticalFK.P1499
open CriticalFK.I01 CriticalFK.P578

/-- Lower bound of the atoms of both signs. -/
theorem atom_ge : ∃ J : ℕ, ∀ j ≥ J, ∀ s : Bool,
    Real.log j / (2 * Real.pi ^ 2 * (j : ℝ) ^ 2) ≤ W (if s then (j : ℤ) else -(j : ℤ)) := by
  have h1 := logTail.right.eventually (lt_mem_nhds (show (1/2 : ℝ) < 1 by norm_num))
  have h2 := logTail.left.eventually (lt_mem_nhds (show (1/2 : ℝ) < 1 by norm_num))
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (h1.and (h2.and (eventually_ge_atTop 2)))
  refine ⟨J,fun j hj s => ?_⟩
  obtain ⟨a,b,c⟩ := hJ j hj
  have hj1 : (1 : ℝ) < j := by exact_mod_cast (by omega : 1 < j)
  have hl := Real.log_pos hj1
  have hd : 0 < Real.log j / (Real.pi ^ 2 * (j : ℝ) ^ 2) := by positivity
  have e : Real.log j / (2 * Real.pi ^ 2 * (j : ℝ) ^ 2) =
      1 / 2 * (Real.log j / (Real.pi ^ 2 * (j : ℝ) ^ 2)) := by field_simp
  rw [e]
  cases s
  · exact ((lt_div_iff₀ hd).1 b).le
  · exact ((lt_div_iff₀ hd).1 a).le

theorem move_sum (T : Set S08.RawMove) :
    ∑' m : Move, (if raw m ∈ T then moveMass m else 0) = P33.moveLaw W T := by
  rw [← raw_map, Measure.map_apply (measurable_of_countable _) .of_discrete,
    ← Measure.tsum_indicator_apply_singleton _ _ .of_discrete]
  exact tsum_congr fun m => by rw [indicator_apply]; rfl

/-- Steps of the side `a` with increment near `x`. -/
def band (a : F14.Side) (x D : ℝ) : Set S08.RawMove := {v | v.1 = a ∧ |(v.2 : ℝ) - x| ≤ D}

theorem jump_ge {θ M : ℝ} (hθ : 0 < θ) (hM : 0 < M) : ∃ c r₀ : ℝ, 0 < c ∧ ∀ r ≥ r₀,
    ∀ (a : F14.Side) (x : ℝ), 2 * θ * unitPerimeter r ≤ |x| → |x| ≤ M * unitPerimeter r →
      ENNReal.ofReal (c / r) ≤ ∑' m : Move,
        (if raw m ∈ band a x (θ * unitPerimeter r)
          then moveMass m else 0) := by
  obtain ⟨J,hJ⟩ := atom_ge
  refine ⟨θ / (8 * (M + θ) ^ 2),
    max (Real.exp 8) (max (1 / θ ^ 2) (max (1 / θ) (J / θ))),by positivity,fun r hr a x h1 h2 => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hr
  obtain ⟨r1,r2,r3,r4⟩ := hr
  have hr0 : 0 < r := (Real.exp_pos 8).trans_le r1
  have hlr : 8 ≤ Real.log r := by rwa [Real.le_log_iff_exp_le hr0]
  have hrP : r ≤ unitPerimeter r := (P393.clock_upper r1).1
  have hPr : unitPerimeter r = 2 / Real.pi ^ 2 * r * Real.log r := rfl
  set P := unitPerimeter r with hPdef
  have hP : 0 < P := hr0.trans_le hrP
  have hlP : Real.log r ≤ Real.log P := Real.log_le_log hr0 hrP
  have q2 : 1 ≤ θ ^ 2 * P := by
    rw [div_le_iff₀ (by positivity)] at r2; nlinarith [sq_nonneg θ]
  have q3 : 1 ≤ θ * P := by rw [div_le_iff₀ hθ] at r3; nlinarith
  have q4 : (J : ℝ) ≤ θ * P := by rw [div_le_iff₀ hθ] at r4; nlinarith
  have hlog : Real.log P / 2 ≤ Real.log (θ * P) := by
    have h := Real.log_nonneg q2
    rw [Real.log_mul (by positivity) hP.ne', Real.log_pow] at h
    rw [Real.log_mul hθ.ne' hP.ne']
    push_cast at h; linarith
  rw [move_sum]
  set s : Bool := decide (0 ≤ x) with hs
  let v : ℕ → S08.RawMove := fun j => (a, if s then (j : ℤ) else -(j : ℤ))
  have hv : Function.Injective v := fun i j h => by
    have := congrArg Prod.snd h
    dsimp only [v] at this
    split_ifs at this <;> omega
  set I := Finset.Icc ⌈|x| - θ * P⌉₊ ⌊|x| + θ * P⌋₊ with hI
  have hmem : ∀ j ∈ I, |x| - θ * P ≤ j ∧ (j : ℝ) ≤ |x| + θ * P := fun j hj => by
    rw [hI, Finset.mem_Icc] at hj
    exact ⟨Nat.ceil_le.1 hj.1, (Nat.le_floor_iff (by positivity)).1 hj.2⟩
  have hsub : (↑(I.image v) : Set S08.RawMove) ⊆ band a x (θ * P) := by
    intro y hy
    simp only [Finset.coe_image, mem_image, Finset.mem_coe] at hy
    obtain ⟨j,hj,rfl⟩ := hy
    obtain ⟨g1,g2⟩ := hmem j hj
    refine ⟨rfl, ?_⟩
    by_cases hx : 0 ≤ x
    · have : s = true := by simp [hs, hx]
      simp only [v, this, ite_true]
      rw [abs_of_nonneg hx] at g1 g2
      push_cast
      rw [abs_le]; constructor <;> linarith
    · have : s = false := by simp only [hs, hx, decide_false]
      simp only [v, this]
      rw [abs_of_neg (not_le.1 hx)] at g1 g2
      push_cast
      rw [abs_le]; constructor <;> simp <;> linarith
  refine le_trans ?_ (measure_mono hsub)
  rw [← sum_measure_singleton, Finset.sum_image fun i _ j _ h => hv h]
  have hcard : θ * P ≤ I.card := by
    have c1 := Nat.ceil_lt_add_one (show 0 ≤ |x| - θ * P by linarith)
    have c2 := Nat.lt_floor_add_one (|x| + θ * P)
    have c3 : ⌈|x| - θ * P⌉₊ ≤ ⌊|x| + θ * P⌋₊ + 1 := by
      have : ((⌈|x| - θ * P⌉₊ : ℕ) : ℝ) ≤ (⌊|x| + θ * P⌋₊ + 1 : ℕ) := by push_cast; linarith
      exact_mod_cast this
    rw [hI, Nat.card_Icc, Nat.cast_sub c3]
    push_cast; linarith
  have each : ∀ j ∈ I, ENNReal.ofReal (Real.log P / (4 * Real.pi ^ 2 * (M + θ) ^ 2 * P ^ 2)) ≤
      P33.moveLaw W {v j} := by
    intro j hj
    obtain ⟨g1,g2⟩ := hmem j hj
    have g3 : θ * P ≤ j := by linarith
    have g4 : (j : ℝ) ≤ (M + θ) * P := by linarith
    have hj0 : (0 : ℝ) < j := by linarith
    have hJj : J ≤ j := by exact_mod_cast q4.trans g3
    have e : P33.moveLaw W {v j} = ENNReal.ofReal (W (v j).2) := P161.rawMove_singleton (v j)
    rw [e]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (hJ j hJj s))
    have hlj : Real.log P / 2 ≤ Real.log j :=
      hlog.trans (Real.log_le_log (by positivity) g3)
    have hsq : (j : ℝ) ^ 2 ≤ (M + θ) ^ 2 * P ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hj0.le g4 2
    calc _ = (Real.log P / 2) / (2 * Real.pi ^ 2 * ((M + θ) ^ 2 * P ^ 2)) := by
          rw [div_div]; congr 1; ring
      _ ≤ _ := by
          have : 0 ≤ Real.log P / 2 := by linarith
          have := Real.pi_pos
          gcongr
  refine le_trans ?_ (Finset.sum_le_sum each)
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpi := Real.pi_pos
  have h0 : 0 ≤ Real.log P / (4 * Real.pi ^ 2 * (M + θ) ^ 2 * P ^ 2) :=
    div_nonneg (by linarith) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard h0)
  have e1 : θ * P * (Real.log P / (4 * Real.pi ^ 2 * (M + θ) ^ 2 * P ^ 2)) =
      θ / (4 * (M + θ) ^ 2) * (Real.log P / (Real.pi ^ 2 * P)) := by field_simp
  have e2 : θ / (8 * (M + θ) ^ 2) / r = θ / (4 * (M + θ) ^ 2) * (1 / (2 * r)) := by
    rw [div_div, div_mul_div_comm, mul_one]; congr 1; ring
  rw [e1, e2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have e3 : Real.pi ^ 2 * P = 2 * r * Real.log r := by rw [hPr]; field_simp
  rw [one_mul, e3]
  nlinarith

end CriticalFK.P1499
