import CriticalFK.P95Ballot
import CriticalFK.S04Statements3

/-!
# P97: the exponential of a coarse average on the survival event

Undo the endpoint tilt on each ballot band, and sum the bands.  This is where the power `-3/2` and
the strict inequality `1 < γ₀ p` are used.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P97
open S04

/-- Survival below the barrier at the center `x`, at the scales `1, …, m` only. -/
def surv (m : ℕ) (x y : ℝ) : Set PlaneField :=
  {h | ∀ i : ℕ, 1 ≤ i → i ≤ m → semicircleAverage h i x ≤ 2 * i + y}

theorem barrier_subset (m : ℕ) {x : ℝ} (hx : x ∈ enlargedInterval) (y : ℝ) :
    barrier y ⊆ surv m x y := fun _ h i hi _ => h i hi x hx

theorem measurableSet_surv (m : ℕ) (x y : ℝ) : MeasurableSet (surv m x y) := by
  have : surv m x y = ⋂ i : ℕ, ⋂ (_ : 1 ≤ i), ⋂ (_ : i ≤ m),
      {h | semicircleAverage h i x ≤ 2 * i + y} := by ext h; simp [surv]
  rw [this]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_le (P95.measurable_average i x) measurable_const

theorem variance_value {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) :
    averageVariance n x = 2 * n + 2 * Real.log 4 := by
  obtain ⟨κ, hκ⟩ := (HigherDimLFPP.field_exists_impl 2 (by norm_num)).1
  obtain ⟨W, hW⟩ := HigherDimLFPP.exists_isWhiteNoise 2
  rw [P95.variance_eq hW hκ x n, norm_smul, mul_pow,
    ← real_inner_self_eq_norm_sq (P95.vec κ x n), P95.inner_vec hκ hx, min_self, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
  ring

/-- The deficit of the averages from the slope two. -/
def deficit (x : ℝ) (i : ℕ) (h : PlaneField) : ℝ := 2 * (i : ℝ) - semicircleAverage h i x

theorem measurableSet_band (x : ℝ) (m : ℕ) (y j : ℝ) :
    MeasurableSet (P06.ballotEvent (deficit x) m y j) := by
  have hd : ∀ i, Measurable (deficit x i) := fun i =>
    measurable_const.sub (P95.measurable_average i x)
  have : P06.ballotEvent (deficit x) m y j = (deficit x m ⁻¹' Icc (-y + j) (-y + j + 1)) ∩
      ⋂ i : ℕ, ⋂ (_ : 1 ≤ i), ⋂ (_ : i < m), {h | -y ≤ deficit x i h} := by
    ext h; simp [P06.ballotEvent]
  rw [this]
  exact (hd m measurableSet_Icc).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => measurableSet_le measurable_const (hd i))

theorem surv_subset_bands {m : ℕ} (hm : 1 ≤ m) (x y : ℝ) :
    surv m x y ⊆ ⋃ j : ℕ, P06.ballotEvent (deficit x) m y (j : ℝ) := by
  intro h hh
  have h0 : ∀ i : ℕ, 1 ≤ i → i ≤ m → -y ≤ deficit x i h := fun i h1 h2 => by
    have := hh i h1 h2; unfold deficit; linarith
  have h1 := h0 m hm le_rfl
  have h2 : 0 ≤ deficit x m h + y := by linarith
  refine mem_iUnion.2 ⟨⌊deficit x m h + y⌋₊, ⟨?_, ?_⟩, fun i hi hi' => h0 i hi hi'.le⟩
  · have := Nat.floor_le h2; linarith
  · have := (Nat.lt_floor_add_one (deficit x m h + y)).le; linarith

/-- Undoing the tilt on one band. -/
theorem band_le {γ p : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (hp : 1 < γ * p) {m : ℕ} {x : ℝ}
    (hx : |x| ≤ 1) (y j : ℝ) :
    ∫⁻ h in P06.ballotEvent (deficit x) m y j,
      ENNReal.ofReal (Real.exp (γ * p * (semicircleAverage h m x - Q γ * m))) ∂pinnedLaw ≤
    ENNReal.ofReal (Real.exp ((γ * p - 1) * (y - j) - m + Real.log 4)) *
      gaussianTilt 1 m x (P06.ballotEvent (deficit x) m y j) := by
  have hA := measurableSet_band x m y j
  have hma := P95.measurable_average (m : ℝ) x
  rw [gaussianTilt, withDensity_apply _ hA, ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_mono' hA fun h hh => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  rw [variance_value hx]
  have h1 := hh.1.1
  unfold deficit at h1
  have hQ : 2 ≤ Q γ := by
    have h0 := hγ.1
    have e : Q γ - 2 = (2 - γ) ^ 2 / (2 * γ) := by unfold Q QuantumZipper.Qc; field_simp; ring
    have : 0 ≤ (2 - γ) ^ 2 / (2 * γ) := by positivity
    linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have a1 : (γ * p - 1) * semicircleAverage h m x ≤ (γ * p - 1) * (2 * m + y - j) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have a2 : γ * p * (2 * m) ≤ γ * p * (Q γ * m) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ hm0) (by linarith)
  nlinarith

theorem summable_bands (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable fun j : ℕ => (1 + (j : ℝ)) ^ k * Real.exp (-c * j) := by
  have h1 : ‖Real.exp (-c)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have h0 : Summable fun j : ℕ => (j : ℝ) ^ k * Real.exp (-c) ^ j :=
    summable_pow_mul_geometric_of_norm_lt_one k h1
  have h2 : Summable fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ k * Real.exp (-c) ^ (j + 1) :=
    h0.comp_injective (add_left_injective 1)
  have h4 := h2.mul_right (Real.exp c)
  have h3 : (fun j : ℕ => (1 + (j : ℝ)) ^ k * Real.exp (-c * j)) =
      fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ k * Real.exp (-c) ^ (j + 1) * Real.exp c := by
    funext j
    have e : Real.exp (-c) ^ (j + 1) * Real.exp c = Real.exp (-c * j) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    rw [mul_assoc, e, Nat.cast_add, Nat.cast_one, add_comm (j : ℝ)]
  rw [h3]
  exact h4

/-- **The survival integral.** -/
theorem surv_integral (hB : U4_2_ballot) {p γ₀ : ℝ} (hp : 0 < p) (hγ₀ : 0 < γ₀)
    (hγp : 1 < γ₀ * p) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, |x| ≤ 1 → ∀ γ ∈ Ioo γ₀ 2,
      ∀ y : ℝ, 0 ≤ y →
      ∫⁻ h in surv m x y,
        ENNReal.ofReal (Real.exp (γ * p * (semicircleAverage h m x - Q γ * m))) ∂pinnedLaw ≤
      ENNReal.ofReal (C * Real.exp ((γ * p - 1) * y) * Real.exp (-(m : ℝ)) *
        (1 + y + Real.log (2 + (m : ℝ))) ^ k * (m : ℝ) ^ (-(3 / 2 : ℝ))) := by
  obtain ⟨-, C, hC, k, hb⟩ := hB
  set c := γ₀ * p - 1 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  have hS := summable_bands k hc0
  set S := ∑' j : ℕ, (1 + (j : ℝ)) ^ k * Real.exp (-c * j) with hSd
  have hS0 : 0 < S := hS.tsum_pos (fun j => by positivity) 0 (by simp)
  refine ⟨4 * C * S, by positivity, k, fun m hm x hx γ hγ y hy => ?_⟩
  have hγ0 : γ ∈ Ioo (0 : ℝ) 2 := ⟨hγ₀.trans hγ.1, hγ.2⟩
  have hgp : c ≤ γ * p - 1 := by
    rw [hc]; have := mul_le_mul_of_nonneg_right hγ.1.le hp.le; linarith
  have hxI : x ∈ enlargedInterval := abs_le.1 hx
  set L := Real.log (2 + (m : ℝ)) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)
  set M : ℝ := (m : ℝ) ^ (-(3 / 2 : ℝ)) with hM
  have hM0 : 0 ≤ M := by positivity
  set B : ℝ := 4 * C * Real.exp ((γ * p - 1) * y) * Real.exp (-(m : ℝ)) *
    (1 + y + L) ^ k * M with hBd
  have hB0 : 0 ≤ B := by positivity
  have key : ∀ j : ℕ, ∫⁻ h in P06.ballotEvent (deficit x) m y (j : ℝ),
      ENNReal.ofReal (Real.exp (γ * p * (semicircleAverage h m x - Q γ * m))) ∂pinnedLaw ≤
      ENNReal.ofReal (B * ((1 + (j : ℝ)) ^ k * Real.exp (-c * j))) := by
    intro j
    refine (band_le hγ0 (by linarith) hx y j).trans ?_
    have h1 := (hb m hm x hxI).2 y hy (j : ℤ)
    simp only [Int.cast_natCast] at h1
    refine (mul_le_mul_right h1 _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have e1 : Real.exp ((γ * p - 1) * (y - j) - m + Real.log 4) ≤
        4 * (Real.exp ((γ * p - 1) * y) * Real.exp (-(m : ℝ)) * Real.exp (-c * j)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num), ← Real.exp_add, ← Real.exp_add, mul_comm]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_right hgp hj]
    have e2 : (1 + y + |(j : ℝ)| + L) ^ k ≤ ((1 + y + L) * (1 + j)) ^ k := by
      rw [abs_of_nonneg hj]
      refine pow_le_pow_left₀ (by positivity) ?_ k
      nlinarith [mul_nonneg hy hj, mul_nonneg hL0 hj]
    calc _ ≤ 4 * (Real.exp ((γ * p - 1) * y) * Real.exp (-(m : ℝ)) * Real.exp (-c * j)) *
          (C * ((1 + y + L) * (1 + j)) ^ k * M) := by gcongr
      _ = _ := by rw [hBd, mul_pow]; ring
  calc _ ≤ ∫⁻ h in ⋃ j : ℕ, P06.ballotEvent (deficit x) m y (j : ℝ),
        ENNReal.ofReal (Real.exp (γ * p * (semicircleAverage h m x - Q γ * m))) ∂pinnedLaw :=
        lintegral_mono_set (surv_subset_bands hm x y)
    _ ≤ ∑' j : ℕ, ∫⁻ h in P06.ballotEvent (deficit x) m y (j : ℝ),
        ENNReal.ofReal (Real.exp (γ * p * (semicircleAverage h m x - Q γ * m))) ∂pinnedLaw :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (B * ((1 + (j : ℝ)) ^ k * Real.exp (-c * j))) :=
        ENNReal.tsum_le_tsum key
    _ = ENNReal.ofReal (B * S) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (hS.mul_left B),
          tsum_mul_left]
    _ = _ := by congr 1; rw [hBd]; ring

end CriticalFK.P97
