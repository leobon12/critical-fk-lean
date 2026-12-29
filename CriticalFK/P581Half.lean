import CriticalFK.P580Aperture

/-! P581: a positive half on the whole range between a small multiple of the unit and the outer cut
(pp. 182--184). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P581
open I01 S20 P580

variable {w : TangentRecord}

theorem near_positive (hF : ∀ j, w.oscillation j < ∞) {b : S21.Bit} (h : TangentPositive w b) (j : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Near w fun X t r _ => ∀ m : ℕ, δ * r ≤ m → (m:ℝ) ≤ windowOuter j * r → 0 < incr X t b m := by
  obtain ⟨i,hi1,hi2⟩ : ∃ i ≥ j+1, windowInner i ≤ δ/4 := by
    obtain ⟨n,hn⟩ := exists_nat_ge (4/δ)
    refine ⟨max n (j+1), le_max_right _ _, ?_⟩
    have h1 : 4/δ ≤ ((max n (j+1) : ℕ):ℝ) + 1 :=
      hn.trans ((Nat.cast_le.2 (le_max_left n (j+1))).trans (by linarith))
    unfold windowInner
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hδ] at h1
    linarith
  set κ := windowInner i with hκ
  have hκ0 : 0 < κ := inner_pos _
  have hw : windowOuter j < windowOuter i - windowInner i := by
    have h1 := outer_mono hi1
    have h2 : windowOuter (j+1) = windowOuter j + 1 := by unfold windowOuter; push_cast; ring
    rw [← hκ]; linarith
  have ho := outer_ge_one j
  obtain ⟨e,he,hv⟩ := h i (δ/4) (windowOuter j) (by positivity) (by linarith) hw
  refine ((near_window (hF i) b (Real.toNNReal (windowOuter j))
    (lt_min (half_pos hκ0) (half_pos he))).and (near_large w (4/κ))).mono ?_
  rintro X t r P hr hP ⟨⟨h1,-⟩,hR⟩ m hm hm'
  rw [Real.coe_toNNReal _ (by linarith)] at h1
  have hi := Nat.floor_le (mul_nonneg hκ0.le hr.le)
  have hi' := Nat.lt_floor_add_one (κ * r)
  have h4 : 4 ≤ κ * r := by rwa [div_le_iff₀ hκ0, mul_comm] at hR
  have hκr : κ * r ≤ δ/4 * r := mul_le_mul_of_nonneg_right hi2 hr.le
  have hlow : ⌊κ*r⌋₊ ≤ m := by
    have : (⌊κ*r⌋₊ : ℝ) ≤ m := by nlinarith [mul_pos hδ hr]
    exact_mod_cast this
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hlow
  push_cast at hm hm'
  obtain ⟨s,h2,h3⟩ := h1 k (by linarith [(Nat.cast_nonneg ⌊κ*r⌋₊ : (0:ℝ) ≤ _)])
  have h5 := abs_le.1 (h2.trans (min_le_left _ _))
  have h6 : 3*δ/4 ≤ k/r := by rw [le_div_iff₀ hr]; nlinarith
  have h7 : (k:ℝ)/r ≤ windowOuter j - 3/4*κ := by rw [div_le_iff₀ hr]; nlinarith
  have h8 := hv s (by linarith [h5.1]) (by linarith [h5.2]) false
  rw [P574.value_right] at h8
  change e ≤ limitValue w i b s at h8
  have h9 := (abs_le.1 (h3.trans (min_le_right _ _))).1
  have h10 : 0 < (incr X t b (⌊κ*r⌋₊ + k) : ℝ)/P := by linarith
  have h11 := (div_pos_iff_of_pos_right hP).1 h10
  exact_mod_cast h11

/-- The label is strictly inside the list wherever the half is positive and bounded. -/
theorem inside_at {j : ℕ} {M K r P : ℝ} {z : FiniteBalancedSample} {t : ℕ} (b : S21.Bit)
    (hP : Placed z t j r P K) (hK : 2*M + 4 ≤ K) {u m : ℕ}
    (hb : 0 < incr (labelPath z) t b m) (hM : (incr (labelPath z) t b m : ℝ) < M * P)
    (h : (u:ℤ) = t + directionSign b.forward * m) (h2 : (m:ℝ) ≤ windowOuter j * r) :
    (balancedTrace z.code).Inside ((balancedTrace z.code).label t b.coordinate) u := by
  have hr : 0 < r := zero_lt_one.trans_le hP.time
  have hl := main_length z
  have h3 := hP.right
  have h4 : (t:ℝ) < z.word.length := by
    push_cast at h3
    have := mul_pos (zero_lt_one.trans_le (outer_ge_one j)) hr
    linarith
  have h5 : t < z.word.length := by exact_mod_cast h4
  have h6 : u < z.word.length := by
    push_cast at h3
    have h7 : (u:ℝ) ≤ t + m := by
      have : (u:ℤ) ≤ t + m := by
        rw [h]; cases b.forward <;> simp [directionSign]
      exact_mod_cast this
    exact_mod_cast (by linarith : (u:ℝ) < z.word.length)
  have h10 := gap_incr z h5.le h6.le h
  have h11 := main_width z (u := u) (by omega)
  have h12 : (z.1:ℝ) ≤ 2 * (((balancedTrace z.code).height u - (balancedTrace z.code).floor u : ℤ) + 1) := by
    exact_mod_cast h11
  have h13 := hP.width
  have h14 : (incr (labelPath z) t b m : ℝ) <
      ((balancedTrace z.code).height u - (balancedTrace z.code).floor u : ℤ) := by
    have : (2*M+4)*P ≤ K*P := mul_le_mul_of_nonneg_right hK (zero_le_one.trans hP.unit)
    nlinarith [hP.unit]
  have h15 : incr (labelPath z) t b m <
      (balancedTrace z.code).height u - (balancedTrace z.code).floor u := by exact_mod_cast h14
  unfold SegmentTrace.Inside
  split_ifs at h10 <;> constructor <;> omega

/-- Two starting distances in the positive range see the same aperture. -/
theorem same_aperture {j : ℕ} {M K r P : ℝ} {z : FiniteBalancedSample} {t : ℕ} (b : S21.Bit)
    (hP : Placed z t j r P K) (hK : 2*M + 4 ≤ K) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (hb : ∀ m : ℕ, m₁ ≤ m → m ≤ m₂ → 0 < incr (labelPath z) t b m ∧
      (incr (labelPath z) t b m : ℝ) < M * P) (h2 : (m₂:ℝ) ≤ windowOuter j * r) :
    (balancedTrace z.code).aperture ((balancedTrace z.code).label t b.coordinate) (!b.forward)
      (if !b.forward then t - m₁ else t + m₁) =
    (balancedTrace z.code).aperture ((balancedTrace z.code).label t b.coordinate) (!b.forward)
      (if !b.forward then t - m₂ else t + m₂) := by
  have h3 := hP.left
  have h4 := hP.right
  have hl := main_length z
  have h5 : m₂ < t := by
    have : (m₂:ℝ) < t := by push_cast at h3; linarith
    exact_mod_cast this
  have h6 : t + m₂ < z.word.length := by
    have : ((t + m₂ : ℕ):ℝ) < z.word.length := by push_cast at h4 ⊢; linarith
    exact_mod_cast this
  have key : ∀ m : ℕ, m₁ ≤ m → m ≤ m₂ → ∀ u : ℕ, (u:ℤ) = t + directionSign b.forward * m →
      (balancedTrace z.code).Inside ((balancedTrace z.code).label t b.coordinate) u := fun m h7 h8 u hu =>
    inside_at b hP hK (hb m h7 h8).1 (hb m h7 h8).2 hu ((Nat.cast_le.2 h8).trans h2)
  cases hf : b.forward with
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    refine aperture_future _ (by omega) (by omega) fun v h7 h8 => ?_
    exact key (v-t) (by omega) (by omega) v (by rw [hf]; simp only [directionSign, ite_true]; omega)
  | false =>
    simp only [Bool.not_false, ite_true]
    refine (aperture_past _ (by omega) (by omega) fun v h7 h8 => ?_)
    exact key (t-v) (by omega) (by omega) v (by
      rw [hf]; simp only [directionSign, Bool.false_eq_true, ite_false]; omega)

end CriticalFK.P581
