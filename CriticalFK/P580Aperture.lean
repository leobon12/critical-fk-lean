import CriticalFK.P580Shape

/-! P580: the aperture of the label on the protected half, seen from distance `r` and from the outer
cut, and the clearances of the label (pp. 183--186). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P580
open I01 S20

section Trace
variable (T : SegmentTrace) {H : ℤ}

theorem aperture_past {u₁ u₀ : ℕ} (h : u₁ ≤ u₀) (hu : u₀ ≤ T.steps.length)
    (hi : ∀ v, u₁ ≤ v → v ≤ u₀ → T.Inside H v) : T.aperture H true u₀ = T.aperture H true u₁ := by
  have hS : (Finset.range u₀).filter (fun v => ¬ T.Inside H v) =
      (Finset.range u₁).filter (fun v => ¬ T.Inside H v) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1,h2⟩
      refine ⟨?_,h2⟩
      by_contra h3
      exact h2 (hi v (by omega) h1.le)
    · rintro ⟨h1,h2⟩; exact ⟨by omega,h2⟩
  have h0 : ¬ (¬ T.Inside H u₀ ∨ T.steps.length < u₀) := by
    rintro (h1 | h1)
    · exact h1 (hi _ h le_rfl)
    · omega
  have h1 : ¬ (¬ T.Inside H u₁ ∨ T.steps.length < u₁) := by
    rintro (h1 | h1)
    · exact h1 (hi _ le_rfl h)
    · omega
  simp only [SegmentTrace.aperture, h0, h1, ite_false, ite_true, hS]

theorem aperture_future {u₁ u₀ : ℕ} (h : u₀ ≤ u₁) (hu : u₁ ≤ T.steps.length)
    (hi : ∀ v, u₀ ≤ v → v ≤ u₁ → T.Inside H v) : T.aperture H false u₀ = T.aperture H false u₁ := by
  have hS : (Finset.Ioc u₀ T.steps.length).filter (fun v => ¬ T.Inside H v) =
      (Finset.Ioc u₁ T.steps.length).filter (fun v => ¬ T.Inside H v) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨h1,h2⟩
      refine ⟨⟨?_,h1.2⟩,h2⟩
      by_contra h3
      exact h2 (hi v h1.1.le (by omega))
    · rintro ⟨h1,h2⟩; exact ⟨⟨by omega,h1.2⟩,h2⟩
  have h0 : ¬ (¬ T.Inside H u₀ ∨ T.steps.length < u₀) := by
    rintro (h1 | h1)
    · exact h1 (hi _ le_rfl h)
    · omega
  have h1 : ¬ (¬ T.Inside H u₁ ∨ T.steps.length < u₁) := by
    rintro (h1 | h1)
    · exact h1 (hi _ h le_rfl)
    · omega
  simp only [SegmentTrace.aperture, h0, h1, ite_false, Bool.false_eq_true, hS]

/-- What the aperture is, in each direction. -/
theorem aperture_past_cases (u : ℕ) :
    ((T.aperture H true u).kind = .none) ∨
    ((T.aperture H true u).kind = .initialWall ∧ (T.aperture H true u).step = 0 ∧
      u ≤ T.steps.length ∧ ∀ v ≤ u, T.Inside H v) ∨
    ((T.aperture H true u).kind = .positive ∧ (T.aperture H true u).step < u ∧ u ≤ T.steps.length ∧
      ¬ T.Inside H (T.aperture H true u).step ∧
      ∀ v, (T.aperture H true u).step < v → v ≤ u → T.Inside H v) := by
  by_cases h0 : ¬ T.Inside H u ∨ T.steps.length < u
  · left; simp only [SegmentTrace.aperture, h0, ite_true]
  · right
    have h1 : T.Inside H u ∧ u ≤ T.steps.length := by
      constructor
      · by_contra h; exact h0 (Or.inl h)
      · by_contra h; exact h0 (Or.inr (by omega))
    by_cases hS : ((Finset.range u).filter fun v => ¬ T.Inside H v).Nonempty
    · right
      have he : T.aperture H true u =
          ⟨.positive, ((Finset.range u).filter fun v => ¬ T.Inside H v).max' hS⟩ := by
        simp only [SegmentTrace.aperture, h0, ite_false, ite_true, hS, dite_true]
      rw [he]
      have hm := Finset.mem_filter.1 (Finset.max'_mem _ hS)
      refine ⟨rfl, Finset.mem_range.1 hm.1, h1.2, hm.2, fun v hv hvu => ?_⟩
      by_contra hn
      rcases hvu.eq_or_lt with rfl | hvu
      · exact hn h1.1
      · exact absurd (Finset.le_max' _ v (Finset.mem_filter.2 ⟨Finset.mem_range.2 hvu,hn⟩))
          (not_le.2 hv)
    · left
      have he : T.aperture H true u = ⟨.initialWall, 0⟩ := by
        simp only [SegmentTrace.aperture, h0, ite_false, ite_true, hS, dite_false]
      rw [he]
      refine ⟨rfl, rfl, h1.2, fun v hv => ?_⟩
      by_contra hn
      rcases hv.eq_or_lt with rfl | hv
      · exact hn h1.1
      · exact hS ⟨v, Finset.mem_filter.2 ⟨Finset.mem_range.2 hv,hn⟩⟩

theorem aperture_future_cases (u : ℕ) :
    ((T.aperture H false u).kind = .none) ∨
    ((T.aperture H false u).kind = .survivor ∧ (T.aperture H false u).step = T.steps.length ∧
      u ≤ T.steps.length ∧ ∀ v, u ≤ v → v ≤ T.steps.length → T.Inside H v) ∨
    ((T.aperture H false u).kind = .negative ∧ u ≤ (T.aperture H false u).step ∧
      (T.aperture H false u).step < T.steps.length ∧
      ¬ T.Inside H ((T.aperture H false u).step+1) ∧
      ∀ v, u ≤ v → v ≤ (T.aperture H false u).step → T.Inside H v) := by
  by_cases h0 : ¬ T.Inside H u ∨ T.steps.length < u
  · left; simp only [SegmentTrace.aperture, h0, ite_true]
  · right
    have h1 : T.Inside H u ∧ u ≤ T.steps.length := by
      constructor
      · by_contra h; exact h0 (Or.inl h)
      · by_contra h; exact h0 (Or.inr (by omega))
    by_cases hS : ((Finset.Ioc u T.steps.length).filter fun v => ¬ T.Inside H v).Nonempty
    · right
      have he : T.aperture H false u =
          ⟨.negative, ((Finset.Ioc u T.steps.length).filter fun v => ¬ T.Inside H v).min' hS - 1⟩ := by
        simp only [SegmentTrace.aperture, h0, ite_false, Bool.false_eq_true, hS, dite_true]
      rw [he]
      have hm := Finset.mem_filter.1 (Finset.min'_mem _ hS)
      have hm1 := Finset.mem_Ioc.1 hm.1
      dsimp only
      set v₀ := ((Finset.Ioc u T.steps.length).filter fun v => ¬ T.Inside H v).min' hS with hv₀
      refine ⟨rfl, by omega, by omega, by rw [show v₀-1+1 = v₀ by omega]; exact hm.2,
        fun v hv hvu => ?_⟩
      by_contra hn
      rcases hv.eq_or_lt with rfl | hv
      · exact hn h1.1
      · have := Finset.min'_le ((Finset.Ioc u T.steps.length).filter fun v => ¬ T.Inside H v) v
          (Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hv,by omega⟩,hn⟩)
        omega
    · left
      have he : T.aperture H false u = ⟨.survivor, T.steps.length⟩ := by
        simp only [SegmentTrace.aperture, h0, ite_false, Bool.false_eq_true, hS, dite_false]
      rw [he]
      refine ⟨rfl, rfl, h1.2, fun v hv hvl => ?_⟩
      by_contra hn
      rcases hv.eq_or_lt with rfl | hv
      · exact hn h1.1
      · exact hS ⟨v, Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hv,hvl⟩,hn⟩⟩

end Trace

/-- Distance of the label of base `t` to the end of the list which it left on side `a`. -/
theorem gap_incr (z : FiniteBalancedSample) {t u m : ℕ} {b : S21.Bit} (ht : t ≤ z.word.length)
    (hu : u ≤ z.word.length) (h : (u:ℤ) = t + directionSign b.forward * m) :
    (if b.coordinate = 0 then (balancedTrace z.code).height u - (balancedTrace z.code).label t b.coordinate
      else (balancedTrace z.code).label t b.coordinate - (balancedTrace z.code).floor u) =
      incr (labelPath z) t b m := by
  unfold incr
  rw [← h, labelPath_difference, ← main_path z (by exact_mod_cast hu), ← main_path z (by exact_mod_cast ht)]
  by_cases hb : b.coordinate = 0
  · simp only [hb, ite_true, SegmentTrace.label, SegmentTrace.height]
  · have hb' : b.coordinate = 1 := by omega
    simp only [hb', one_ne_zero, ite_false, SegmentTrace.label, SegmentTrace.floor]
    ring

section Half
variable {j : ℕ} {D M K : ℝ} {r P : ℝ} {z : FiniteBalancedSample} {t : ℕ} {dips : S21.Bit → Prop}
  (hS : Shape j D M dips (labelPath z) t r P) (hP : Placed z t j r P K) (b : S21.Bit)
  (hb : ∀ m : ℕ, r ≤ m → (m:ℝ) ≤ windowOuter j * r → 0 < incr (labelPath z) t b m)
  (hK : 2*M + 4 ≤ K)
include hS hP hb hK

/-- The label stays inside the list between distance `r` and the outer cut. -/
theorem inside_window {u m : ℕ} (h : (u:ℤ) = t + directionSign b.forward * m) (h1 : r ≤ m)
    (h2 : (m:ℝ) ≤ windowOuter j * r) :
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
  have h8 := hb m h1 h2
  have h9 := (abs_lt.1 (hS.2.1 b m ((Nat.floor_le_of_le ?_)) h2)).2
  · have h10 := gap_incr z h5.le h6.le h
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
  · exact (mul_le_of_le_one_left hr.le (inner_le_one j)).trans h1

/-- The aperture seen from distance `r` and from the outer cut is the same. -/
theorem aperture_same (hj : 1 ≤ j) :
    (balancedTrace z.code).aperture ((balancedTrace z.code).label t b.coordinate) (!b.forward)
      (if !b.forward then t - ⌈r⌉₊ else t + ⌈r⌉₊) =
    (balancedTrace z.code).aperture ((balancedTrace z.code).label t b.coordinate) (!b.forward)
      (if b.forward then t + ⌊windowOuter j * r⌋₊ else t - ⌊windowOuter j * r⌋₊) := by
  have hr := hP.time
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have ho : 2*r ≤ windowOuter j * r := by
    unfold windowOuter; nlinarith
  have hfl := Nat.floor_le (mul_nonneg (zero_le_one.trans (outer_ge_one j)) hr0.le)
  have hrc : ⌈r⌉₊ ≤ ⌊windowOuter j * r⌋₊ := by
    refine Nat.le_floor ?_
    have := Nat.ceil_lt_add_one hr0.le
    linarith
  have h3 := hP.left
  have h4 := hP.right
  have hl := main_length z
  have h5 : ⌊windowOuter j * r⌋₊ < t := by
    have : (⌊windowOuter j * r⌋₊:ℝ) < t := by push_cast at h3; linarith
    exact_mod_cast this
  have h6 : t + ⌊windowOuter j * r⌋₊ < z.word.length := by
    have : ((t + ⌊windowOuter j * r⌋₊ : ℕ):ℝ) < z.word.length := by push_cast at h4 ⊢; linarith
    exact_mod_cast this
  have hm : ∀ m : ℕ, ⌈r⌉₊ ≤ m → m ≤ ⌊windowOuter j * r⌋₊ → r ≤ m ∧ (m:ℝ) ≤ windowOuter j * r :=
    fun m h1 h2 => ⟨Nat.ceil_le.1 h1, (Nat.cast_le.2 h2).trans hfl⟩
  cases hf : b.forward with
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    refine aperture_future _ (by omega) (by omega) fun v h7 h8 => ?_
    obtain ⟨h9,h10⟩ := hm (v-t) (by omega) (by omega)
    exact inside_window hS hP b hb hK (by rw [hf]; simp only [directionSign, ite_true]; omega) h9 h10
  | false =>
    simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
    refine aperture_past _ (by omega) (by omega) fun v h7 h8 => ?_
    obtain ⟨h9,h10⟩ := hm (t-v) (by omega) (by omega)
    exact inside_window hS hP b hb hK (by
      rw [hf]; simp only [directionSign, Bool.false_eq_true, ite_false]; omega) h9 h10

end Half

/-- A margin of a finite reading bounds the distances to both ends of the list. -/
theorem margin_clear {d : ℕ} {x : HelperSample} {t : Fin d → ℤ} {r P : ℝ} {a : Fin d} {i : Fin 2}
    {past : Bool} {k : ℕ} {E : ℝ} (hP : 0 < P)
    (h : ENNReal.ofReal E < (apertureReading x t r P a i past).margin k) :
    let T := x.trace
    let H := T.label (t a).toNat i
    let A := T.aperture H past (if past then (t a).toNat - ⌈r⌉₊ else (t a).toNat + ⌈r⌉₊)
    A.kind ≠ .none ∧ ∀ u ≤ T.steps.length,
      (if past then A.step ≤ u ∧ (u:ℝ) + (k+1)*r ≤ (t a).toNat
        else ((t a).toNat:ℝ) + (k+1)*r ≤ u ∧ u ≤ A.step+1) →
      E * P < |((T.height u - H : ℤ) : ℝ)| ∧ E * P < |((H - T.floor u : ℤ) : ℝ)| := by
  intro T H A
  have h' : ENNReal.ofReal E < if A.kind = .none then 0 else
      ⨅ (u : ℕ) (_ : u ≤ T.steps.length ∧
          if past then A.step ≤ u ∧ (u : ℝ) + (k+1)*r ≤ (t a).toNat
          else ((t a).toNat : ℝ) + (k+1)*r ≤ u ∧ u ≤ A.step+1),
        ENNReal.ofReal (min |((T.height u - H : ℤ) : ℝ)| |((H - T.floor u : ℤ) : ℝ)| / P) := h
  by_cases hk : A.kind = .none
  · rw [ite_eq_left hk] at h'; exact absurd h' not_lt_zero
  · rw [ite_eq_right hk] at h'
    refine ⟨hk, fun u hu hc => ?_⟩
    have h1 := h'.trans_le (iInf₂_le u ⟨hu,hc⟩)
    have h2 := (ENNReal.ofReal_lt_ofReal_iff'.1 h1).1
    rw [lt_div_iff₀ hP] at h2
    exact lt_min_iff.1 h2

end CriticalFK.P580
