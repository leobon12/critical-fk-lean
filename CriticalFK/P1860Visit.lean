import CriticalFK.P1860Nice

/-! P1860, part 4: labels of a visit. A fresh visit has all labels on its rim, and each one is the length from the touching point to the target.
A visit which goes on with the list of its parent is aimed at the label which lies where the left side ends. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1860
open K13 S11
open S04 (lengthTurn boundaryCircle CircleLength)

section circle
variable {ν : Measure ℂ} {s : ℝ}

theorem fract_int {a b : ℝ} (h : ∃ k : ℤ, a - b = k) : Int.fract a = Int.fract b := Int.fract_eq_fract.2 h

theorem turn_zero (hs : 0 < s) (H : CircleLength ν s) {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : lengthTurn ν x y = 0) : x = y := by
  have h1 := P468.label_coord hs H (a := x) hx (x := y) hy
  have h2 := P468.label_coord hs H (a := x) hx (x := x) hx
  rw [h] at h1; rw [turn_self hs H hx] at h2
  exact h2.symm.trans h1

/-- A short arc has near ends. -/
theorem turn_near (hs : 0 < s) (H : CircleLength ν s) {x : ℂ} (hx : ‖x‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y : ℂ, ‖y‖ = 1 → lengthTurn ν x y < δ → dist y x < ε := by
  have hc := P91.label_cont hs H (x := x) hx
  have h0 : S04.boundaryLabel ν x 0 = x := by
    have := P468.label_coord hs H (a := x) hx (x := x) hx
    rwa [turn_self hs H hx] at this
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hc 0 ε hε
  refine ⟨δ, hδ, fun y hy h1 => ?_⟩
  have h2 := h (lengthTurn ν x y) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (P468.coord_mem hs H (a := x) hx y).1]; exact h1)
  rwa [P468.label_coord hs H (a := x) hx (x := y) hy, h0] at h2

end circle

variable {σ : Slice} {V : Visit}

/-- **Labels of a fresh visit.** -/
theorem fresh_label (F : NiceFan σ V.caller) (hf : V.fresh = true) (h0 : V.start = 0) (hc : V.touch ∈ boundaryCircle) (i : ℕ) :
    V.label σ i = lengthTurn (rim σ V.caller) V.touch (target σ V.caller i) := by
  obtain ⟨s, hs, H⟩ := F.disk
  set ν := rim σ V.caller with hν
  set x := V.touch with hx
  set o := source σ V.caller with ho
  set y₀ := target σ V.caller V.goal with hy₀
  set y := target σ V.caller i with hy
  have cx : ‖x‖ = 1 := hc
  have co : ‖o‖ = 1 := F.ends.1
  have c0 : ‖y₀‖ = 1 := (F.ends.2.2 V.goal).1
  have cy : ‖y‖ = 1 := (F.ends.2.2 i).1
  have l0 : V.len σ .left 0 = s * lengthTurn ν o y₀ := (F.left V.goal).trans (arc_turn hs H _ _)
  have r0 : V.len σ .right 0 = s * lengthTurn ν y₀ o := (F.right V.goal).trans (arc_turn hs H _ _)
  set a := lengthTurn ν o y₀ with ha
  set b := lengthTurn ν o y with hb
  have a1 := P468.coord_mem hs H (a := o) co y₀
  have b1 := P468.coord_mem hs H (a := o) co y
  rw [← ha] at a1; rw [← hb] at b1
  have a0 : a ≠ 0 := fun h => (F.ends.2.2 V.goal).2 (turn_zero hs H co c0 h).symm
  have b0 : b ≠ 0 := fun h => (F.ends.2.2 i).2 (turn_zero hs H co cy h).symm
  have h00 := turn_self hs H co
  have e1 : lengthTurn ν y₀ o = 1 - a := by
    rw [P468.coord_change hs H (a := o) co c0 co, h00, zero_sub, Int.fract_neg (by rwa [Int.fract_eq_self.2 a1]), Int.fract_eq_self.2 a1]
  have e2 : arc ν y₀ y = s * Int.fract (b - a) := by rw [arc_turn hs H, P468.coord_change hs H (a := o) co c0 cy]
  have e3 : arc ν y y₀ = s * Int.fract (a - b) := by rw [arc_turn hs H, P468.coord_change hs H (a := o) co cy c0]
  have e4 : lengthTurn ν x o = Int.fract (-lengthTurn ν o x) := by rw [P468.coord_change hs H (a := o) co cx co, h00, zero_sub]
  have e5 : lengthTurn ν x y = Int.fract (b - lengthTurn ν o x) := P468.coord_change hs H (a := o) co cx cy
  have hi : ∀ d : S07.Side, sInf (V.len σ d '' Iic V.start) = V.len σ d 0 := fun d => by
    have : Iic (0 : ℝ≥0) = {0} := by ext t; simp
    rw [h0, this, image_singleton, csInf_singleton]
  have hT : V.len σ .left V.start + V.len σ .right V.start = s := by rw [h0, l0, r0, e1]; ring
  have hn : V.sourceNumber σ = lengthTurn ν x o := by unfold Visit.sourceNumber; rw [ite_eq_left hf]
  have hR : V.height σ .right i = s * Int.fract (b - a) := e2
  have hL : V.height σ .left i = s * Int.fract (a - b) := e3
  have key : ∃ z, V.spot σ i = some z ∧ ∃ k : ℤ, z / s - b = k := by
    unfold Visit.spot
    rw [hi, hi, hR, hL, h0, l0, r0, e1]
    by_cases h1 : s * Int.fract (b - a) < s * (1 - a)
    · rw [ite_eq_left h1]
      refine ⟨_, rfl, -⌊b - a⌋, ?_⟩
      have := Int.self_sub_floor (b - a)
      push_cast
      field_simp
      linarith
    · have h2 : b < a := by
        by_contra h2
        refine h1 (mul_lt_mul_of_pos_left ?_ hs)
        rw [Int.fract_eq_self.2 ⟨by linarith, by linarith [a1.1, b1.2]⟩]; linarith [b1.2]
      have h3 : s * Int.fract (a - b) < s * a := by
        refine mul_lt_mul_of_pos_left ?_ hs
        rw [Int.fract_eq_self.2 ⟨by linarith, by linarith [a1.2, b1.1]⟩]
        linarith [lt_of_le_of_ne b1.1 (Ne.symm b0)]
      rw [ite_eq_right h1, ite_eq_left h3]
      refine ⟨_, rfl, ⌊a - b⌋, ?_⟩
      have := Int.self_sub_floor (a - b)
      field_simp
      linarith
  obtain ⟨z, h1, k, h2⟩ := key
  unfold Visit.label
  rw [h1]
  show Int.fract (V.sourceNumber σ + z / (V.len σ .left V.start + V.len σ .right V.start)) = _
  rw [hT, hn, e4, e5]
  refine fract_int ⟨k - ⌊-lengthTurn ν o x⌋, ?_⟩
  have := Int.self_sub_floor (-lengthTurn ν o x)
  push_cast
  linarith

theorem fresh_present (F : NiceFan σ V.caller) (hf : V.fresh = true) (h0 : V.start = 0) (hc : V.touch ∈ boundaryCircle) (i : ℕ) :
    V.label σ i < 1 := by
  rw [fresh_label F hf h0 hc]
  obtain ⟨s, hs, H⟩ := F.disk
  exact (P468.coord_mem hs H (a := V.touch) hc _).2

/-- **The goal of a visit with the list of its parent** is the label where the left side ends. -/
theorem goal_eq (F : NiceFan σ V.caller) (hn : V.sourceNumber σ = 0) (hT : 0 < V.len σ .left V.start + V.len σ .right V.start) {n : ℕ}
    (h1 : V.label σ n < 1)
    (h2 : ∃ k : ℤ, V.label σ n * (V.len σ .left V.start + V.len σ .right V.start) - V.len σ .left V.start =
      k * (V.len σ .left V.start + V.len σ .right V.start)) : V.goal = n := by
  obtain ⟨s, hs, H⟩ := F.disk
  have hL : 0 ≤ V.len σ .left V.start := (F.run V.goal).nonneg _ _
  have hR : 0 ≤ V.len σ .right V.start := (F.run V.goal).nonneg _ _
  have hinf : ∀ (d : S07.Side) (h : ℝ), 0 ≤ h → h < sInf (V.len σ d '' Iic V.start) → h < V.len σ d V.start := fun d h _ h2 =>
    h2.trans_le (csInf_le ⟨0, by rintro _ ⟨t, -, rfl⟩; exact (F.run V.goal).nonneg _ _⟩ ⟨V.start, mem_Iic.2 le_rfl, rfl⟩)
  have harc : ∀ x y : ℂ, 0 ≤ arc (rim σ V.caller) x y := fun x y => ENNReal.toReal_nonneg
  have hz : ∀ x y : ℂ, ‖x‖ = 1 → ‖y‖ = 1 → arc (rim σ V.caller) x y = 0 → x = y := fun x y hx hy h => by
    rw [arc_turn hs H] at h
    exact turn_zero hs H hx hy ((mul_eq_zero.1 h).resolve_left hs.ne')
  have cg := (F.ends.2.2 V.goal).1
  have cn := (F.ends.2.2 n).1
  set L := V.len σ .left V.start
  set R := V.len σ .right V.start
  obtain ⟨k, h2⟩ := h2
  have small : ∀ w : ℝ, |w| < L + R → (∃ m : ℤ, w = m * (L + R)) → w = 0 := by
    rintro w hw ⟨m, rfl⟩
    rw [abs_mul, abs_of_pos hT] at hw
    have h3 : |(m : ℝ)| < 1 := by by_contra h; exact absurd hw (not_lt.2 (le_mul_of_one_le_left hT.le (not_lt.1 h)))
    have h4 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
    simp [h4]
  have step : ∀ z, V.spot σ n = some z → ∃ m : ℤ, z - L = m * (L + R) := fun z h3 => by
    have h4 : V.label σ n = Int.fract (V.sourceNumber σ + z / (L + R)) := by unfold Visit.label; rw [h3]
    rw [hn, zero_add] at h4
    refine ⟨k + ⌊z / (L + R)⌋, ?_⟩
    have h5 := Int.self_sub_floor (z / (L + R))
    rw [← h4] at h5
    have h6 : z = (V.label σ n + ⌊z / (L + R)⌋) * (L + R) := by
      rw [← h5, sub_add_cancel, div_mul_cancel₀ _ hT.ne']
    push_cast
    linear_combination h6 + h2
  have hs' : V.spot σ n = (if V.height σ .right n < sInf (V.len σ .right '' Iic V.start) then some (L + V.height σ .right n)
    else if V.height σ .left n < sInf (V.len σ .left '' Iic V.start) then some (L - V.height σ .left n) else none) := rfl
  split_ifs at hs' with h3 h4
  · have h5 := hinf .right _ (harc _ _) h3
    have h6 := small (V.height σ .right n) (by
      have h7 : 0 ≤ V.height σ .right n := harc _ _
      change V.height σ .right n < R at h5
      rw [abs_of_nonneg h7]; linarith) (by
      obtain ⟨m, hm⟩ := step _ hs'; exact ⟨m, by linarith⟩)
    exact F.ends.2.1 (hz _ _ cg cn h6)
  · have h5 := hinf .left _ (harc _ _) h4
    have h6 := small (V.height σ .left n) (by
      have h7 : 0 ≤ V.height σ .left n := harc _ _
      change V.height σ .left n < L at h5
      rw [abs_of_nonneg h7]; linarith) (by
      obtain ⟨m, hm⟩ := step _ hs'; exact ⟨-m, by push_cast; linarith⟩)
    exact (F.ends.2.1 (hz _ _ cn cg h6)).symm
  · unfold Visit.label at h1
    rw [hs'] at h1
    exact absurd h1 (lt_irrefl _)

end CriticalFK.P1860
