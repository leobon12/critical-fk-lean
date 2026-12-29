import CriticalFK.P348Auto

/-! P348: pointwise bound of (charge) x (potential after the step) by four terms with simple means. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P348.Par
variable {P : Par}

/-- The bound of a step in which the trial of a fresh level fails and nothing else is large. -/
def Cw (P : Par) : ℝ := P.E ^ 2 * (4 + P.E + P.c + 2 * P.w + Real.exp (P.θ * P.w))

def T1 (P : Par) (s : St) (ξ : ℝ) : ℝ :=
  if ξ < P.d s then 1 + P.G1 (P.d s - ξ) (s.a + 1) + P.G2 (P.d s - ξ) else 1 + P.E * (if P.L ≤ s.a then 1 else 0)
def T2 (P : Par) (s : St) (Y : ℝ) : ℝ :=
  P.K * (1 + P.E) * (Real.exp (P.θ * s.p / 2) * Real.exp (-P.d s)) * Real.exp ((P.θ + 1) * Y)
def T3 (P : Par) (s : St) (φ : Prop) : ℝ := if s.fr ∧ φ ∧ s.p ≤ P.w / 8 then P.Cw else 0
def Θ (P : Par) : ℝ := (2 * P.κ + 16 * (9 * P.κ + 4)) * P.C0 + 1
def T4 (P : Par) (s : St) (Y : ℝ) : ℝ :=
  Real.exp (-(2 * P.κ + 3) * P.w - P.d s) * ((4 + P.c) * Real.exp (P.Θ * s.p) * Real.exp (P.Θ * Y) +
    P.K * Real.exp ((P.Θ + P.θ / 2) * s.p) * Real.exp ((P.Θ + P.θ) * Y))

theorem ch_nonneg (h : P.Ok) {s : St} (hs : P.Inv s) {ξ Y : ℝ} (hY : |ξ| ≤ Y) (φ : Prop) : 0 ≤ P.ch s ξ Y φ := by
  have hw := h.w; have hC := h.C0
  have h0 : 0 ≤ Y := (abs_nonneg _).trans hY
  have he : 0 ≤ P.e s Y := mul_nonneg (by linarith) (add_nonneg hs.2.1 h0)
  unfold ch
  split_ifs with a b c <;> try positivity
  all_goals
    have hξ : 0 ≤ ξ := by linarith [hs.1]
    positivity

/-- Case of large noise. -/
theorem point_big (h : P.Ok) {s : St} (hs : P.Inv s) (hl : s.l < P.n) {ξ Y : ℝ} (hY : |ξ| ≤ Y) (φ : Prop)
    (hB : P.big s Y ∨ P.w / 8 ≤ ξ - P.d s) :
    Real.exp (P.κ * P.w * P.ch s ξ Y φ) * P.pf s ξ * P.V (P.next s ξ Y) ≤ P.T4 s Y := by
  have hw := h.w; have hC := h.C0; have hκ := h.κ; have hc := h.c; have hd := hs.1; have hp := hs.2.1; have hK := h.K
  have hw0 : 0 < P.w := by linarith
  have h0 : 0 ≤ Y := (abs_nonneg _).trans hY
  have hξ := le_of_abs_le hY
  have hξ' := neg_le_of_abs_le hY
  have heY : s.p + Y ≤ P.e s Y := by unfold e; nlinarith
  have he : 0 ≤ P.e s Y := by linarith
  have hYe : Y ≤ P.e s Y := by linarith
  have hwd : P.w + P.d s ≤ 16 * P.e s Y := by
    rcases hB with (⟨h1, h2⟩ | h2) | h2
    · linarith [hs.2.2 h1]
    · linarith
    · linarith
  have hch : P.w * P.ch s ξ Y φ ≤ 6 * P.w + 2 * P.e s Y := by
    have h1 : P.w * (P.e s Y / P.w) = P.e s Y := by field_simp
    have h2 : P.w * (ξ / P.w) = ξ := by field_simp
    have h3 : P.w * P.ch s ξ Y φ = (if P.big s Y then 2 * P.w + P.e s Y else 0) +
        (if P.w / 8 ≤ ξ - P.d s then 2 * P.w + ξ else 0) + (if P.d s ≤ ξ ∧ P.L < s.a + 1 then P.w else 0) +
          (if s.fr ∧ φ then P.w else 0) := by
      unfold ch
      rw [if_neg (not_le.2 hl), mul_add, mul_add, mul_add, mul_ite, mul_ite, mul_ite, mul_ite]
      simp only [mul_add, h1, h2, mul_zero, mul_one, mul_comm P.w 2]
    rw [h3]
    have b1 : (if P.big s Y then 2 * P.w + P.e s Y else 0) ≤ 2 * P.w + P.e s Y := by split_ifs <;> linarith
    have b2 : (if P.w / 8 ≤ ξ - P.d s then 2 * P.w + ξ else 0) ≤ 2 * P.w + P.e s Y := by split_ifs <;> linarith
    have b3 : (if P.d s ≤ ξ ∧ P.L < s.a + 1 then P.w else 0) ≤ P.w := by split_ifs <;> linarith
    have b4 : (if s.fr ∧ φ then P.w else 0) ≤ P.w := by split_ifs <;> linarith
    linarith
  have hE1 : Real.exp (P.κ * P.w * P.ch s ξ Y φ) ≤ Real.exp (6 * P.κ * P.w + 2 * P.κ * P.e s Y) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hch hκ.le
    linarith
  have hpf : P.pf s ξ ≤ 1 := by
    unfold pf; split_ifs
    · exact le_rfl
    · exact Real.exp_le_one_iff.2 (by norm_num)
  have hpf0 : 0 ≤ P.pf s ξ := by unfold pf; split_ifs <;> positivity
  have hs' : P.Inv (P.next s ξ Y) := next_inv hw0 hs h0
  have hd' : P.d (P.next s ξ Y) ≤ P.w + P.d s + Y := by
    by_cases hh : P.d s ≤ ξ
    · linarith [(next_pass (Y := Y) hw0 hh).2]
    · rw [next_stay hh]; linarith
  set X := P.κ * P.w + P.w + P.d s + Y with hX
  have hX0 : 0 ≤ P.κ * P.w := by positivity
  have hV := V_le h hs'
  rw [next_p] at hV
  have hV2 : P.V (P.next s ξ Y) ≤ (4 + P.c) * Real.exp X + P.K * Real.exp (P.θ * (s.p / 2 + Y)) := by
    have e1 : P.E ≤ Real.exp X := Real.exp_le_exp.2 (by linarith)
    have e2 : P.w + P.d s + Y + 1 ≤ Real.exp X := by
      have := Real.add_one_le_exp X
      linarith
    have e3 : 1 ≤ Real.exp X := Real.one_le_exp (by linarith)
    nlinarith
  have hV0 : 0 ≤ (4 + P.c) * Real.exp X + P.K * Real.exp (P.θ * (s.p / 2 + Y)) := by have := hK.1; positivity
  set A := 9 * P.κ + 4 with hA
  have hA1 : 1 ≤ Real.exp (A * (16 * P.e s Y - P.w - P.d s)) := Real.one_le_exp (mul_nonneg (by linarith) (by linarith))
  calc Real.exp (P.κ * P.w * P.ch s ξ Y φ) * P.pf s ξ * P.V (P.next s ξ Y)
      ≤ Real.exp (6 * P.κ * P.w + 2 * P.κ * P.e s Y) * 1 *
          ((4 + P.c) * Real.exp X + P.K * Real.exp (P.θ * (s.p / 2 + Y))) := by
        refine (mul_le_mul_of_nonneg_left hV2 (by positivity)).trans ?_
        exact mul_le_mul_of_nonneg_right (mul_le_mul hE1 hpf hpf0 (Real.exp_pos _).le) hV0
    _ ≤ Real.exp (6 * P.κ * P.w + 2 * P.κ * P.e s Y) * Real.exp (A * (16 * P.e s Y - P.w - P.d s)) *
          ((4 + P.c) * Real.exp X + P.K * Real.exp (P.θ * (s.p / 2 + Y))) := by gcongr
    _ = (4 + P.c) * Real.exp (6 * P.κ * P.w + 2 * P.κ * P.e s Y + A * (16 * P.e s Y - P.w - P.d s) + X) +
          P.K * Real.exp (6 * P.κ * P.w + 2 * P.κ * P.e s Y + A * (16 * P.e s Y - P.w - P.d s) + P.θ * (s.p / 2 + Y)) := by
        simp only [Real.exp_add]; ring
    _ ≤ (4 + P.c) * Real.exp (-(2 * P.κ + 3) * P.w - P.d s + P.Θ * s.p + P.Θ * Y) +
          P.K * Real.exp (-(2 * P.κ + 3) * P.w - P.d s + (P.Θ + P.θ / 2) * s.p + (P.Θ + P.θ) * Y) := by
        have k0 : 2 * P.κ * P.e s Y + A * (16 * P.e s Y) = (P.Θ - 1) * (s.p + Y) := by
          rw [hA]; unfold e Θ; ring
        have k1 : 0 ≤ P.κ * P.d s := by positivity
        have k2 : 6 * P.κ * P.w + 2 * P.κ * P.e s Y + A * (16 * P.e s Y - P.w - P.d s) + X ≤
            -(2 * P.κ + 3) * P.w - P.d s + P.Θ * s.p + P.Θ * Y := by
          have : 6 * P.κ * P.w + 2 * P.κ * P.e s Y + A * (16 * P.e s Y - P.w - P.d s) + X =
            (2 * P.κ * P.e s Y + A * (16 * P.e s Y)) + (7 * P.κ * P.w + P.w + P.d s + Y - A * P.w - A * P.d s) := by
              rw [hX]; ring
          rw [this, k0, hA]; nlinarith
        have k3 : 6 * P.κ * P.w + 2 * P.κ * P.e s Y + A * (16 * P.e s Y - P.w - P.d s) + P.θ * (s.p / 2 + Y) ≤
            -(2 * P.κ + 3) * P.w - P.d s + (P.Θ + P.θ / 2) * s.p + (P.Θ + P.θ) * Y := by
          have : 6 * P.κ * P.w + 2 * P.κ * P.e s Y + A * (16 * P.e s Y - P.w - P.d s) + P.θ * (s.p / 2 + Y) =
            (2 * P.κ * P.e s Y + A * (16 * P.e s Y)) + (6 * P.κ * P.w - A * P.w - A * P.d s) + P.θ * (s.p / 2 + Y) := by ring
          rw [this, k0, hA]; nlinarith
        have := hK.1
        gcongr
    _ = P.T4 s Y := by unfold T4; simp only [Real.exp_add]; ring

/-- Case of moderate noise. -/
theorem point_small (h : P.Ok) {s : St} (hs : P.Inv s) (hl : s.l < P.n) {ξ Y : ℝ} (hY : |ξ| ≤ Y) (φ : Prop)
    (hB : ¬ P.big s Y) (ho : ¬ P.w / 8 ≤ ξ - P.d s) :
    Real.exp (P.κ * P.w * P.ch s ξ Y φ) * P.pf s ξ * P.V (P.next s ξ Y) ≤ P.T1 s ξ + P.T2 s Y + P.T3 s φ := by
  have hw := h.w; have hC := h.C0; have hκ := h.κ; have hc := h.c; have hd := hs.1; have hp := hs.2.1; have hK := h.K
  have hw0 : 0 < P.w := by linarith
  have hE := h.E1; have hf := h.f
  have h0 : 0 ≤ Y := (abs_nonneg _).trans hY
  have hξ := le_of_abs_le hY
  have hξ' := neg_le_of_abs_le hY
  have heY : s.p + Y ≤ P.e s Y := by unfold e; nlinarith
  have hKx : ∀ x, 0 < P.K * Real.exp x := fun x => mul_pos hK.1 (Real.exp_pos _)
  have hT2 : P.K * (1 + P.E) * Real.exp (P.θ * (s.p / 2 + Y) - (P.d s - Y)) = P.T2 s Y := by
    unfold T2
    rw [show P.θ * (s.p / 2 + Y) - (P.d s - Y) = P.θ * s.p / 2 + -P.d s + (P.θ + 1) * Y by ring, Real.exp_add, Real.exp_add]
    ring
  have hT20 : 0 ≤ P.T2 s Y := by rw [← hT2]; have := hK.1; positivity
  have hT30 : 0 ≤ P.T3 s φ := by unfold T3 Cw; split_ifs <;> positivity
  -- small data when a fresh trial fails
  have hsm : s.fr → s.p ≤ P.w / 8 ∧ Y ≤ P.w / 8 ∧ P.d s ≤ P.w := fun hr => by
    have : ¬ P.w / 8 < P.e s Y := fun hh => hB (Or.inl ⟨hr, hh⟩)
    exact ⟨by linarith, by linarith, hs.2.2 hr⟩
  have hs' : P.Inv (P.next s ξ Y) := next_inv hw0 hs h0
  by_cases hφ : s.fr ∧ φ
  · obtain ⟨a1, a2, a3⟩ := hsm hφ.1
    have hd' : P.d (P.next s ξ Y) ≤ 2 * P.w := by
      by_cases hh : P.d s ≤ ξ
      · linarith [(next_pass (Y := Y) hw0 hh).2]
      · rw [next_stay hh]; linarith
    have hV := V_le h hs'
    rw [next_p] at hV
    have k1 : Real.exp (P.θ * (s.p / 2 + Y)) ≤ Real.exp (P.θ * P.w) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) h.θ)
    have hV2 : P.V (P.next s ξ Y) ≤ 4 + P.E + P.c + 2 * P.w + Real.exp (P.θ * P.w) := by
      have := mul_le_mul hK.2 k1 (Real.exp_pos _).le zero_le_one
      linarith
    have hch : P.ch s ξ Y φ ≤ 2 := by
      unfold ch
      rw [if_neg (not_le.2 hl), if_neg hB, if_neg ho]
      split_ifs <;> norm_num
    have hE2 : Real.exp (P.κ * P.w * P.ch s ξ Y φ) ≤ P.E ^ 2 := by
      unfold E; rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      push_cast
      nlinarith [mul_pos hκ hw0]
    have hpf : P.pf s ξ ≤ 1 := by
      unfold pf; split_ifs
      · exact le_rfl
      · exact Real.exp_le_one_iff.2 (by norm_num)
    have hpf0 : 0 ≤ P.pf s ξ := by unfold pf; split_ifs <;> positivity
    have hT3 : P.T3 s φ = P.Cw := by unfold T3; rw [if_pos ⟨hφ.1, hφ.2, a1⟩]
    have hT1 : 0 ≤ P.T1 s ξ := by
      have := G1_nonneg h (P.d s - ξ) (s.a + 1); have := G2_nonneg h (P.d s - ξ)
      unfold T1; split_ifs <;> positivity
    have hr0 : 0 ≤ 4 + P.E + P.c + 2 * P.w + Real.exp (P.θ * P.w) := by positivity
    have : Real.exp (P.κ * P.w * P.ch s ξ Y φ) * P.pf s ξ * P.V (P.next s ξ Y) ≤ P.Cw := by
      unfold Cw
      refine (mul_le_mul_of_nonneg_left hV2 (by positivity)).trans (mul_le_mul_of_nonneg_right ?_ hr0)
      simpa using mul_le_mul hE2 hpf hpf0 (by positivity)
    linarith
  · by_cases hh : P.d s ≤ ξ
    · -- one level is passed
      have hV := V_pass (Y := Y) h hh
      have hpf : P.pf s ξ = Real.exp (-1) := by
        unfold pf; rw [if_neg (by rintro (h1 | h1) <;> [exact not_le.2 hl h1; exact not_lt.2 hh h1])]
      have hch : P.ch s ξ Y φ = if P.L ≤ s.a then 1 else 0 := by
        unfold ch
        rw [if_neg (not_le.2 hl), if_neg hB, if_neg ho, if_neg hφ]
        simp [hh, Nat.lt_succ_iff]
      have hE2 : Real.exp (P.κ * P.w * P.ch s ξ Y φ) ≤ 1 + P.E * (if P.L ≤ s.a then 1 else 0) := by
        rw [hch]; split_ifs
        · rw [mul_one, mul_one]; change P.E ≤ _; linarith
        · simp
      have hE3 : 1 + P.E * (if P.L ≤ s.a then (1:ℝ) else 0) ≤ 1 + P.E := by split_ifs <;> linarith
      have hE4 : 0 ≤ P.E * (if P.L ≤ s.a then (1:ℝ) else 0) := by split_ifs <;> linarith
      have hT1 : P.T1 s ξ = 1 + P.E * (if P.L ≤ s.a then 1 else 0) := by unfold T1; rw [if_neg (not_lt.2 hh)]
      have h2 : Real.exp (-1) * 2 ≤ 1 := by
        have := Real.add_one_le_exp (1:ℝ)
        rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]; linarith
      have h2' : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
      have h3 : Real.exp (P.θ * (s.p / 2 + Y)) ≤ Real.exp (P.θ * (s.p / 2 + Y) - (P.d s - Y)) :=
        Real.exp_le_exp.2 (by linarith)
      have h4 : Real.exp (-1) * P.V (P.next s ξ Y) ≤ 1 + P.K * Real.exp (P.θ * (s.p / 2 + Y) - (P.d s - Y)) := by
        have b1 := mul_le_mul_of_nonneg_left hV (Real.exp_pos (-1)).le
        have b2 := mul_le_mul_of_nonneg_left h3 hK.1.le
        have b3 := mul_le_mul_of_nonneg_right h2' (hKx (P.θ * (s.p / 2 + Y))).le
        linarith
      have hr := hKx (P.θ * (s.p / 2 + Y) - (P.d s - Y))
      rw [hpf, mul_assoc]
      refine (mul_le_mul hE2 h4 (mul_nonneg (Real.exp_pos _).le (by
        have := G1_nonneg h (P.d (P.next s ξ Y)) (P.next s ξ Y).a; have := G2_nonneg h (P.d (P.next s ξ Y))
        have := (hKx (P.θ * (P.next s ξ Y).p - P.d (P.next s ξ Y))).le; have := hf.1
        unfold V; split_ifs <;> positivity)) (by linarith)).trans ?_
      have b4 := mul_le_mul_of_nonneg_right hE3 hr.le
      rw [hT1]
      have e5 : (1 + P.E) * (P.K * Real.exp (P.θ * (s.p / 2 + Y) - (P.d s - Y))) = P.T2 s Y := by rw [← hT2]; ring
      linarith
    · -- no level is passed
      have hn : P.next s ξ Y = ⟨s.x + ξ, s.p / 2 + Y, s.l, s.a + 1, False⟩ := by unfold next; rw [if_neg hh]
      have hdn := next_stay (P := P) (Y := Y) hh
      have hV : P.V (P.next s ξ Y) = 1 + P.G1 (P.d s - ξ) (s.a + 1) + P.G2 (P.d s - ξ) + 0 +
          P.K * Real.exp (P.θ * (s.p / 2 + Y) - (P.d s - ξ)) := by
        unfold V
        rw [hdn, next_p, hn]
        simp only [if_neg (not_le.2 hl), if_false]
      have hpf : P.pf s ξ = 1 := by unfold pf; rw [if_pos (Or.inr (not_le.1 hh))]
      have hch : P.ch s ξ Y φ = 0 := by
        unfold ch
        rw [if_neg (not_le.2 hl), if_neg hB, if_neg ho, if_neg hφ]
        simp [hh]
      have hT1 : P.T1 s ξ = 1 + P.G1 (P.d s - ξ) (s.a + 1) + P.G2 (P.d s - ξ) := by unfold T1; rw [if_pos (not_le.1 hh)]
      rw [hch, hpf, mul_zero, Real.exp_zero, one_mul, one_mul, hV, hT1]
      have b1 : P.K * Real.exp (P.θ * (s.p / 2 + Y) - (P.d s - ξ)) ≤ P.K * Real.exp (P.θ * (s.p / 2 + Y) - (P.d s - Y)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hK.1.le
      have b2 := hKx (P.θ * (s.p / 2 + Y) - (P.d s - Y))
      have b3 : P.K * Real.exp (P.θ * (s.p / 2 + Y) - (P.d s - Y)) ≤ P.T2 s Y := by rw [← hT2]; nlinarith
      linarith

end CriticalFK.P348.Par
