import CriticalFK.S21StatementsWitness

/-! P669: U11.1-Separation and U11.1-Tags (p. 198). No hypotheses. -/
noncomputable section
namespace CriticalFK.P669
open CriticalFK.S21

theorem U11_1_Separation_of : CriticalFK.S21.U11_1_Separation := by
  intro f a b p c D x y hc hD hax hxb hay hyb hfa hfb hf hlow hxy hx1 hx2 hy1 hy2
  have hab : a ≤ b := hax.trans hxb
  have hx : x ∈ Set.Icc a b := ⟨hax, hxb⟩
  have hy : y ∈ Set.Icc a b := ⟨hay, hyb⟩
  have key : ∀ u ∈ Set.Icc a b, D ≤ u - a → D ≤ b - u → c * D ≤ f u ∧ c * D ≤ p - f u := by
    intro u hu h1 h2
    have ha := hlow u hu a ⟨le_rfl, hab⟩
    have hb := hlow b ⟨hab, le_rfl⟩ u hu
    have ma := hf ⟨le_rfl, hab⟩ hu hu.1
    have mb := hf hu ⟨hab, le_rfl⟩ hu.2
    rw [hfa] at ha ma
    rw [hfb] at hb mb
    rw [sub_zero, abs_of_nonneg ma, abs_of_nonneg (by linarith [hu.1])] at ha
    rw [abs_of_nonneg (sub_nonneg.2 mb), abs_of_nonneg (by linarith [hu.2])] at hb
    exact ⟨(mul_le_mul_of_nonneg_left h1 hc.le).trans ha,
      (mul_le_mul_of_nonneg_left h2 hc.le).trans hb⟩
  obtain ⟨x1, x2⟩ := key x hx hx1 hx2
  obtain ⟨y1, y2⟩ := key y hy hy1 hy2
  have hcD : 0 ≤ c * D := mul_nonneg hc.le hD
  refine le_min ((mul_le_mul_of_nonneg_left hxy hc.le).trans (hlow x hx y hy)) ?_
  rcases abs_cases (f x - f y) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

theorem U11_1_Tags_of : CriticalFK.S21.U11_1_Tags := by
  intro d b hb
  set A : ℝ := (Fintype.card (WitnessTag d) : ℝ) with hA
  have hA1 : 1 ≤ A := by
    have : Nonempty (WitnessTag d) := ⟨.failed⟩
    have h : 1 ≤ Fintype.card (WitnessTag d) := Fintype.card_pos
    rw [hA]
    exact_mod_cast h
  have hl : 0 ≤ Real.log A := Real.log_nonneg hA1
  refine ⟨d * Real.log A * (2 + b) + 1, by positivity, ?_⟩
  intro N L k hN hL hk
  have hq : 0 ≤ N / L := div_nonneg hN hL.le
  have hk' : (k : ℝ) ≤ (2 + b) * (1 + N / L) := by
    rw [mul_div_assoc] at hk
    nlinarith
  have hcard : (Fintype.card (Fin (d * k) → WitnessTag d) : ℝ) =
      Real.exp ((d * k : ℕ) * Real.log A) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.exp_nat_mul,
      Real.exp_log (by linarith)]
  rw [hcard]
  apply Real.exp_le_exp.2
  push_cast
  have h := mul_le_mul_of_nonneg_left hk' (mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hl)
  nlinarith

end CriticalFK.P669

#print axioms CriticalFK.P669.U11_1_Separation_of
#print axioms CriticalFK.P669.U11_1_Tags_of
