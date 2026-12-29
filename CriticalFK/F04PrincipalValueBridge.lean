import CriticalFK.F04TruncatedPowerIntegrals

/-! # The symmetric integral is the previously computed principal value. -/

noncomputable section
open MeasureTheory Set Filter Topology

namespace CriticalFK.F04.Localization
open CriticalFK.F04.Semigroup

theorem symmetric_integral_truncation (k : ℕ) {x y ε R : ℝ} (hx : 0 < x) (hy : 0 < y)
    (he : 0 < ε) (hex : ε < x) (hxR : x ≤ R) :
    generalSideTruncation k (x + y) x ε R =
      4 * (∫ u in ε..R, leftDifference (killedPower k) (x, y) u / (4 * u ^ 2)) -
        ((x + y) ^ k)⁻¹ / R := by
  have hpos : ε ≤ R := hex.le.trans hxR
  have h0 : ∀ u ∈ uIcc ε R, u ≠ 0 := by
    intro u hu
    rw [uIcc_of_le hpos] at hu
    linarith [hu.1]
  have hS : ∀ u ∈ uIcc ε R, x + y + u ≠ 0 := by
    intro u hu
    rw [uIcc_of_le hpos] at hu
    linarith [hu.1]
  have hp : IntervalIntegrable (sideIncrement k x y) volume ε R := by
    apply (continuousOn_power_integrand k h0 hS).intervalIntegrable.congr_uIoo
    intro u hu
    rw [uIoo_of_le hpos] at hu
    exact (sideIncrement_inside k hx hy (by linarith [hu.1])).symm
  have hq := ((integrable_killed_quotients k (z := (x, y)) ⟨hx, hy⟩).1).intervalIntegrable
    (a := ε) (b := R)
  have hn : IntervalIntegrable (fun u => sideIncrement k x y (-u)) volume ε R := by
    apply ((hq.const_mul 4).sub hp).congr
    intro u _
    have h := sideIncrement_sym k x y u
    dsimp
    linarith
  have hi := intervalIntegral.integral_add hp hn
  rw [intervalIntegral.integral_comp_neg] at hi
  have heq : (∫ u in ε..R, sideIncrement k x y u + sideIncrement k x y (-u)) =
      4 * (∫ u in ε..R, leftDifference (killedPower k) (x, y) u / (4 * u ^ 2)) := by
    simp_rw [sideIncrement_sym]
    exact intervalIntegral.integral_const_mul _ _
  rw [heq] at hi
  have ht := sideIncrement_truncation k hx hy he hex hxR
  linarith

lemma integral_even_eq {q : ℝ → ℝ} (hq : Integrable q) (he : ∀ u, q (-u) = q u) :
    (∫ u, q u) = 2 * ∫ u in Ioi (0 : ℝ), q u := by
  have h := integral_comp_neg_Ioi 0 q
  simp only [neg_zero, he] at h
  have ha := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hq.integrableOn hq.integrableOn
  rw [← h] at ha
  linarith

lemma truncated_integral_limit {q : ℝ → ℝ} (hq : Integrable q) :
    Tendsto (fun p : ℝ × ℝ => ∫ u in p.1..p.2, q u)
      ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 (∫ u in Ioi (0 : ℝ), q u)) := by
  have hR := (intervalIntegral_tendsto_integral_Ioi 0 hq.integrableOn
    (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)).comp
      (tendsto_snd : Tendsto (Prod.snd : ℝ × ℝ → ℝ) ((𝓝[>] (0 : ℝ)) ×ˢ atTop) atTop)
  have he : Tendsto (fun p : ℝ × ℝ => ∫ u in 0..p.1, q u)
      ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 0) := by
    have h := ((hq.continuous_primitive 0).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).comp
        (tendsto_fst : Tendsto (Prod.fst : ℝ × ℝ → ℝ) ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝[>] 0))
    convert! h using 1 <;> simp
  simpa only [sub_zero] using (hR.sub he).congr (fun p => by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hq.intervalIntegrable (a := 0) (b := p.1))
      (hq.intervalIntegrable (a := p.1) (b := p.2))
    dsimp only [Function.comp_apply, id_eq]
    linarith)

theorem side_principalValue_limit (k : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun p : ℝ × ℝ => generalSideTruncation k (x + y) x p.1 p.2)
      ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 (2 * leftGenerator (killedPower k) (x, y))) := by
  let q : ℝ → ℝ := fun u => leftDifference (killedPower k) (x, y) u / (4 * u ^ 2)
  have hq : Integrable q := (integrable_killed_quotients k (z := (x, y)) ⟨hx, hy⟩).1
  have heven : ∀ u, q (-u) = q u := by
    intro u
    dsimp [q, leftDifference, secondDifference]
    simp only [neg_sq, sub_neg_eq_add, ← sub_eq_add_neg]
    ring
  have hev := integral_even_eq hq heven
  have hR : Tendsto (fun p : ℝ × ℝ => ((x + y) ^ k)⁻¹ / p.2)
      ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_snd
  have hi := ((truncated_integral_limit hq).const_mul 4).sub hR
  have hval : 4 * (∫ u in Ioi (0 : ℝ), q u) - 0 =
      2 * leftGenerator (killedPower k) (x, y) := by
    change _ = 2 * ∫ u, q u
    rw [hev]
    ring
  rw [hval] at hi
  apply hi.congr'
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < x := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hx).filter_mono nhdsWithin_le_nhds] with ε h0 h1
    exact ⟨h0, h1⟩
  filter_upwards [he.prod_mk (eventually_ge_atTop x)] with p hp
  exact (symmetric_integral_truncation k hx hy hp.1.1 hp.1.2 hp.2).symm

lemma killedPower_swap (k : ℕ) (z : ℝ × ℝ) : killedPower k z.swap = killedPower k z := by
  simp only [killedPower, positiveQuadrant, Set.mem_setOf_eq, Prod.fst_swap, Prod.snd_swap,
    and_comm, add_comm]

theorem pair_principalValue_limit (k : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasCornerGenerator k x y (pairGenerator (killedPower k) (x, y)) := by
  unfold HasCornerGenerator
  have hL := side_principalValue_limit k hx hy
  have hR := side_principalValue_limit k hy hx
  have he : leftGenerator (killedPower k) (y, x) = rightGenerator (killedPower k) (x, y) := by
    apply integral_congr_ae
    exact ae_of_all _ fun u => by
      simp only [secondDifference]
      have h1 := killedPower_swap k (x, y + u)
      have h2 := killedPower_swap k (x, y - u)
      have h3 := killedPower_swap k (x, y)
      simp only [Prod.swap_prod_mk] at h1 h2 h3
      rw [h1, h2, h3]
  rw [add_comm y x, he] at hR
  convert! (hL.add hR).div_const 2 using 1
  unfold pairGenerator
  ring

theorem killed_harmonic_generator {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) :
    pairGenerator (killedPower 2) z = 0 :=
  tendsto_nhds_unique (pair_principalValue_limit 2 hz.1 hz.2)
    (corner_harmonic_generator hz.1 hz.2)

theorem killed_perimeter_generator {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) :
    pairGenerator (killedPower 1) z = -(1 / (2 * z.1 * z.2)) :=
  tendsto_nhds_unique (pair_principalValue_limit 1 hz.1 hz.2)
    (corner_perimeter_generator hz.1 hz.2)

#print axioms killed_harmonic_generator
#print axioms killed_perimeter_generator

end CriticalFK.F04.Localization
