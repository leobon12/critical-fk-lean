import CriticalFK.P1500Words

/-! Words of at most `Λ r` steps stay in the box `δ P` with probability bounded below. -/
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P1500
open CriticalFK.I01 CriticalFK.P578

/-- Sum over the end points of a box. -/
theorem box_mass {n : ℕ} {K R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t)
    (h : ∀ z ∈ P393.box R, ENNReal.ofReal t ≤ P33.wordLaw P33.rawWeight n (P393.stay n K z)) :
    ENNReal.ofReal (R ^ 2 * t) ≤
      P33.wordLaw P33.rawWeight n {u | ∀ j ≤ n, ‖S08.wordVector u j‖ ≤ K} := by
  have hd : Set.PairwiseDisjoint (↑(P393.box R)) (P393.stay n K) := by
    intro y _ z _ hyz
    refine Set.disjoint_left.2 fun v hv hv' => hyz (hv.1.symm.trans hv'.1)
  calc ENNReal.ofReal (R ^ 2 * t) ≤ ENNReal.ofReal ((P393.box R).card * t) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (P393.card_box hR) ht)
    _ = ∑ _z ∈ P393.box R, ENNReal.ofReal t := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ∑ z ∈ P393.box R, P33.wordLaw P33.rawWeight n (P393.stay n K z) := Finset.sum_le_sum h
    _ = P33.wordLaw P33.rawWeight n (⋃ z ∈ P393.box R, P393.stay n K z) :=
        (measure_biUnion_finset hd fun _ _ => .of_discrete).symm
    _ ≤ _ := measure_mono fun v hv => by
        simp only [mem_iUnion] at hv
        obtain ⟨z, _, hz⟩ := hv
        exact hz.2

theorem small_mass : SmallMass := by
  intro δ Λ hδ hΛ
  obtain ⟨η, c, P₀, hη, -, hc, H⟩ := P393.stay_mass_ge (P393.logTail_of P73.E3_3_of)
    (κ := δ) (b := Λ / 2) (A := 4 * Λ) hδ (by positivity)
  refine ⟨η ^ 2 * c, max (Real.exp 8) (max P₀ (1 / Λ)), by positivity, fun r hr n hn => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hr
  obtain ⟨r1, r2, r3⟩ := hr
  have hr0 : 0 < r := (Real.exp_pos 8).trans_le r1
  have hr4 : Real.exp 4 ≤ r := (Real.exp_le_exp.2 (by norm_num)).trans r1
  have hP1 : 1 < unitPerimeter r := (P33.clock_inverse hr4).1
  have hP0 : 0 < unitPerimeter r := by linarith
  obtain ⟨u1, u2⟩ := P393.clock_upper r1
  change r ≤ unitPerimeter r at u1
  change r / 2 ≤ F05.peelingTime (unitPerimeter r) at u2
  rw [div_le_iff₀ hΛ] at r3
  have hN : Λ * r ≤ (⌈Λ * r⌉₊ : ℝ) := Nat.le_ceil _
  have hN' : (⌈Λ * r⌉₊ : ℝ) < Λ * r + 1 := Nat.ceil_lt_add_one (by positivity)
  have hnN : n ≤ ⌈Λ * r⌉₊ := by exact_mod_cast hn.trans hN
  have d1 : Λ / 2 ≤ P33.duration (unitPerimeter r) ⌈Λ * r⌉₊ := P33.duration_clock hr4 hN
  have d2 : P33.duration (unitPerimeter r) ⌈Λ * r⌉₊ ≤ 4 * Λ := by
    unfold P33.duration
    rw [div_le_iff₀ (P33.peelingTime_pos hP1)]
    nlinarith
  have hR : 0 ≤ η * unitPerimeter r := by positivity
  have G := box_mass (n := ⌈Λ * r⌉₊) (K := δ * unitPerimeter r) hR
    (t := c / unitPerimeter r ^ 2) (by positivity)
    fun z hz => H _ (r2.trans u1) hP1 _ ⟨d1, d2⟩ z (P393.norm_box hR hz)
  have e : (η * unitPerimeter r) ^ 2 * (c / unitPerimeter r ^ 2) = η ^ 2 * c := by
    field_simp
  rw [e] at G
  exact G.trans ((raw_le _ _).trans (shorter hnN _))

end CriticalFK.P1500
