import CriticalFK.P156Split
import CriticalFK.F04PathDefinitions

/-! The killed generator on the power of the total length, as an absolutely
convergent symmetric integral, and its value from L5.8a. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P156
open F04

/-- The power `S^q`, killed outside the open quadrant. -/
def GG (q : ℝ) (z : ℝ × ℝ) : ℝ := if z ∈ positiveQuadrant then (z.1 + z.2) ^ q else 0

def dL (q : ℝ) (z : ℝ × ℝ) (u : ℝ) : ℝ := GG q z - (GG q (z + (u, 0)) + GG q (z - (u, 0))) / 2
def dR (q : ℝ) (z : ℝ × ℝ) (v : ℝ) : ℝ := GG q z - (GG q (z + (0, v)) + GG q (z - (0, v))) / 2

/-- Minus the killed generator of `S^q`. -/
def Lam (q : ℝ) (z : ℝ × ℝ) : ℝ :=
  (∫ u, dL q z u / (2 * u ^ 2)) + ∫ v, dR q z v / (2 * v ^ 2)

lemma GG_swap (q : ℝ) (z : ℝ × ℝ) : GG q z.swap = GG q z := by
  have h : z.swap ∈ positiveQuadrant ↔ z ∈ positiveQuadrant := and_comm
  unfold GG
  by_cases hz : z ∈ positiveQuadrant
  · rw [ite_eq_left (h.2 hz), ite_eq_left hz, Prod.fst_swap, Prod.snd_swap, add_comm]
  · rw [ite_eq_right (fun h' => hz (h.1 h')), ite_eq_right hz]

lemma dR_eq (q : ℝ) (z : ℝ × ℝ) (v : ℝ) : dR q z v = dL q z.swap v := by
  unfold dR dL
  rw [GG_swap, ← GG_swap q (z + (0, v)), ← GG_swap q (z - (0, v))]
  simp

lemma GG_nonneg (q : ℝ) (z : ℝ × ℝ) : 0 ≤ GG q z := by
  unfold GG; split_ifs with h
  · exact Real.rpow_nonneg (add_pos h.1 h.2).le _
  · rfl

variable {q : ℝ}

/-- On the positive half line, the symmetric difference is a function of the two regimes. -/
lemma dL_near {x y u : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : 0 ≤ u) (hux : u < x) :
    dL q (x, y) u / u ^ 2 = (x + y) ^ (q - 2) * (-(1 / 2) * sig q (u / (x + y))) := by
  have hS : 0 < x + y := add_pos hx hy
  have a : GG q ((x, y) + (u, 0)) = (x + y + u) ^ q := by
    rw [GG, ite_eq_left ⟨by simp; linarith, by simpa using hy⟩]; congr 1; simp; ring
  have b : GG q ((x, y) - (u, 0)) = (x + y + -u) ^ q := by
    rw [GG, ite_eq_left ⟨by simp; linarith, by simpa using hy⟩]; congr 1; simp; ring
  have c : GG q (x, y) = (x + y) ^ q := ite_eq_left ⟨hx, hy⟩
  have h1 := ff_scale hS q (u := u) (by linarith)
  have h2 := ff_scale hS q (u := -u) (by linarith)
  rw [neg_sq, neg_div] at h2
  unfold dL sig
  rw [a, b, c, show (x + y) ^ (q - 2) * (-(1 / 2) * (ff q (u / (x + y)) + ff q (-(u / (x + y))))) =
    -(1 / 2) * ((x + y) ^ (q - 2) * ff q (u / (x + y)) +
      (x + y) ^ (q - 2) * ff q (-(u / (x + y)))) by ring, ← h1, ← h2]
  ring

lemma dL_far {x y u : ℝ} (hx : 0 < x) (hy : 0 < y) (hux : x ≤ u) :
    dL q (x, y) u / u ^ 2 = 1 / 2 * ((x + y) ^ q * u ^ (-2 : ℝ)) -
      1 / 2 * ((x + y) ^ (q - 2) * ff q (u / (x + y))) := by
  have hS : 0 < x + y := add_pos hx hy
  have hu : 0 < u := hx.trans_le hux
  have a : GG q ((x, y) + (u, 0)) = (x + y + u) ^ q := by
    rw [GG, ite_eq_left ⟨by simp; linarith, by simpa using hy⟩]; congr 1; simp; ring
  have b : GG q ((x, y) - (u, 0)) = 0 := by
    rw [GG, ite_eq_right]; rintro ⟨h, -⟩; simp at h; linarith
  have c : GG q (x, y) = (x + y) ^ q := ite_eq_left ⟨hx, hy⟩
  rw [← ff_scale hS q (u := u) (by linarith), Real.rpow_neg hu.le, Real.rpow_two]
  unfold dL
  rw [a, b, c]; ring

lemma dL_even (q : ℝ) (z : ℝ × ℝ) (u : ℝ) : dL q z (-u) = dL q z u := by
  unfold dL
  have e1 : z + (-u, 0) = z - (u, 0) := by ext <;> simp [sub_eq_add_neg]
  have e2 : z - (-u, 0) = z + (u, 0) := by ext <;> simp [sub_eq_add_neg]
  rw [e1, e2, add_comm (GG q (z - _))]

/-- One side of the generator. -/
theorem side_value (h0 : -1 < q) (hq : q ≤ 0) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∫ u, dL q (x, y) u / (2 * u ^ 2) = -(1 / 2) * ((x + y) ^ (q - 1) * side q (x / (x + y))) +
      1 / 2 * ∫ u in (0 : ℝ)..x, u ^ q / (x + y - u) ^ 2 := by
  have hS : 0 < x + y := add_pos hx hy
  have hxS : 0 < x / (x + y) := div_pos hx hS
  have hxS1 : x / (x + y) < 1 := by rw [div_lt_one hS]; linarith
  -- evenness
  have he : ∫ u, dL q (x, y) u / (2 * u ^ 2) = ∫ u in Ioi (0 : ℝ), dL q (x, y) u / u ^ 2 := by
    have h := integral_comp_abs (f := fun u => dL q (x, y) u / (2 * u ^ 2))
    have h2 : (fun u : ℝ => dL q (x, y) |u| / (2 * |u| ^ 2)) = fun u => dL q (x, y) u / (2 * u ^ 2) := by
      funext u
      rcases abs_choice u with h | h <;> rw [h]
      rw [dL_even, neg_sq]
    rw [h2] at h
    rw [h, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only; field_simp
  -- near part
  have hsc : IntervalIntegrable (fun u => sig q (u / (x + y))) volume 0 x := by
    have := (sig_int h0 hq hxS.le hxS1).comp_mul_right (c := (x + y)⁻¹)
    simpa [div_eq_mul_inv, hS.ne'] using this
  have n1 : IntegrableOn (fun u => dL q (x, y) u / u ^ 2) (Ioc 0 x) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    have := (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.le).1
      ((hsc.const_mul (-(1 / 2))).const_mul ((x + y) ^ (q - 2)))
    exact this.congr_fun (fun u hu => (dL_near hx hy hu.1.le hu.2).symm) measurableSet_Ioo
  have n2 : ∫ u in Ioc 0 x, dL q (x, y) u / u ^ 2 =
      -(1 / 2) * ((x + y) ^ (q - 1) * ∫ u in (0 : ℝ)..x / (x + y), sig q u) := by
    rw [integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo fun u hu => dL_near (q := q) hx hy hu.1.le hu.2,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.le,
      int_scale hS q (g := fun u => -(1 / 2) * sig q u) (fun u _ => rfl),
      intervalIntegral.integral_const_mul, zero_div]
    ring
  -- far part
  have f0 : IntegrableOn (fun u : ℝ => u ^ (-2 : ℝ)) (Ioi x) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hx
  have f1 : IntegrableOn (fun u => ff q (u / (x + y))) (Ioi x) := by
    have := (integrableOn_Ioi_comp_mul_right_iff (ff q) x (a := (x + y)⁻¹) (by positivity)).2
      (by simpa [div_eq_mul_inv] using ff_int hq hxS)
    simpa [div_eq_mul_inv] using this
  have f2 : ∫ u in Ioi x, ff q (u / (x + y)) = (x + y) * ∫ u in Ioi (x / (x + y)), ff q u := by
    have := integral_comp_mul_right_Ioi (ff q) x (b := (x + y)⁻¹) (by positivity)
    simpa [div_eq_mul_inv] using this
  have hG : IntegrableOn (fun u : ℝ => 1 / 2 * ((x + y) ^ q * u ^ (-2 : ℝ)) -
      1 / 2 * ((x + y) ^ (q - 2) * ff q (u / (x + y)))) (Ioi x) :=
    ((f0.const_mul _).const_mul _).sub ((f1.const_mul _).const_mul _)
  have m1 : IntegrableOn (fun u => dL q (x, y) u / u ^ 2) (Ioi x) :=
    hG.congr_fun (fun u hu => (dL_far hx hy (le_of_lt hu)).symm) measurableSet_Ioi
  have hp : (x + y) ^ (q - 1) = (x + y) ^ (q - 2) * (x + y) := by
    rw [show q - 1 = q - 2 + 1 by ring, Real.rpow_add_one hS.ne']
  have hp' : (x + y) ^ q = (x + y) ^ (q - 2) * (x + y) * (x + y) := by
    rw [← hp, ← Real.rpow_add_one hS.ne']; congr 1; ring
  have m2 : ∫ u in Ioi x, dL q (x, y) u / u ^ 2 =
      -(1 / 2) * ((x + y) ^ (q - 1) * ((∫ u in Ioi (x / (x + y)), ff q u) - 1 / (x / (x + y)))) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun u hu => dL_far (q := q) hx hy (le_of_lt hu),
      integral_sub ((f0.const_mul _).const_mul _) ((f1.const_mul _).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, f2,
      integral_Ioi_rpow_of_lt (by norm_num) hx, hp, hp']
    have : x ^ (-2 + 1 : ℝ) = x⁻¹ := by rw [show (-2 + 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rw [this]
    field_simp
    ring
  have hcc : (∫ u in (0 : ℝ)..x, u ^ q / (x + y - u) ^ 2) =
      (x + y) ^ (q - 1) * ∫ u in (0 : ℝ)..x / (x + y), cc q u := by
    rw [int_scale hS q (g := cc q) fun u hu => cc_scale hS q (by
      rw [uIcc_of_le hx.le] at hu; exact hu.1), zero_div]
  rw [he, ← Ioc_union_Ioi_eq_Ioi hx.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi n1 m1, n2, m2, hcc]
  unfold side
  ring

/-- Rate of the negative offspring cost, both sides. -/
def negRate (q : ℝ) (z : ℝ × ℝ) : ℝ :=
  (z.1 + z.2) ^ 2 / 2 * ((∫ u in (0 : ℝ)..z.1, u ^ q / (z.1 + z.2 - u) ^ 2) +
    ∫ u in (0 : ℝ)..z.2, u ^ q / (z.1 + z.2 - u) ^ 2)

/-- L5.8a for the killed symmetric generator. -/
theorem Lam_value (h0 : -1 < q) (hq : q ≤ 0) {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) :
    (z.1 + z.2) ^ 2 * Lam q z = cd q * (z.1 + z.2) ^ (q + 1) + negRate q z := by
  obtain ⟨x, y⟩ := z
  obtain ⟨hx, hy⟩ : 0 < x ∧ 0 < y := hz
  have hS : 0 < x + y := add_pos hx hy
  have h1 := side_value h0 hq hx hy
  have h2 := side_value h0 hq hy hx
  have hs : y / (y + x) = 1 - x / (x + y) := by rw [add_comm y x]; field_simp; ring
  have h3 := side_add h0 hq (div_pos hx hS) (by rw [div_lt_one hS]; linarith)
  have hp : (x + y) ^ (q + 1) = (x + y) ^ 2 * (x + y) ^ (q - 1) := by
    rw [← Real.rpow_two, ← Real.rpow_add hS]; congr 1; ring
  unfold Lam negRate
  simp only [dR_eq, Prod.swap_prod_mk]
  rw [h1, h2, hs, add_comm y x, hp]
  have h4 : side q (1 - x / (x + y)) = -2 * cd q - side q (x / (x + y)) := by linarith
  rw [h4]; ring

lemma negRate_nonneg (q : ℝ) {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) : 0 ≤ negRate q z := by
  have a : ∀ l : ℝ, 0 < l → 0 ≤ ∫ u in (0 : ℝ)..l, u ^ q / (z.1 + z.2 - u) ^ 2 := fun l hl =>
    intervalIntegral.integral_nonneg hl.le fun u hu => by
      have := Real.rpow_nonneg hu.1 q; positivity
  have := a _ hz.1; have := a _ hz.2
  unfold negRate; positivity

lemma Lam_nonneg (h0 : -1 < q) (hq : q ≤ 0) (hc : 0 ≤ cd q) {z : ℝ × ℝ}
    (hz : z ∈ positiveQuadrant) : 0 ≤ Lam q z := by
  have hS : 0 < z.1 + z.2 := add_pos hz.1 hz.2
  have h := Lam_value h0 hq hz
  have := negRate_nonneg q hz
  have := Real.rpow_nonneg hS.le (q + 1)
  have h3 : 0 ≤ (z.1 + z.2) ^ 2 * Lam q z := by rw [h]; positivity
  exact nonneg_of_mul_nonneg_right h3 (by positivity)

end CriticalFK.P156
