import CriticalFK.P1406Bad
import CriticalFK.P1754Count
import CriticalFK.P1427
import CriticalFK.P1298Fibre

/-! P1955: free lattice sums over a slab |w·Y + x| ≤ X. One coordinate with a nonzero coefficient is enough
to make the sum small; for the two endpoints of a sweep the bound C/P² of the endpoint law is used. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1955
open I01 P1431 P1406 P1298

/-- A product sum over a set S which is thin in the direction of one coordinate. -/
theorem prod_slab {ι E : Type} [Fintype ι] [Inhabited E] (h : ι → E → ℝ≥0∞) (S : (ι → E) → Prop)
    (i₀ : ι) (m ε : ℝ≥0∞) (hm : ∀ i, ∑' y, h i y ≤ m)
    (H : ∀ x, ∑' y, (if S (Function.update x i₀ y) then h i₀ y else 0) ≤ ε * m) :
    ∑' x : ι → E, (if S x then ∏ i, h i (x i) else 0) ≤ ε * m ^ Fintype.card ι := by
  let e := Equiv.funSplitAt i₀ E
  have h0 : ∀ y r, e.symm (y, r) i₀ = y := fun y r => by simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
  have h1 : ∀ y r (j : {j // j ≠ i₀}), e.symm (y, r) j.1 = r j := fun y r j => by
    simp [e, Equiv.funSplitAt, Equiv.piSplitAt, j.2]
  have h2 : ∀ y r, e.symm (y, r) = Function.update (e.symm (default, r)) i₀ y := fun y r => by
    funext j
    by_cases hj : j = i₀
    · subst hj; rw [h0, Function.update_self]
    · rw [Function.update_of_ne hj, h1 y r ⟨j, hj⟩, h1 default r ⟨j, hj⟩]
  have h3 : ∀ r y, (if S (e.symm (y, r)) then ∏ i, h i (e.symm (y, r) i) else 0) =
      (∏ j : {j // j ≠ i₀}, h j.1 (r j)) *
        (if S (Function.update (e.symm (default, r)) i₀ y) then h i₀ y else 0) := fun r y => by
    rw [← h2, Fintype.prod_eq_mul_prod_subtype_ne _ i₀, h0]
    simp only [h1]
    split_ifs
    · rw [mul_comm]
    · rw [mul_zero]
  rw [← e.symm.tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
  simp only [h3, ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum fun r => mul_le_mul_right (H _) _).trans ?_
  rw [ENNReal.tsum_mul_right, tsum_pi fun (j : {j // j ≠ i₀}) y => h j.1 y]
  refine (mul_le_mul_left (Finset.prod_le_prod fun j _ => hm j.1) _).trans (le_of_eq ?_)
  have h4 := Fintype.prod_eq_mul_prod_subtype_ne (fun _ : ι => m) i₀
  rw [Finset.prod_const, Finset.card_univ] at h4
  rw [h4]; ring

/-- One coordinate. -/
theorem line_sum {u : ℝ} (hu : u ≠ 0) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∃ P₀ : ℝ, ∀ P ≥ P₀, 1 < P →
    ∀ x : ℝ, ∑' y : ℤ, (if |u * y + x| ≤ η * P then gw P y else 0) ≤
      ENNReal.ofReal ε * ENNReal.ofReal (4 * Real.exp 1 * P) := by
  have hu' := abs_pos.2 hu
  refine ⟨ε * |u| / 2, by positivity, 1 / ε, fun P hP hP1 x => ?_⟩
  have hP0 : 0 < P := by linarith
  have h1 : ∀ y : ℤ, (if |u * y + x| ≤ ε * |u| / 2 * P then gw P y else 0) ≤
      P1754.ind ((y : ℝ) + x / u) (ε * P / 2) := by
    intro y
    split_ifs with h
    · have h2 : |(y : ℝ) + x / u| ≤ ε * P / 2 := by
        have e : u * y + x = u * ((y : ℝ) + x / u) := by field_simp
        rw [e, abs_mul] at h
        exact le_of_mul_le_mul_left (h.trans (le_of_eq (by ring))) hu'
      rw [P1754.ind, ite_eq_left h2]; exact gw_le_one P y
    · exact zero_le
  refine (ENNReal.tsum_le_tsum h1).trans ((P1754.interval_count _ _ (by positivity)).trans ?_)
  rw [← ENNReal.ofReal_mul hε.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : 1 ≤ ε * P := by rw [ge_iff_le, div_le_iff₀ hε] at hP; linarith
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  nlinarith

/-- Two coordinates. -/
theorem plane_sum {u v : ℝ} (hu : u ≠ 0 ∨ v ≠ 0) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∃ P₀ : ℝ,
    ∀ P ≥ P₀, 1 < P → ∀ x : ℝ, ∑' z : ℤ × ℤ, (if |u * z.1 + v * z.2 + x| ≤ η * P then
      gw P z.1 * gw P z.2 else 0) ≤ ENNReal.ofReal ε * ENNReal.ofReal (4 * Real.exp 1 * P) ^ 2 := by
  rcases hu with hu | hu <;> obtain ⟨η, hη, P₀, h⟩ := line_sum hu hε <;>
    refine ⟨η, hη, P₀, fun P hP hP1 x => ?_⟩ <;> rw [ENNReal.tsum_prod']
  · rw [ENNReal.tsum_comm]
    have h1 : ∀ b a : ℤ, (if |u * a + v * b + x| ≤ η * P then gw P a * gw P b else 0) =
        gw P b * (if |u * a + (v * b + x)| ≤ η * P then gw P a else 0) := fun b a => by
      rw [add_assoc]; split_ifs
      · rw [mul_comm]
      · rw [mul_zero]
    simp only [h1, ENNReal.tsum_mul_left]
    refine (ENNReal.tsum_le_tsum fun b => mul_le_mul_right (h P hP hP1 _) _).trans ?_
    rw [ENNReal.tsum_mul_right]
    exact (mul_le_mul_left (gw_sum hP1.le) _).trans (le_of_eq (by ring))
  · have h1 : ∀ a b : ℤ, (if |u * a + v * b + x| ≤ η * P then gw P a * gw P b else 0) =
        gw P a * (if |v * b + (u * a + x)| ≤ η * P then gw P b else 0) := fun a b => by
      rw [show u * (a : ℝ) + v * b + x = v * b + (u * a + x) by ring]; split_ifs
      · rfl
      · rw [mul_zero]
    simp only [h1, ENNReal.tsum_mul_left]
    refine (ENNReal.tsum_le_tsum fun b => mul_le_mul_right (h P hP hP1 _) _).trans ?_
    rw [ENNReal.tsum_mul_right]
    exact (mul_le_mul_left (gw_sum hP1.le) _).trans (le_of_eq (by ring))

/-- Mass of all words of one free sweep with the endpoint z. -/
def ending (T : ℝ) (z : ℤ × ℤ) : ℝ≥0∞ := ∑' w : List S08.RawMove,
  if wordEndpoint w = z then S13.positiveCountMass T w.length * P1297.rawWordWeight w else 0

theorem ending_sum {T : ℝ} (hT : 1 ≤ T) :
    ∑' z, ending T z ≤ ENNReal.ofReal (2 * Real.exp 2 * T) := by
  unfold ending
  rw [ENNReal.tsum_comm]
  refine le_trans (le_of_eq ?_) (count_upper T hT)
  rw [← word_sum]
  exact tsum_congr fun w => by rw [tsum_ite_eq']

/-- Words shorter than x have little mass; the others have their endpoint spread out. -/
theorem ending_split (T x : ℝ) (hT : 1 ≤ T) (hx : 0 ≤ x) (q : ℝ≥0∞)
    (h : ∀ n : ℕ, x ≤ n → ∀ z : ℤ × ℤ, S12.endpointLaw n {z} ≤ q) :
    ∃ s : ℤ × ℤ → ℝ≥0∞, ∑' z, s z ≤ ENNReal.ofReal x ∧
      ∀ z, ending T z ≤ s z + ENNReal.ofReal (2 * Real.exp 2 * T) * q := by
  let a (n : ℕ) : ℝ≥0∞ := if (n : ℝ) < x then S13.positiveCountMass T n else 0
  let b (n : ℕ) : ℝ≥0∞ := if (n : ℝ) < x then 0 else S13.positiveCountMass T n
  refine ⟨fun z => ∑' w : List S08.RawMove, if wordEndpoint w = z then
    a w.length * P1297.rawWordWeight w else 0, ?_, fun z => ?_⟩
  · rw [ENNReal.tsum_comm]
    refine le_trans (le_of_eq ?_) (count_short T x hx)
    rw [← word_sum]
    exact tsum_congr fun w => by rw [tsum_ite_eq']
  · have h1 : ∀ w : List S08.RawMove, (if wordEndpoint w = z then
        S13.positiveCountMass T w.length * P1297.rawWordWeight w else 0) =
        (if wordEndpoint w = z then a w.length * P1297.rawWordWeight w else 0) +
        ∑' n, b n * (if w.length = n ∧ wordEndpoint w = z then P1297.rawWordWeight w else 0) := by
      intro w
      rw [tsum_eq_single w.length fun n hn => by simp [Ne.symm hn]]
      by_cases hz : wordEndpoint w = z
      · by_cases hl : (w.length : ℝ) < x <;> simp [a, b, hz, hl]
      · simp [hz]
    rw [ending, tsum_congr h1, ENNReal.tsum_add]
    refine add_le_add le_rfl ?_
    rw [ENNReal.tsum_comm]
    simp only [ENNReal.tsum_mul_left]
    refine le_trans (ENNReal.tsum_le_tsum (g := fun n => S13.positiveCountMass T n * q) fun n => ?_) ?_
    · rw [P1297.rawWords_endpoint_sum raw_law]
      by_cases hl : (n : ℝ) < x
      · simp [b, hl]
      · simp only [b, hl, ite_false]; exact mul_le_mul_right (h n (not_lt.1 hl) z) _
    · rw [ENNReal.tsum_mul_right]; exact mul_le_mul_left (count_upper T hT) _

/-- **One sweep.** The two endpoint coordinates put little mass into a thin strip. -/
theorem sweep_sum {u v : ℝ} (hu : u ≠ 0 ∨ v ≠ 0) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∃ P₀ : ℝ,
    ∀ P ≥ P₀, 1 < P → ∀ x : ℝ, ∑' z : ℤ × ℤ, (if |u * z.1 + v * z.2 + x| ≤ η * P then
      gw P z.1 * gw P z.2 * ending (F05.peelingTime P) z else 0) ≤
        ENNReal.ofReal ε * ENNReal.ofReal (2 * Real.exp 2 * F05.peelingTime P) := by
  obtain ⟨C, hC, hend⟩ := P1427.endpointLaw_le hε
  let K := C * (4 * Real.exp 1) ^ 2
  have hK : 0 < K := by positivity
  obtain ⟨η, hη, P₀, h⟩ := plane_sum hu (show 0 < ε / (2 * K) by positivity)
  refine ⟨η, hη, P₀, fun P hP hP1 x => ?_⟩
  have hP0 : 0 < P := by linarith
  set T := F05.peelingTime P
  have hT : 1 < T := one_lt_peeling hP1
  have hT0 : 0 < T := by linarith
  obtain ⟨s, hs, hle⟩ := ending_split T (ε * T) hT.le (by positivity) _ (hend P hP1)
  have h1 : ∀ z : ℤ × ℤ, (if |u * z.1 + v * z.2 + x| ≤ η * P then
      gw P z.1 * gw P z.2 * ending T z else 0) ≤ s z +
        (if |u * z.1 + v * z.2 + x| ≤ η * P then gw P z.1 * gw P z.2 else 0) *
          (ENNReal.ofReal (2 * Real.exp 2 * T) * ENNReal.ofReal (C / P ^ 2)) := by
    intro z
    split_ifs
    · refine (mul_le_mul_right (hle z) _).trans ?_
      rw [mul_add]
      refine add_le_add ?_ le_rfl
      exact mul_le_of_le_one_left zero_le (mul_le_one' (gw_le_one _ _) (gw_le_one _ _))
    · exact zero_le
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
  refine (add_le_add hs (mul_le_mul_left (h P hP hP1 x) _)).trans ?_
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : ε / (2 * K) * (4 * Real.exp 1 * P) ^ 2 * (2 * Real.exp 2 * T * (C / P ^ 2)) =
      Real.exp 2 * (ε * T) := by
    simp only [K]; field_simp
  rw [e]
  have he : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have : 0 < ε * T := by positivity
  nlinarith

end CriticalFK.P1955
