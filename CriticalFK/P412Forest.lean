import CriticalFK.S21DefsCounting

/-! P412, second part: counting occupied forests.

A forest is recorded as the list of its occupied levels `B_0, B_1, ...` with
`B_0 ⊆ {0,1}` and `B_{j+1}` inside the `R` children of `B_j`. With the weight
`x = 1/(R e)` for each box, summation from the finest level gives total weight at
most `(1+1/R)^2 ≤ 4`; hence at most `4 (e R)^S` forests have `S` boxes. No
parenthesis coding is needed and the coefficient of `log R` is exactly one. -/
noncomputable section
open scoped BigOperators Classical
open CriticalFK.S21
namespace CriticalFK.P412

/-- All possible children, in the next grid, of a finite set of boxes. -/
def children (R : ℕ) (B : Finset ℕ) : Finset ℕ :=
  (B ×ˢ Finset.range R).image fun p => R * p.1 + p.2

theorem mem_children {R : ℕ} (hR : 0 < R) {B : Finset ℕ} {x : ℕ} (h : x / R ∈ B) :
    x ∈ children R B :=
  Finset.mem_image.2 ⟨(x / R, x % R),
    Finset.mem_product.2 ⟨h, Finset.mem_range.2 (Nat.mod_lt _ hR)⟩, Nat.div_add_mod x R⟩

theorem children_card (R : ℕ) (B : Finset ℕ) : (children R B).card ≤ R * B.card := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_range, mul_comm]

/-- Lists of `k` occupied levels, the first one inside `Q`. -/
def forests (R : ℕ) : ℕ → Finset ℕ → Finset (List (Finset ℕ))
  | 0, _ => {[]}
  | k + 1, Q => Q.powerset.biUnion fun B => (forests R k (children R B)).image (B :: ·)

/-- Number of boxes of a list of levels. -/
def size (l : List (Finset ℕ)) : ℕ := (l.map Finset.card).sum

theorem mem_forests {R : ℕ} (G : ℕ → Finset ℕ) (h : ∀ j, G (j + 1) ⊆ children R (G j)) :
    ∀ (k a : ℕ) (Q : Finset ℕ), G a ⊆ Q → (List.range' a k).map G ∈ forests R k Q
  | 0, _, _, _ => by simp [forests]
  | k + 1, a, Q, hQ => by
    rw [List.range'_succ, List.map_cons, forests, Finset.mem_biUnion]
    exact ⟨G a, Finset.mem_powerset.2 hQ, Finset.mem_image.2
      ⟨_, mem_forests G h k (a + 1) _ (h a), rfl⟩⟩

theorem weight_le {R : ℕ} (hR : 0 < R) : ∀ (k : ℕ) (Q : Finset ℕ),
    ∑ l ∈ forests R k Q, ((R : ℝ) * Real.exp 1)⁻¹ ^ size l ≤ (1 + (R : ℝ)⁻¹) ^ Q.card
  | 0, Q => by
    have : (0 : ℝ) ≤ (R : ℝ)⁻¹ := by positivity
    simpa [forests, size] using one_le_pow₀ (by linarith : (1 : ℝ) ≤ 1 + (R : ℝ)⁻¹)
  | k + 1, Q => by
    have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
    have hy : (0 : ℝ) ≤ (R : ℝ)⁻¹ := by positivity
    set x := ((R : ℝ) * Real.exp 1)⁻¹ with hx
    have hx0 : 0 ≤ x := by positivity
    have step : x * (1 + (R : ℝ)⁻¹) ^ R ≤ (R : ℝ)⁻¹ := by
      have h1 : (1 + (R : ℝ)⁻¹) ^ R ≤ Real.exp 1 := by
        calc (1 + (R : ℝ)⁻¹) ^ R ≤ (Real.exp (R : ℝ)⁻¹) ^ R := by
              gcongr; linarith [Real.add_one_le_exp (R : ℝ)⁻¹]
          _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_inv_cancel₀ hR0.ne']
      calc _ ≤ x * Real.exp 1 := by gcongr
        _ = _ := by rw [hx]; field_simp
    rw [forests]
    calc _ ≤ ∑ B ∈ Q.powerset, ∑ l ∈ (forests R k (children R B)).image (B :: ·),
          x ^ size l := by
          refine (Finset.sum_biUnion fun B _ B' _ hne => ?_).le
          rw [Function.onFun, Finset.disjoint_left]
          intro l hl hl'
          obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hl
          obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hl'
          exact hne (List.cons.inj hb).1.symm
      _ ≤ ∑ B ∈ Q.powerset, ((R : ℝ)⁻¹) ^ B.card * 1 ^ (Q.card - B.card) := by
          refine Finset.sum_le_sum fun B _ => ?_
          rw [Finset.sum_image fun a _ b _ h => (List.cons.inj h).2]
          have e : ∀ l, x ^ size (B :: l) = x ^ B.card * x ^ size l := fun l => by
            rw [size, List.map_cons, List.sum_cons, pow_add, size]
          simp only [e]
          rw [← Finset.mul_sum, one_pow, mul_one]
          calc _ ≤ x ^ B.card * (1 + (R : ℝ)⁻¹) ^ (R * B.card) := by
                refine mul_le_mul_of_nonneg_left ((weight_le hR k _).trans ?_) (by positivity)
                exact pow_le_pow_right₀ (by linarith) (children_card R B)
            _ = (x * (1 + (R : ℝ)⁻¹) ^ R) ^ B.card := by rw [mul_pow, ← pow_mul]
            _ ≤ _ := by gcongr
      _ = _ := by rw [Finset.sum_pow_mul_eq_add_pow, add_comm]

/-- At most `4 (e R)^S` forests with two roots have `S` boxes. -/
theorem forest_count {R : ℕ} (hR : 0 < R) (k S : ℕ) :
    (((forests R k (Finset.range 2)).filter fun l => size l = S).card : ℝ) ≤
      4 * ((R : ℝ) * Real.exp 1) ^ S := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  set y := (R : ℝ) * Real.exp 1 with hy
  have hy0 : 0 < y := by positivity
  have h1 : (((forests R k (Finset.range 2)).filter fun l => size l = S).card : ℝ) *
      y⁻¹ ^ S ≤ 4 := by
    calc _ = ∑ l ∈ (forests R k (Finset.range 2)).filter (fun l => size l = S),
          y⁻¹ ^ size l := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun l hl => by rw [(Finset.mem_filter.1 hl).2]
      _ ≤ ∑ l ∈ forests R k (Finset.range 2), y⁻¹ ^ size l :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by positivity
      _ ≤ _ := weight_le hR k _
      _ ≤ (1 + 1) ^ 2 := by
          rw [Finset.card_range]
          have : (R : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hR)
          gcongr
      _ = 4 := by norm_num
  rwa [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h1

/-! ### The occupied levels of a code -/

/-- The occupied levels of a code, from the roots down to depth `J`. -/
def levels {R J n A B : ℕ} (depth : Fin n → ℕ) (c : AddressCode R J n A B) :
    List (Finset ℕ) :=
  (List.range' 0 (J + 1)).map (c.boxes depth)

theorem size_levels {R J n A B : ℕ} (depth : Fin n → ℕ) (c : AddressCode R J n A B) :
    size (levels depth c) = c.total depth := by
  rw [levels, size, List.map_map, ← List.range_eq_range', AddressCode.total,
    Finset.sum_range]
  rw [← List.sum_ofFn, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

theorem boxes_succ {R J n A B : ℕ} (hR : 0 < R) (depth : Fin n → ℕ)
    (c : AddressCode R J n A B) (j : ℕ) :
    c.boxes depth (j + 1) ⊆ children R (c.boxes depth j) := by
  intro x hx
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
  have he : j + 1 ≤ depth e := (Finset.mem_filter.1 he).2
  refine mem_children hR (Finset.mem_image.2 ⟨e, by simp; omega, ?_⟩)
  rw [AddressCode.box, AddressCode.box, Nat.div_div_eq_div_mul, ← pow_succ]
  congr 2; omega

theorem boxes_zero {R J n A B : ℕ} (hR : 0 < R) (depth : Fin n → ℕ)
    (c : AddressCode R J n A B) (hc : c.Valid depth) :
    c.boxes depth 0 ⊆ Finset.range 2 := by
  intro x hx
  obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hx
  rw [Finset.mem_range, AddressCode.box, Nat.sub_zero, Nat.div_lt_iff_lt_mul (by positivity)]
  exact (hc e).2

theorem levels_mem {R J n A B : ℕ} (hR : 0 < R) (depth : Fin n → ℕ)
    (c : AddressCode R J n A B) (hc : c.Valid depth) :
    levels depth c ∈ forests R (J + 1) (Finset.range 2) :=
  mem_forests _ (boxes_succ hR depth c) _ _ _ (boxes_zero hR depth c hc)

/-- An entry lies in a box of its own terminal level. -/
theorem terminal_mem {R J n A B : ℕ} (depth : Fin n → ℕ) (c : AddressCode R J n A B)
    (e : Fin n) : (c.terminal e).val ∈ c.boxes depth (depth e) :=
  Finset.mem_image.2 ⟨e, by simp, by simp [AddressCode.box]⟩

end CriticalFK.P412
