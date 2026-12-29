import CriticalFK.P1758Pick
import CriticalFK.I01DefsMixedPair

/-! P1758: lengths m j of the loops in a ring (0 if there is none), their chances at every label i, and the two densities.
The shell with label i shows ONE candidate, drawn by the chances q i. The prototype shows the candidates of all labels, with
small shares, and the candidate of the rest. All candidates are bounded together: the long loops win at high labels. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1758
open CriticalFK.I01

/-! `Shape`, `Shape.weight`: `I01DefsMixedPair`. -/

variable (g : Shape)

theorem weight_pos {s : ℝ} (hs : 0 < s) : 0 < g.weight s := mul_pos (Real.rpow_pos_of_pos hs _) (Real.exp_pos _)

theorem weight_measurable : Measurable g.weight := by unfold Shape.weight; fun_prop

/-- Seen from the label i the longer loop gains. -/
theorem weight_dom {s t : ℝ} (hs : 0 < s) (h : s ≤ t) (i : ℕ) :
    g.weight (s / 2 ^ i) * g.weight t ≤ g.weight s * g.weight (t / 2 ^ i) := by
  have ht := hs.trans_le h
  have hp : (0:ℝ) < 2 ^ i := by positivity
  have h1 : (1:ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have e : ∀ x y : ℝ, 0 < x → 0 < y → g.weight (x / 2^i) * g.weight y = (x ^ g.a * y ^ g.a / (2 ^ i) ^ g.a) *
      Real.exp ((-(g.b * (x / 2^i)) - g.c / (x / 2^i)) + (-(g.b * y) - g.c / y)) := fun x y hx hy => by
    unfold Shape.weight
    rw [Real.div_rpow hx.le hp.le, Real.exp_add]; ring
  rw [mul_comm (g.weight s), e s t hs ht, e t s ht hs, mul_comm (t ^ g.a)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h2 : g.c / t ≤ g.c / s := div_le_div_of_nonneg_left g.c_nonneg hs h
  have e1 : ∀ x : ℝ, 0 < x → g.c / (x / 2^i) = 2^i * (g.c / x) := fun x hx => by field_simp
  rw [e1 s hs, e1 t ht]
  have h3 : (2^i - 1) * (g.c / t) ≤ (2^i - 1) * (g.c / s) := mul_le_mul_of_nonneg_left h2 (by linarith)
  have h4 : g.b * (t / 2^i) + g.b * s ≤ g.b * (s / 2^i) + g.b * t := by
    have h5 : t / 2^i - s / 2^i ≤ t - s := by
      rw [← sub_div]; exact div_le_self (by linarith) h1
    nlinarith [g.b_nonneg]
  linarith

/-- Weight of the index j at the label i. -/
def mass (i : ℕ) (m : ℕ → ℝ) (j : ℕ) : ℝ≥0∞ := if 0 < m j then ENNReal.ofReal (g.weight (m j / 2 ^ i)) else 0

/-- Chance of the index j at the label i, among the loops in the ring. -/
def chance (i : ℕ) (m : ℕ → ℝ) (j : ℕ) : ℝ≥0∞ := mass g i m j / ∑' k, mass g i m k

/-- Finite whole weight at the prototype, and a longest loop. -/
def Nice (m : ℕ → ℝ) : Prop := ∑' k, mass g 0 m k ≠ ∞ ∧ ∃ r, 0 < m r ∧ ∀ j, m j ≤ m r

variable {g} {m : ℕ → ℝ} {i j : ℕ}

theorem mass_zero : mass g i m j = 0 ↔ ¬ 0 < m j := by
  unfold mass
  split_ifs with h
  · simp [weight_pos g (div_pos h (by positivity : (0:ℝ) < 2^i)), h]
  · simp [h]

theorem mass_ne_top : mass g i m j ≠ ∞ := by unfold mass; split_ifs <;> simp

theorem mass_dom {r : ℕ} (hr : 0 < m r) (h : m j ≤ m r) : mass g i m j * mass g 0 m r ≤ mass g 0 m j * mass g i m r := by
  by_cases hj : 0 < m j
  · simp only [mass, hj, hr, ite_true, pow_zero, div_one]
    rw [← ENNReal.ofReal_mul (weight_pos g (by positivity)).le, ← ENNReal.ofReal_mul (weight_pos g hj).le]
    exact ENNReal.ofReal_le_ofReal (weight_dom g hj h i)
  · simp [mass, hj]

theorem total_pos {r : ℕ} (hr : 0 < m r) : ∑' k, mass g i m k ≠ 0 := fun h =>
  (mass_zero.1 (ENNReal.tsum_eq_zero.1 h r)) hr

theorem total_fin (h : Nice g m) : ∑' k, mass g i m k ≠ ∞ := by
  obtain ⟨h1,r,hr,hm⟩ := h
  have h2 : (∑' k, mass g i m k) * mass g 0 m r ≤ (∑' k, mass g 0 m k) * mass g i m r := by
    rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun k => mass_dom hr (hm k)
  intro h3
  rw [h3, ENNReal.top_mul (by simpa [mass_zero] using hr)] at h2
  exact (ENNReal.mul_ne_top h1 mass_ne_top) (top_le_iff.1 h2)

theorem chance_sum (h : Nice g m) : ∑' k, chance g i m k = 1 := by
  obtain ⟨r,hr,-⟩ := h.2
  unfold chance
  simp_rw [div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_inv_cancel (total_pos hr) (total_fin h)

theorem chance_zero (h : Nice g m) : chance g i m j = 0 ↔ ¬ 0 < m j := by
  rw [chance, ENNReal.div_eq_zero_iff, mass_zero]
  simp [total_fin h]

theorem chance_le_one (h : Nice g m) : chance g i m j ≤ 1 := by
  rw [← chance_sum (i := i) h]; exact ENNReal.le_tsum j

theorem chance_ne_top (h : Nice g m) : chance g i m j ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (chance_le_one h)

variable (g m) in
/-- One bound for the chances at all labels by the chances at the prototype. -/
def bound : ℝ≥0∞ := 1 + ⨆ i, ⨆ j, chance g i m j / chance g 0 m j

theorem one_le_bound : 1 ≤ bound g m := le_self_add

theorem bound_ne_top (h : Nice g m) : bound g m ≠ ∞ := by
  obtain ⟨r,hr,hm⟩ := h.2
  have h0 : mass g 0 m r ≠ 0 := by simpa [mass_zero] using hr
  refine ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,ne_top_of_le_ne_top
    (b := (∑' k, mass g 0 m k) / mass g 0 m r) (ENNReal.div_ne_top (total_fin h) h0) (iSup₂_le fun i j => ?_)⟩
  refine ENNReal.div_le_of_le_mul ?_
  set S := ∑' k, mass g 0 m k with hS
  have hS0 : S ≠ 0 := total_pos hr
  have hS1 : S ≠ ∞ := total_fin h
  have e : S / mass g 0 m r * chance g 0 m j = mass g 0 m j / mass g 0 m r := by
    rw [chance, ← hS, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    calc _ = (S * S⁻¹) * (mass g 0 m j * (mass g 0 m r)⁻¹) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel hS0 hS1, one_mul]
  rw [e, chance]
  refine ENNReal.div_le_of_le_mul ?_
  rw [← ENNReal.mul_div_right_comm]
  refine (ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl mass_ne_top)).2 ?_
  exact (mass_dom hr (hm j)).trans (mul_le_mul_right (ENNReal.le_tsum r) _)

theorem chance_le (h : Nice g m) : chance g i m j ≤ bound g m * chance g 0 m j := by
  by_cases h0 : chance g 0 m j = 0
  · rw [(chance_zero h).2 ((chance_zero h).1 h0)]; exact zero_le
  · refine (ENNReal.div_le_iff h0 (chance_ne_top h)).1 ?_
    exact (le_iSup₂ (f := fun i j => chance g i m j / chance g 0 m j) i j).trans le_add_self

/-! ### The densities -/

variable (g m) in
/-- Share of the label i in the pool of the prototype. -/
def share (i : ℕ) : ℝ≥0∞ := (2:ℝ≥0∞)⁻¹ ^ (i+1) * (2 * bound g m)⁻¹

variable (g m) in
/-- What the labels take away from the chance of j. -/
def taken (j : ℕ) : ℝ≥0∞ := ∑' i, share g m i * chance g i m j

variable (g m) in
/-- The chances which are left. -/
def rest (j : ℕ) : ℝ≥0∞ := chance g 0 m j - taken g m j

/-- Density of the pool at a shell with label i when the central loop is the loop j. -/
def shellDensity (g : Shape) (i : ℕ) (m : ℕ → ℝ) (j : ℕ) (u : ℝ) : ℝ≥0∞ :=
  (if pick (chance g i m) u = j then 1 else 0) / chance g i m j

/-- Density of the pool at the prototype when the central loop is the loop j. -/
def protoDensity (g : Shape) (m : ℕ → ℝ) (j : ℕ) (u : ℝ) : ℝ≥0∞ :=
  (∑' i, share g m i * (if pick (chance g i m) u = j then 1 else 0) +
    (∑' k, rest g m k) * (if pick (rest g m) u = j then 1 else 0)) / chance g 0 m j

theorem share_sum : ∑' i, share g m i = (2 * bound g m)⁻¹ := by
  unfold share
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

theorem share_ne_zero (h : Nice g m) : share g m i ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ (by simp)) (ENNReal.inv_ne_zero.2 (ENNReal.mul_ne_top (by simp) (bound_ne_top h)))

theorem share_le : ∑' i, share g m i ≤ 2⁻¹ := by
  rw [share_sum]
  exact ENNReal.inv_le_inv.2 (by simpa using mul_le_mul_right (one_le_bound (g := g) (m := m)) 2)

theorem taken_le (h : Nice g m) : taken g m j ≤ chance g 0 m j := by
  calc taken g m j ≤ ∑' i, share g m i * (bound g m * chance g 0 m j) :=
        ENNReal.tsum_le_tsum fun i => mul_le_mul_right (chance_le h) _
    _ = (2 * bound g m)⁻¹ * (bound g m * chance g 0 m j) := by rw [ENNReal.tsum_mul_right, share_sum]
    _ = 2⁻¹ * ((bound g m)⁻¹ * bound g m) * chance g 0 m j := by
        rw [ENNReal.mul_inv (by simp) (by simp)]; ring
    _ = 2⁻¹ * chance g 0 m j := by
        rw [ENNReal.inv_mul_cancel (fun h0 => by have := one_le_bound (g := g) (m := m); simp [h0] at this) (bound_ne_top h), mul_one]
    _ ≤ 1 * chance g 0 m j := mul_le_mul_left (by simp) _
    _ = _ := one_mul _

theorem rest_add (h : Nice g m) : rest g m j + taken g m j = chance g 0 m j := tsub_add_cancel_of_le (taken_le h)

theorem rest_le : rest g m j ≤ chance g 0 m j := tsub_le_self

theorem taken_sum (h : Nice g m) : ∑' j, taken g m j = ∑' i, share g m i := by
  unfold taken
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun i => by rw [ENNReal.tsum_mul_left, chance_sum h, mul_one]

theorem rest_sum (h : Nice g m) : ∑' j, rest g m j + ∑' i, share g m i = 1 := by
  rw [← taken_sum h, ← ENNReal.tsum_add, ← chance_sum (i := 0) h]
  exact tsum_congr fun j => rest_add h

theorem rest_total_ne_zero (h : Nice g m) : ∑' j, rest g m j ≠ 0 := fun h0 => by
  have h1 := rest_sum h
  rw [h0, zero_add] at h1
  have h2 := share_le (g := g) (m := m)
  rw [h1] at h2
  exact absurd h2 (by simp)

theorem rest_total_ne_top (h : Nice g m) : ∑' j, rest g m j ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (rest_sum h ▸ le_self_add)

theorem pick_chance {u : ℝ} (h : Nice g m) (hu : u < 1) : 0 < m (pick (chance g i m) u) := by
  by_contra hn
  exact pick_pos (by rw [chance_sum h]; simp) (by rw [chance_sum h]; simp) hu ((chance_zero h).2 hn)

theorem shell_split {u : ℝ} (h : Nice g m) (hu : u < 1) : ∑' j, chance g i m j * shellDensity g i m j u = 1 := by
  rw [tsum_eq_single (pick (chance g i m) u)]
  · rw [shellDensity, ite_eq_left rfl]
    exact ENNReal.mul_div_cancel (fun h0 => (chance_zero h).1 h0 (pick_chance h hu)) (chance_ne_top h)
  · intro j hj
    rw [shellDensity, ite_eq_right (Ne.symm hj)]; simp

theorem pick_int {w : ℕ → ℝ≥0∞} (h0 : ∑' k, w k ≠ 0) (h1 : ∑' k, w k ≠ ∞) (n : ℕ) :
    ∫⁻ u, (if pick w u = n then 1 else 0) ∂seedLaw = w n / ∑' k, w k := by
  have hm : MeasurableSet {u | pick w u = n} := measurableSet_eq_fun
    (pick_measurable (X := ℝ) (w := fun _ => w) (fun _ => measurable_const) measurable_id) measurable_const
  rw [← pick_law h0 h1, ← lintegral_indicator_one hm]
  exact lintegral_congr fun u => by simp [indicator]

theorem shell_one (h : Nice g m) (hj : 0 < m j) : ∫⁻ u, shellDensity g i m j u ∂seedLaw = 1 := by
  have h0 : chance g i m j ≠ 0 := fun h0 => (chance_zero h).1 h0 hj
  unfold shellDensity
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 h0), pick_int (by rw [chance_sum h]; simp) (by rw [chance_sum h]; simp),
    chance_sum h, div_one, ENNReal.mul_inv_cancel h0 (chance_ne_top h)]

theorem proto_split {u : ℝ} (h : Nice g m) (hu : u < 1) : ∑' j, chance g 0 m j * protoDensity g m j u = 1 := by
  have e : ∀ j, chance g 0 m j * protoDensity g m j u = ∑' i, share g m i * (if pick (chance g i m) u = j then 1 else 0) +
      (∑' k, rest g m k) * (if pick (rest g m) u = j then 1 else 0) := fun j => by
    by_cases h0 : chance g 0 m j = 0
    · have h1 : ∀ i, pick (chance g i m) u ≠ j := fun i hi => (chance_zero h).1 h0 (hi ▸ pick_chance h hu)
      have h2 : pick (rest g m) u ≠ j := fun hi => pick_pos (rest_total_ne_zero h) (rest_total_ne_top h) hu
        (by rw [hi]; exact le_antisymm (h0 ▸ rest_le) zero_le)
      simp [h0, h1, h2]
    · exact ENNReal.mul_div_cancel h0 (chance_ne_top h)
  have hs : ∀ n : ℕ, ∑' j, (if n = j then (1:ℝ≥0∞) else 0) = 1 := fun n => by
    rw [tsum_eq_single n (fun j hj => ite_eq_right (Ne.symm hj)), ite_eq_left rfl]
  simp_rw [e]
  rw [ENNReal.tsum_add, ENNReal.tsum_comm, ENNReal.tsum_mul_left, hs, mul_one]
  simp_rw [ENNReal.tsum_mul_left, hs, mul_one]
  rw [add_comm, rest_sum h]

theorem pick_term_measurable {w : ℕ → ℝ≥0∞} (n : ℕ) : Measurable fun u => if pick w u = n then (1:ℝ≥0∞) else 0 :=
  Measurable.ite (measurableSet_eq_fun
    (pick_measurable (X := ℝ) (w := fun _ => w) (fun _ => measurable_const) measurable_id) measurable_const)
    measurable_const measurable_const

theorem proto_one (h : Nice g m) (hj : 0 < m j) : ∫⁻ u, protoDensity g m j u ∂seedLaw = 1 := by
  have h0 : chance g 0 m j ≠ 0 := fun h0 => (chance_zero h).1 h0 hj
  unfold protoDensity
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 h0), lintegral_add_right _ ((pick_term_measurable j).const_mul _),
    lintegral_tsum fun i => ((pick_term_measurable j).const_mul _).aemeasurable, lintegral_const_mul _ (pick_term_measurable j),
    pick_int (rest_total_ne_zero h) (rest_total_ne_top h),
    ENNReal.mul_div_cancel (rest_total_ne_zero h) (rest_total_ne_top h)]
  have e : ∀ i, ∫⁻ u, share g m i * (if pick (chance g i m) u = j then 1 else 0) ∂seedLaw = share g m i * chance g i m j := fun i => by
    rw [lintegral_const_mul _ (pick_term_measurable j), pick_int (by rw [chance_sum h]; simp) (by rw [chance_sum h]; simp),
      chance_sum h, div_one]
  simp_rw [e]
  rw [add_comm]
  change (rest g m j + taken g m j) * _ = 1
  rw [rest_add h, ENNReal.mul_inv_cancel h0 (chance_ne_top h)]

/-- The prototype shows the candidate of every label. -/
theorem proto_pos (h : Nice g m) {u : ℝ} (hp : pick (chance g i m) u = j) : protoDensity g m j u ≠ 0 := by
  refine ENNReal.div_ne_zero.2 ⟨fun h0 => ?_,chance_ne_top h⟩
  have h1 := ENNReal.tsum_eq_zero.1 (add_eq_zero.1 h0).1 i
  rw [ite_eq_left hp, mul_one] at h1
  exact share_ne_zero h h1

/-- Finitely many candidates. -/
theorem proto_list (h : Nice g m) {u : ℝ} (hu : u < 1) : ∃ n, ∀ j, protoDensity g m j u ≠ 0 → j < n := by
  obtain ⟨n,hn⟩ := pick_bounded (q₀ := chance g 0 m) (by rw [chance_sum h]; simp) (bound_ne_top h) hu
  refine ⟨max n (pick (rest g m) u + 1), fun j hj => ?_⟩
  by_contra hh
  rw [not_lt, max_le_iff] at hh
  refine hj ?_
  have h1 : ∀ i, pick (chance g i m) u ≠ j := fun i hi =>
    absurd (hn _ (chance_sum (i := i) h) fun k => chance_le h) (by rw [hi]; omega)
  have h2 : pick (rest g m) u ≠ j := by omega
  simp [protoDensity, h1, h2]

end CriticalFK.P1758
