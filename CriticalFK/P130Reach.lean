import CriticalFK.P130Chain
import CriticalFK.P130Length

/-! P130: from a central circuit far away to a label, at a cost governed by the one-sided tail of the label. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P130
open CriticalFK.S06 CriticalFK.P120

/-- The four majorants of one slab. -/
def slabSum (γ θ : ℝ) (Δ : ℂ → ℂ → ℝ≥0∞) (M : Measure ℂ) (k : ℤ) : ℝ≥0∞ :=
  ∑ u : Bool, ∑ r : Bool, slabMajorant γ θ (slabD Δ k u r) (slabM M k u r)

theorem le_slabSum (γ θ : ℝ) (Δ : ℂ → ℂ → ℝ≥0∞) (M : Measure ℂ) (k : ℤ) (u r : Bool) :
    slabMajorant γ θ (slabD Δ k u r) (slabM M k u r) ≤ slabSum γ θ Δ M k :=
  (Finset.single_le_sum (f := fun r => slabMajorant γ θ (slabD Δ k u r) (slabM M k u r)) (fun _ _ => zero_le)
    (Finset.mem_univ r)).trans
    (Finset.single_le_sum (f := fun u => ∑ r : Bool, slabMajorant γ θ (slabD Δ k u r) (slabM M k u r))
      (fun _ _ => zero_le) (Finset.mem_univ u))

/-- The slabs in the direction of the chosen end. -/
def go (r : Bool) (k : ℤ) (m : ℕ) : ℤ := if r then k + m else k - m

theorem go_succ (r : Bool) (k : ℤ) (m : ℕ) : go r k (m + 1) = next r (go r k m) := by
  cases r <;> simp [go, next] <;> ring

theorem go_zero (r : Bool) (k : ℤ) : go r k 0 = k := by cases r <;> simp [go]

theorem go_inj (r : Bool) (k : ℤ) : Function.Injective (go r k) := by
  intro m n h
  cases r <;> simp [go] at h <;> exact h

variable {Δ : ℂ → ℂ → ℝ≥0∞} {M : Measure ℂ} {γ θ : ℝ}

theorem slabM_pos (hM : GoodLen M) (k : ℤ) (u r : Bool) {a b : ℝ} (hab : a < b) : 0 < slabM M k u r (Ioo a b) := by
  rw [slabM_apply _ _ _ _ measurableSet_Ioo]
  cases r
  · refine (hM.2 u (k - b) (k - a) (by linarith)).trans_le (measure_mono ?_)
    rintro z ⟨h1, h2, h3⟩
    exact ⟨h1, by constructor <;> simp <;> linarith⟩
  · refine (hM.2 u (k + a) (k + b) (by linarith)).trans_le (measure_mono ?_)
    rintro z ⟨h1, h2, h3⟩
    exact ⟨h1, by constructor <;> simp <;> linarith⟩

theorem slabM_fin (hM : GoodLen M) (k : ℤ) (u r : Bool) {A : Set ℝ} (hA : MeasurableSet A) : slabM M k u r A ≠ ⊤ := by
  rw [slabM_apply _ _ _ _ hA]
  exact ((measure_mono (subset_univ _)).trans_lt hM.1).ne

theorem tail_le (M : Measure ℂ) (u r : Bool) (x : ℝ) : tail M u r x ≤ M univ := measure_mono (subset_univ _)

theorem slabM_tail (k : ℤ) (u r : Bool) {a b x : ℝ} (h : if r then x ≤ k + a else k - a ≤ x) :
    slabM M k u r (Ioo a b) ≤ tail M u r x := by
  rw [slabM_apply _ _ _ _ measurableSet_Ioo]
  refine measure_mono ?_
  rintro w ⟨h1, h2, h3⟩
  refine ⟨h1, ?_⟩
  cases r
  · simp at h h2 ⊢; linarith
  · simp at h h2 ⊢; linarith

/-- The coarse cost against the tail. -/
theorem coarse_tail (hα : 0 ≤ alpha γ θ) (hM : GoodLen M) (k : ℤ) (u r : Bool) {x : ℝ}
    (h : if r then x ≤ k + 1 else k - 1 ≤ x) :
    coarseCost (slabD Δ k u r) ≤ slabSum γ θ Δ M k * tail M u r x ^ alpha γ θ := by
  refine (coarse_le hα _ (slabM_pos hM k u r one_lt_two).ne' (slabM_fin hM k u r measurableSet_Ioo)).trans ?_
  exact mul_le_mul' (le_slabSum _ _ _ _ _ _ _) (ENNReal.rpow_le_rpow (slabM_tail k u r h) hα)

theorem coarse_all (hα : 0 ≤ alpha γ θ) (hM : GoodLen M) (k : ℤ) (u r : Bool) :
    coarseCost (slabD Δ k u r) ≤ slabSum γ θ Δ M k * M univ ^ alpha γ θ := by
  refine (coarse_tail (γ := γ) (θ := θ) hα hM k u r (x := if r then k + 1 else k - 1) (by cases r <;> simp)).trans ?_
  exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (tail_le _ _ _ _) hα)

theorem wind_le (Δ : ℂ → ℂ → ℝ≥0∞) (k : ℤ) (u r : Bool) : wind Δ k u r ≤ coarseCost (slabD Δ k u r) :=
  le_self_add.trans (wind_step_le k u r)

theorem hubStep_le (Δ : ℂ → ℂ → ℝ≥0∞) (k : ℤ) (u r : Bool) : hubStep Δ k u r ≤ coarseCost (slabD Δ k u r) :=
  le_add_self.trans (wind_step_le k u r)

/-- The chain of circuits. -/
theorem chain (hα : 0 ≤ alpha γ θ) (hΔ : SemiMetric Str Δ) (hM : GoodLen M) {u r : Bool} {δ : ℝ≥0∞} (hδ : δ ≠ 0)
    (c : ∀ j, Circ Δ (mid j u) (1 / 4) (wind Δ j u r + δ)) {k : ℤ} {x : ℝ}
    (hx : if r then x ≤ k + 1 else k - 1 ≤ x) (hfin : ∀ j, coarseCost (slabD Δ j u r) ≠ ⊤) (m : ℕ) :
    Δ ((c k).path.1 0) ((c (go r k m)).path.1 0) ≤
      (∑ i ∈ Finset.range m, (slabSum γ θ Δ M (go r k i) + slabSum γ θ Δ M (go r k (i + 1)))) *
        tail M u r x ^ alpha γ θ + ((3 * m : ℕ) : ℝ≥0∞) * δ := by
  have hbey : ∀ i : ℕ, if r then x ≤ (go r k i : ℤ) + 1 else (go r k i : ℤ) - 1 ≤ x := by
    intro i
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    cases r <;> simp [go] at hx ⊢ <;> linarith
  have hin : ∀ j, (c j).path.1 0 ∈ Str := fun j => ann_mid_strip j u ((c j).path.2 0 (by simp))
  induction m with
  | zero => rw [go_zero, hΔ.1 _ (hin k)]; exact zero_le
  | succ m ih =>
    refine (hΔ.2.2 _ (hin k) _ (hin (go r k m)) _ (hin _)).trans ?_
    set j := go r k m
    have e : go r k (m + 1) = next r j := go_succ r k m
    have h1 : Δ ((c j).path.1 0) ((c (go r k (m + 1))).path.1 0) ≤
        (slabSum γ θ Δ M j + slabSum γ θ Δ M (go r k (m + 1))) * tail M u r x ^ alpha γ θ + 3 * δ := by
      have h2 := coarse_tail (Δ := Δ) hα hM j u r (hbey m)
      have h3 := (wind_le Δ (go r k (m + 1)) u r).trans (coarse_tail (Δ := Δ) hα hM _ u r (hbey (m + 1)))
      have h4 := (wind_step_le (Δ := Δ) j u r).trans h2
      rw [e] at h3 ⊢
      refine (step hΔ (c j) (c (next r j)) (ne_top_of_le_ne_top (hfin j) (hubStep_le Δ j u r)) hδ).trans ?_
      calc _ = (wind Δ j u r + hubStep Δ j u r) + wind Δ (next r j) u r + 3 * δ := by ring
        _ ≤ _ := by rw [add_mul]; exact add_le_add (add_le_add h4 h3) le_rfl
    refine (add_le_add ih h1).trans (le_of_eq ?_)
    rw [Finset.sum_range_succ]
    push_cast; ring

/-- From the circuit at distance `m` to a point near the label. -/
theorem reach (hα : 0 ≤ alpha γ θ) (hΔ : SemiMetric Str Δ) (hM : GoodLen M) {u r : Bool} {δ : ℝ≥0∞} (hδ : δ ≠ 0)
    (c : ∀ j, Circ Δ (mid j u) (1 / 4) (wind Δ j u r + δ)) (hS : ∑' j, slabSum γ θ Δ M j ≠ ⊤)
    {z : ℂ} (hz : z.im = side u) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ Str, dist y z < ε ∧ Δ ((c (go r (round z.re) m)).path.1 0) y ≤
      4 * (∑' j, slabSum γ θ Δ M j) * tail M u r z.re ^ alpha γ θ + ((3 * m + 1 : ℕ) : ℝ≥0∞) * δ + ENNReal.ofReal ε := by
  set k := round z.re with hk
  set S := ∑' j, slabSum γ θ Δ M j with hS'
  set T := tail M u r z.re ^ alpha γ θ with hT
  have hr := abs_le.1 (abs_sub_round z.re)
  rw [← hk] at hr
  have hle : ∀ j, slabSum γ θ Δ M j ≤ S := fun j => ENNReal.le_tsum j
  have hfin : ∀ j, coarseCost (slabD Δ j u r) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ne_top_of_le_ne_top hS (hle j)) (ENNReal.rpow_ne_top_of_nonneg hα hM.1.ne))
      (coarse_all hα hM j u r)
  have hx : if r then z.re ≤ (k : ℝ) + 1 else (k : ℝ) - 1 ≤ z.re := by
    cases r <;> simp <;> linarith [hr.1, hr.2]
  set x : ℝ := if r then z.re - k else k - z.re with hxd
  have hxI : x ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
    cases r <;> simp only [hxd, if_true, Bool.false_eq_true, if_false] <;> constructor <;> linarith [hr.1, hr.2]
  have ho : orient k u r x = z := by
    apply Complex.ext
    · rw [orient_re]; cases r <;> simp [hxd]
    · rw [orient_im, hz]; cases u <;> simp [side]
  obtain ⟨y, hy, hyz, hle'⟩ := net hα hΔ hM.1 (fun a b h => slabM_pos hM k u r h)
    (((le_slabSum γ θ Δ M k u r).trans (hle k)).trans_lt hS.lt_top) (c k) hxI hε
  rw [ho] at hyz
  refine ⟨y, hy, hyz, ?_⟩
  have hin : ∀ j, (c j).path.1 0 ∈ Str := fun j => ann_mid_strip j u ((c j).path.2 0 (by simp))
  refine (hΔ.2.2 _ (hin _) _ (hin k) _ hy).trans ?_
  rw [hΔ.2.1 _ (hin _) _ (hin k)]
  have h1 := chain (γ := γ) (θ := θ) hα hΔ hM hδ c hx hfin m
  have h2 : ∑ i ∈ Finset.range m, (slabSum γ θ Δ M (go r k i) + slabSum γ θ Δ M (go r k (i + 1))) ≤ 2 * S := by
    rw [Finset.sum_add_distrib, two_mul]
    refine add_le_add ?_ ?_
    · exact (ENNReal.sum_le_tsum _).trans (ENNReal.tsum_comp_le_tsum_of_injective (go_inj r k) _)
    · exact (ENNReal.sum_le_tsum _).trans
        (ENNReal.tsum_comp_le_tsum_of_injective ((go_inj r k).comp Nat.succ_injective) _)
  have h3 : wind Δ k u r ≤ S * T := (wind_le Δ k u r).trans ((coarse_tail hα hM k u r hx).trans (mul_le_mul' (hle k) le_rfl))
  have h4 : slabMajorant γ θ (slabD Δ k u r) (slabM M k u r) * slabM M k u r (Ioo x 3) ^ alpha γ θ ≤ S * T := by
    refine mul_le_mul' ((le_slabSum γ θ Δ M k u r).trans (hle k)) (ENNReal.rpow_le_rpow (slabM_tail k u r ?_) hα)
    cases r <;> simp [hxd]
  calc _ ≤ (2 * S * T + ((3 * m : ℕ) : ℝ≥0∞) * δ) + (S * T + δ + S * T + ENNReal.ofReal ε) :=
        add_le_add (h1.trans (add_le_add (mul_le_mul' h2 le_rfl) le_rfl))
          (hle'.trans (add_le_add (add_le_add (add_le_add h3 le_rfl) h4) le_rfl))
    _ = _ := by push_cast; ring

end CriticalFK.P130
