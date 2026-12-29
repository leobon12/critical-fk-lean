import CriticalFK.P469ScaleNest

/-! Homogeneity of the abstract trees of lengths. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S42

def scaleRow (a : ℝ) (r : LChain) : LChain :=
  fun k => (r k).map fun p => (a * p.1, (a * p.2.1, a * p.2.2))

theorem scaleRow_some (a : ℝ) (r : LChain) (k : ℕ) :
    (scaleRow a r k).isSome = (r k).isSome := by simp [scaleRow]

theorem scaleRow_lab (a : ℝ) (r : LChain) (k : ℕ) :
    lab (scaleRow a r) k = a * lab r k := by
  cases h : r k <;> simp [scaleRow, lab, h]

theorem scaleRow_outer {a : ℝ} (ha : 0 ≤ a) (r : LChain) :
    outer (scaleRow a r) = ENNReal.ofReal a * outer r := by
  unfold outer
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  cases h : r k <;> simp [scaleRow, h, ENNReal.ofReal_mul ha]

theorem scaleRow_trunk {a : ℝ} (ha : 0 ≤ a) (r : LChain) :
    trunk (scaleRow a r) = ENNReal.ofReal a * trunk r := by
  unfold trunk
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  cases h : r k <;> simp [scaleRow, h, ENNReal.ofReal_mul ha]

theorem scaleRow_before {a : ℝ} (ha : 0 < a) (r : LChain) (k : ℕ) :
    (fun j => if lab (scaleRow a r) j < lab (scaleRow a r) k
      then scaleRow a r j else none) =
      scaleRow a (fun j => if lab r j < lab r k then r j else none) := by
  funext j
  simp only [scaleRow_lab, mul_lt_mul_iff_right₀ ha]
  by_cases hj : lab r j < lab r k <;> simp [scaleRow, hj]

theorem scaleRow_outerBefore {a : ℝ} (ha : 0 < a) (r : LChain) (k : ℕ) :
    outerBefore (scaleRow a r) k = a * outerBefore r k := by
  rw [outerBefore, scaleRow_before ha, scaleRow_outer ha.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le]
  rfl

theorem scaleRow_trunkBefore {a : ℝ} (ha : 0 < a) (r : LChain) (k : ℕ) :
    trunkBefore (scaleRow a r) k = a * trunkBefore r k := by
  rw [trunkBefore, scaleRow_before ha, scaleRow_trunk ha.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le]
  rfl

theorem scaleNest_row (a : ℝ) (N : Nest) (σ : List ℕ) :
    (scaleNest a N).row σ = scaleRow a (N.row σ) := rfl

theorem scaleNest_start {a : ℝ} (ha : 0 < a) (N : Nest) (σ : List ℕ) :
    (scaleNest a N).start σ = a * N.start σ := by
  induction σ with
  | nil => simp [Nest.start]
  | cons k σ ih =>
    rw [Nest.start, Nest.start, scaleNest_row, scaleRow_trunkBefore ha, ih, mul_add]

theorem scaleNest_base {a : ℝ} (ha : 0 < a) (N : Nest) (σ : List ℕ) :
    (scaleNest a N).base σ = a * N.base σ := by
  induction σ with
  | nil => simp [Nest.base]
  | cons k σ ih =>
    simp only [Nest.base, scaleNest_row, scaleRow_outer ha.le,
      scaleRow_outerBefore ha, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le, ih]
    by_cases he : Even σ.length
    · simp only [ite_eq_left he]; ring
    · simp only [ite_eq_right he]
      cases hp : N (k :: σ) <;> simp [scaleNest, hp] <;> ring

theorem fills_scaleNest {a : ℝ} (ha : 0 < a) {N : Nest} (hN : Fills N) :
    Fills (scaleNest a N) := by
  constructor
  · intro σ k hσ
    have hσ' : N σ = none := by simpa only [scaleNest, Option.map_eq_none_iff] using hσ
    simp [scaleNest, hN.closed σ k hσ']
  · intro σ p hp
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact ⟨mul_pos ha (hN.pos σ q hq).1, mul_pos ha (hN.pos σ q hq).2⟩
  · intro σ p hp
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
    rw [scaleNest_row, scaleRow_trunk ha.le, hN.trunk σ q hq,
      ENNReal.ofReal_mul ha.le]
  · intro σ p hp
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
    rw [scaleNest_row, scaleRow_outer ha.le]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hN.outer σ q hq)
  · intro σ j k hj hk he
    have hj' : (N (j :: σ)).isSome := by simpa only [scaleNest, Option.isSome_map] using hj
    have hk' : (N (k :: σ)).isSome := by simpa only [scaleNest, Option.isSome_map] using hk
    rw [scaleNest_row, scaleRow_lab, scaleRow_lab] at he
    exact hN.labels σ j k hj' hk' (mul_left_cancel₀ ha.ne' he)

theorem shrinks_scaleNest {a : ℝ} (ha : 0 < a) {N : Nest} (hN : Shrinks N) :
    Shrinks (scaleNest a N) := by
  intro ε hε
  obtain ⟨n, hn⟩ := hN (ε / a) (div_pos hε ha)
  refine ⟨n, fun σ hσ p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
  have h := hn σ hσ q hq
  constructor
  · simpa only [mul_comm] using (lt_div_iff₀ ha).1 h.1
  · simpa only [mul_comm] using (lt_div_iff₀ ha).1 h.2

/-- The endpoint identities transform with space and trunk-length time. -/
theorem traces_scaleNest {a : ℝ} (ha : 0 < a) {N : Nest} {x y : ℝ → ℝ}
    (hN : Traces N x) (hy : ∀ t, y (a * t) = a * x t)
    (hl : ∀ t, Function.leftLim y (a * t) = a * Function.leftLim x t) :
    Traces (scaleNest a N) y := by
  intro k σ u l t hp
  obtain ⟨⟨u', l', t'⟩, hq, he⟩ := Option.map_eq_some_iff.1 hp
  have hu := congrArg Prod.fst he
  have hl' := congrArg (fun p : ℝ × (ℝ × ℝ) => p.2.1) he
  have ht := congrArg (fun p : ℝ × (ℝ × ℝ) => p.2.2) he
  dsimp only at hu hl' ht
  subst u l t
  have h := hN k σ u' l' t' hq
  dsimp only at h ⊢
  simp only [scaleNest_start ha, scaleNest_base ha, scaleNest_row,
    scaleRow_outer ha.le, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le,
    ← mul_add, hy, hl]
  by_cases he : Even σ.length
  · rw [ite_eq_left he] at h ⊢
    rw [h.1, h.2.1, h.2.2]
    constructor
    · rfl
    · constructor <;> ring
  · rw [ite_eq_right he] at h ⊢
    rw [h.1, h.2.1, h.2.2]
    constructor
    · ring
    · constructor
      · ring
      · rfl

end CriticalFK.P469

#print axioms CriticalFK.P469.fills_scaleNest
#print axioms CriticalFK.P469.traces_scaleNest
