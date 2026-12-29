import CriticalFK.F09Definitions
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Set
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

noncomputable section
open scoped BigOperators
namespace CriticalFK.F09

variable {E L : Type*} [Fintype E] [Fintype L] {M : Matrix E L ℤ}

abbrev Minor.Free (D : Minor M) := {l // l ∉ Set.range D.col}

instance (D : Minor M) : Fintype D.Free := Fintype.ofFinite _

def Minor.columnsEquiv (D : Minor M) : Fin D.size ⊕ D.Free ≃ L := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective D.col D.col.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range D.col))

theorem Minor.sum_columns (D : Minor M) {A : Type*} [AddCommMonoid A] (f : L → A) :
    ∑ l, f l = (∑ i, f (D.col i)) + ∑ l : D.Free, f l.val := by
  classical
  rw [← Equiv.sum_comp D.columnsEquiv, Fintype.sum_sum_type]
  rfl

theorem Minor.prod_columns (D : Minor M) {A : Type*} [CommMonoid A] (f : L → A) :
    ∏ l, f l = (∏ i, f (D.col i)) * ∏ l : D.Free, f l.val := by
  classical
  rw [← Equiv.prod_comp D.columnsEquiv, Fintype.prod_sum_type]
  rfl

theorem Minor.card_columns (D : Minor M) : D.size + Fintype.card D.Free = Fintype.card L := by
  classical
  simpa using Fintype.card_congr D.columnsEquiv

/-- Observe the selected integer row values and all unselected coordinates. -/
def Minor.observe (D : Minor M) (x : L → ℤ) : Fin D.size ⊕ D.Free → ℤ :=
  Sum.elim (fun i => (M.mulVec x) (D.row i)) (fun l => x l.val)

theorem Minor.observe_injective (D : Minor M) : Function.Injective D.observe := by
  classical
  intro x y h
  have hfree (l : D.Free) : x l.val = y l.val := congr_fun h (Sum.inr l)
  have hsel : (fun i => x (D.col i)) = fun i => y (D.col i) := by
    apply Matrix.mulVec_injective_of_det_ne_zero D.det_ne_zero
    funext i
    have hi := congr_fun h (Sum.inl i)
    change (∑ l, M (D.row i) l * x l) = ∑ l, M (D.row i) l * y l at hi
    rw [D.sum_columns, D.sum_columns] at hi
    have hf : (∑ l : D.Free, M (D.row i) l.val * x l.val) =
        ∑ l : D.Free, M (D.row i) l.val * y l.val := by
      apply Finset.sum_congr rfl
      intro l _
      rw [hfree]
    exact add_right_cancel (hi.trans (congrArg (_ + ·) hf.symm))
  funext l
  by_cases hl : l ∈ Set.range D.col
  · obtain ⟨i, rfl⟩ := hl
    exact congr_fun hsel i
  · exact hfree ⟨l, hl⟩

def intWindow (c r : ℝ) : Finset ℤ := Finset.Icc ⌈c - r⌉ ⌊c + r⌋

theorem mem_intWindow {c r : ℝ} {z : ℤ} (hz : |(z : ℝ) - c| ≤ r) :
    z ∈ intWindow c r := by
  rw [intWindow, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
  rcases abs_le.mp hz with ⟨h₁, h₂⟩
  constructor <;> linarith

theorem card_intWindow (c r : ℝ) (hr : 1 ≤ r) : (intWindow c r).card ≤ 3 * r := by
  have hlo := Int.le_ceil (c - r)
  have hhi := Int.floor_le (c + r)
  have hlo' := Int.ceil_lt_add_one (c - r)
  have hhi' := Int.lt_floor_add_one (c + r)
  have h : ⌈c - r⌉ ≤ ⌊c + r⌋ + 1 := by
    have : (⌈c - r⌉ : ℝ) ≤ (⌊c + r⌋ : ℝ) + 1 := by linarith
    exact_mod_cast this
  have hc := Int.card_Icc_of_le _ _ h
  have hc' : ((intWindow c r).card : ℝ) = (⌊c + r⌋ : ℝ) + 1 - (⌈c - r⌉ : ℝ) := by
    exact_mod_cast hc
  linarith

/-- Exact finite lattice counting. There is no restriction on the size of the
integer matrix entries; only the nonzero determinant is used. -/
theorem slab_card_le (D : Minor M) (w : E → ℝ) (a B : L → ℝ) (shift : E → ℝ)
    (hw : ∀ e, 1 ≤ w e) (ha : ∀ l, 1 ≤ a l) (hB : ∀ l, 1 ≤ B l)
    (S : Finset (L → ℤ)) (hS : ∀ x ∈ S, InSlabs M w a B shift x) :
    (S.card : ℝ) ≤ 3 ^ Fintype.card L *
      (∏ i, w (D.row i)) * ∏ l : D.Free, a l.val * B l.val := by
  classical
  let c : Fin D.size ⊕ D.Free → ℝ := Sum.elim (fun i => shift (D.row i)) (fun _ => 0)
  let r : Fin D.size ⊕ D.Free → ℝ :=
    Sum.elim (fun i => w (D.row i)) (fun l => a l.val * B l.val)
  have hr : ∀ i, 1 ≤ r i := by
    intro i
    cases i with
    | inl i => exact hw _
    | inr l =>
      dsimp [r]
      nlinarith [ha l.val, hB l.val]
  have hc : S.card ≤ (Fintype.piFinset fun i => intWindow (c i) (r i)).card := by
    apply Finset.card_le_card_of_injOn D.observe
    · intro x hx
      change D.observe x ∈ Fintype.piFinset (fun i => intWindow (c i) (r i))
      rw [Fintype.mem_piFinset]
      intro i
      apply mem_intWindow
      cases i with
      | inl i => exact (hS x hx).2 (D.row i)
      | inr l => simpa [Minor.observe, c, r] using (hS x hx).1 l.val
    · exact D.observe_injective.injOn
  calc (S.card : ℝ) ≤ ∏ i, ((intWindow (c i) (r i)).card : ℝ) := by
        exact_mod_cast (hc.trans_eq (Fintype.card_piFinset _))
    _ ≤ ∏ i, 3 * r i := Finset.prod_le_prod₀ (by intros; positivity)
        (fun i _ => card_intWindow _ _ (hr i))
    _ = 3 ^ Fintype.card L * (∏ i, w (D.row i)) *
        ∏ l : D.Free, a l.val * B l.val := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_congr D.columnsEquiv, Fintype.prod_sum_type]
      simp only [r, Sum.elim_inl, Sum.elim_inr]
      ring

#print axioms slab_card_le
end CriticalFK.F09
