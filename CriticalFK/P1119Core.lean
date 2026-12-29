import Mathlib.Data.Set.Lattice.Order
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! The case list of LOC' for two families of sets with real labels. A maximal
common cell inside `C` is `C`; `Q` is a larger cell of the first family. -/
set_option autoImplicit false
open Set
namespace CriticalFK.P1119

/-- `Y` is the parent of `V` in the family `F`. -/
structure Parent {X : Type*} (F : Set X → Prop) (V Y : Set X) : Prop where
  cell : F Y
  lt : V ⊂ Y
  min : ∀ Z, F Z → V ⊂ Z → ¬ Z ⊂ Y

theorem core {X : Type*} {F G : Set X → Prop} {q w : Set X → ℝ} {g : ℝ} (hg : 0 < g)
    {C Q V : Set X}
    (parF : ∀ A B, F A → F B → A ⊂ B →
      ∃ Y, Parent F A Y ∧ Y ⊆ B ∧ (q Y = q A + g ∨ q Y = q A - g))
    (parG : ∀ A, G A → A ⊆ C → ∃ Y, Parent G A Y ∧ (w Y = w A + g ∨ w Y = w A - g))
    (lam : ∀ A B, F A → F B → (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A)
    (starF : ∀ A B, F A → G B → A ⊆ B → g ≤ |q A - w B| → ∃ Z, G Z ∧ A ⊆ Z ∧ Z ⊂ B)
    (starG : ∀ A B, G A → F B → A ⊆ B → g ≤ |q B - w A| → ∃ Z, F Z ∧ A ⊆ Z ∧ Z ⊂ B)
    (nc : ∀ A B, F A → G B → A ⊆ Q → (A ∩ B).Nonempty → g ≤ |q A - w B| → A ⊆ B ∨ B ⊆ A)
    (hC : F C) (hQ : F Q) (hCQ : C ⊂ Q) (hVF : F V) (hVG : G V) (hVC : V ⊆ C)
    (hne : V.Nonempty) (heq : q V = w V)
    (hmax : ∀ Z, F Z → G Z → V ⊆ Z → Z ⊆ C → Z = V) : V = C := by
  by_contra hVne
  obtain ⟨Y, hY, hYC, hy⟩ := parF V C hVF hC (hVC.ssubset_of_ne hVne)
  obtain ⟨P, hP, hp⟩ := parG V hVG hVC
  obtain ⟨R', hR', hRQ, hr'⟩ := parF Y Q hY.cell hQ (hYC.trans_ssubset hCQ)
  have hYQ : Y ⊆ Q := hYC.trans hCQ.subset
  have hYP : Y ≠ P := fun e => hY.lt.ne (hmax Y hY.cell (e ▸ hP.cell) hY.lt.subset hYC).symm
  have meet : ∀ A B : Set X, V ⊆ A → V ⊆ B → (A ∩ B).Nonempty := fun A B h1 h2 =>
    hne.mono (subset_inter h1 h2)
  have gap1 : q Y ≠ w P → g ≤ |q Y - w P| := by
    intro h
    rcases hy with hy | hy <;> rcases hp with hp | hp
    · exact (h (by linarith)).elim
    · rw [show q Y - w P = 2 * g by linarith, abs_of_pos (by linarith)]; linarith
    · rw [show q Y - w P = -(2 * g) by linarith, abs_neg, abs_of_pos (by linarith)]; linarith
    · exact (h (by linarith)).elim
  have gap2 : q Y = w P → g ≤ |q R' - w P| := by
    intro h
    rcases hr' with hr | hr
    · rw [show q R' - w P = g by linarith, abs_of_pos hg]
    · rw [show q R' - w P = -g by linarith, abs_neg, abs_of_pos hg]
  by_cases h1 : P ⊆ Y
  · -- the second parent lies in the first one
    have he : q Y = w P := by
      by_contra h
      obtain ⟨Z, hZ, hPZ, hZY⟩ := starG P Y hP.cell hY.cell h1 (gap1 h)
      exact hY.min Z hZ (hP.lt.trans_subset hPZ) hZY
    obtain ⟨R, hR, hr⟩ := parG P hP.cell (h1.trans hYC)
    have hgap : g ≤ |q Y - w R| := by
      rcases hr with hr | hr
      · rw [show q Y - w R = -g by linarith, abs_neg, abs_of_pos hg]
      · rw [show q Y - w R = g by linarith, abs_of_pos hg]
    rcases nc Y R hY.cell hR.cell hYQ (meet _ _ hY.lt.subset (hP.lt.trans hR.lt).subset) hgap
      with h | h
    · obtain ⟨Z, hZ, hYZ, hZR⟩ := starF Y R hY.cell hR.cell h hgap
      exact hR.min Z hZ ((h1.ssubset_of_ne hYP.symm).trans_subset hYZ) hZR
    · obtain ⟨Z, hZ, hRZ, hZY⟩ := starG R Y hR.cell hY.cell h hgap
      exact hY.min Z hZ ((hP.lt.trans hR.lt).trans_subset hRZ) hZY
  by_cases h2 : Y ⊆ P
  · -- the first parent lies in the second one
    have he : q Y = w P := by
      by_contra h
      obtain ⟨Z, hZ, hYZ, hZP⟩ := starF Y P hY.cell hP.cell h2 (gap1 h)
      exact hP.min Z hZ (hY.lt.trans_subset hYZ) hZP
    rcases nc R' P hR'.cell hP.cell hRQ (meet _ _ (hY.lt.trans hR'.lt).subset hP.lt.subset)
      (gap2 he) with h | h
    · obtain ⟨Z, hZ, hRZ, hZP⟩ := starF R' P hR'.cell hP.cell h (gap2 he)
      exact hP.min Z hZ ((hY.lt.trans hR'.lt).trans_subset hRZ) hZP
    · obtain ⟨Z, hZ, hPZ, hZR⟩ := starG P R' hP.cell hR'.cell h (gap2 he)
      exact hR'.min Z hZ ((h2.ssubset_of_ne hYP).trans_subset hPZ) hZR
  · -- the parents cross
    have he : q Y = w P := by
      by_contra h
      rcases nc Y P hY.cell hP.cell hYQ (meet _ _ hY.lt.subset hP.lt.subset) (gap1 h) with h | h
      · exact h2 h
      · exact h1 h
    rcases nc R' P hR'.cell hP.cell hRQ (meet _ _ (hY.lt.trans hR'.lt).subset hP.lt.subset)
      (gap2 he) with h | h
    · exact h2 (hR'.lt.subset.trans h)
    · obtain ⟨Z, hZ, hPZ, hZR⟩ := starG P R' hP.cell hR'.cell h (gap2 he)
      rcases lam Z Y hZ hY.cell (meet _ _ (hP.lt.subset.trans hPZ) hY.lt.subset) with h | h
      · exact h1 (hPZ.trans h)
      · exact hR'.min Z hZ (h.ssubset_of_ne fun e => h1 (e ▸ hPZ)) hZR

end CriticalFK.P1119
