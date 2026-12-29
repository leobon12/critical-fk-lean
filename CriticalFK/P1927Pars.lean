import CriticalFK.P1927Named
import CriticalFK.P1492Fwd

/-! P1927: the relations of the steps of two common blocks, with names (`pars_of`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1927
open I01 S03 ST1 P490 P506 P1487 P1492 P1488

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}
  {W W' : ℕ} {S C : ℕ → EmbeddedDisk M} {g : ℕ → F14.Step} {h f : ℕ → ℤ}
  {S' C' : ℕ → EmbeddedDisk M'} {g' : ℕ → F14.Step} {h' f' : ℕ → ℤ}

theorem pars_of (w : Walk M W S C g h f) (w' : Walk M' W' S' C' g' h' f') {a a' n₁ c n₂ : ℕ} {l l' r r' : ℤ}
    (len : a + n₁ + c + n₂ ≤ W) (len' : a' + n₁ + c + n₂ ≤ W') (sep : r ≤ l) (sep' : r' ≤ l')
    (lab₁ : ∀ i ≤ n₁, h' (a'+i) - l' = h (a+i) - l ∧ f' (a'+i) - r' = f (a+i) - r ∧ l ≤ h (a+i) ∧ f (a+i) ≤ r)
    (lab₂ : ∀ i ≤ n₂, h' (a'+n₁+c+i) - l' = h (a+n₁+c+i) - l ∧ f' (a'+n₁+c+i) - r' = f (a+n₁+c+i) - r ∧
      l ≤ h (a+n₁+c+i) ∧ f (a+n₁+c+i) ≤ r)
    (steps : ∀ x x', Ret a a' n₁ c n₂ x x' → g' x' = g x ∧ (C x).filling = (C' x').filling) (blue : (S 0).blue = (S' 0).blue) :
    ∃ R, Pars S h f S' a a' n₁ c n₂ l r R ∧ ∀ x x', Ret a a' n₁ c n₂ x x' → ∀ t t', R x (.inl t) (.inl t') ↔
      StepRel (S x) (C x) (S' x') (C' x') (g x) t t' := by
  have key : ∀ x x', Ret a a' n₁ c n₂ x x' → ∃ R, Par (S x) (S (x+1)) (S' x') (S' (x'+1)) (h x - l).toNat (r - f x).toNat
      (h (x+1) - l).toNat (r - f (x+1)).toNat R ∧ ∀ t t', R (.inl t) (.inl t') ↔ StepRel (S x) (C x) (S' x') (C' x') (g x) t t' := by
    intro x x' hx
    obtain ⟨e1, e2⟩ := steps x x' hx
    obtain ⟨hW, hW', b, b1⟩ : x < W ∧ x' < W' ∧ (h' x' - l' = h x - l ∧ f' x' - r' = f x - r ∧ l ≤ h x ∧ f x ≤ r) ∧ l ≤ h (x+1) ∧ f (x+1) ≤ r := by
      rcases hx with ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
      · exact ⟨by omega, by omega, lab₁ i hi.le, (lab₁ (i+1) hi).2.2⟩
      · exact ⟨by omega, by omega, lab₂ i hi.le, (lab₂ (i+1) hi).2.2⟩
    have p := w.per x hW.le
    have p' := w'.per x' hW'.le
    have q1 := w.hs x hW
    have q2 := w.fs x hW
    have s' := w'.step x' hW'
    rw [e1] at s'
    unfold lft at q1
    refine step_named (w.geo x hW.le) (w'.geo x' hW'.le) (w.step x hW) s' e2 ?_ (by omega) (by omega) ?_ ?_
    · rw [w.blues x hW.le, w'.blues x' hW'.le, blue]
    · generalize (if (g x).side = .left then (g x).increment else 0) = z at *
      omega
    · generalize (if (g x).side = .right then (g x).increment else 0) = z at *
      omega
  have sh : ∀ {x x'}, Ret a a' n₁ c n₂ x x' → x' = x - a + a' := fun hx => by
    rcases hx with ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ <;> omega
  refine ⟨fun x => if hx : Ret a a' n₁ c n₂ x (x - a + a') then (key x _ hx).choose else fun _ _ => False, fun x x' hx => ?_, fun x x' hx => ?_⟩
  · obtain rfl := sh hx
    dsimp only
    rw [dite_eq_left hx]; exact (key x _ hx).choose_spec.1
  · obtain rfl := sh hx
    dsimp only
    rw [dite_eq_left hx]; exact (key x _ hx).choose_spec.2

end CriticalFK.P1927
