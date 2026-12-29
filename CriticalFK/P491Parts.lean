import CriticalFK.P491ChildBlock

/-! The finite family of retained central rings and child pieces. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical
namespace CriticalFK.P491
open S48 ST3

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}

abbrev EarlyPositive (T : TreeSpace Ω) (ω : Ω) (N : ℕ) :=
  {j : PositiveJump T ω // j.val < N}
abbrev EarlyChild (T : TreeSpace Ω) (ω : Ω) (N : ℕ) :=
  {j : PresentJump T ω // j.val < N}
abbrev EarlyPart (T : TreeSpace Ω) (ω : Ω) (N : ℕ) :=
  EarlyPositive T ω N ⊕ EarlyChild T ω N

instance (N : ℕ) : Finite (EarlyPositive T ω N) :=
  Finite.of_injective (fun j => (⟨j.val.val,j.property⟩ : Fin N)) (by
    intro a b h
    exact Subtype.ext (Subtype.ext (congrArg Fin.val h)))
instance (N : ℕ) : Finite (EarlyChild T ω N) :=
  Finite.of_injective (fun j => (⟨j.val.val,j.property⟩ : Fin N)) (by
    intro a b h
    exact Subtype.ext (Subtype.ext (congrArg Fin.val h)))

def partTargets (hL : Level T ω L) {N : ℕ} :
    EarlyPart T ω N → Set (Occurrence (T.disk ω).2)
  | .inl j => {limitLoops hL (.inl j.val)}
  | .inr j => childTargets hL j.val

lemma partTargets_disjoint (hL : Level T ω L) {N : ℕ} (i j : EarlyPart T ω N)
    (h : i ≠ j) : Disjoint (partTargets hL i) (partTargets hL j) := by
  apply disjoint_left.mpr
  intro b hi hj
  cases i with
  | inl i =>
    change b = limitLoops hL (.inl i.val) at hi
    subst b
    cases j with
    | inl j =>
      have he := Sum.inl.inj ((limitLoops hL).injective hj)
      exact h (congrArg Sum.inl (Subtype.ext he))
    | inr j =>
      obtain ⟨q,hq⟩ := hj
      have he := (limitLoops hL).injective hq
      cases he
  | inr i =>
    obtain ⟨q,rfl⟩ := hi
    cases j with
    | inl j =>
      have he := (limitLoops hL).injective hj
      cases he
    | inr j =>
      obtain ⟨r,hr⟩ := hj
      have he := (Sigma.mk.inj (Sum.inr.inj ((limitLoops hL).injective hr))).1
      exact h (congrArg Sum.inr (Subtype.ext he.symm))

lemma target_outside_parts (hL : Level T ω L) {N : ℕ} {ε : ℝ}
    (htail : ∀ i : LevelLoopIndex T ω, N ≤ loopJump i →
      (occurrenceLoop (limitLoops hL i)).diameter < ε)
    (b : Occurrence (T.disk ω).2) (hb : ¬ ∃ i : EarlyPart T ω N, b ∈ partTargets hL i) :
    (occurrenceLoop b).diameter < ε := by
  obtain ⟨i,rfl⟩ := (limitLoops hL).surjective b
  apply htail i
  by_contra hn
  have hi : loopJump i < N := by omega
  cases i with
  | inl j => exact hb ⟨.inl ⟨j,hi⟩,rfl⟩
  | inr p => exact hb ⟨.inr ⟨p.1,hi⟩,p.2,rfl⟩

end CriticalFK.P491
