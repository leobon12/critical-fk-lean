import Mathlib.Data.List.Dedup
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-! P1801: two lists of numbered objects with values. If every object of the second one has a partner in the first one, equal values pass over, the
order of partners with different values agrees, equal values form intervals in the first list and both have the same number of values, then
the values without repetitions correspond, place by place (`match_values`). -/
open scoped Classical
namespace CriticalFK.P1801

variable {α β : Type*}

/-- Two values in `dedup` stand in the order of their last occurrences. -/
theorem dedup_order (f : α → ℤ) {R : α → α → Prop} : ∀ {L : List α}, L.Pairwise R →
    ((L.map f).dedup).Pairwise fun u v => ∃ y ∈ L, ∃ w ∈ L, f y = u ∧ f w = v ∧ R y w
  | [], _ => by simp
  | a :: L, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    have ih := (dedup_order f h2).imp (S := fun u v => ∃ y ∈ a :: L, ∃ w ∈ a :: L, f y = u ∧ f w = v ∧ R y w)
      fun {u v} ⟨y, hy, w, hw, h⟩ => ⟨y, List.mem_cons_of_mem _ hy, w, List.mem_cons_of_mem _ hw, h⟩
    by_cases hm : f a ∈ L.map f
    · rw [List.map_cons, List.dedup_cons_of_mem hm]; exact ih
    · rw [List.map_cons, List.dedup_cons_of_notMem hm, List.pairwise_cons]
      refine ⟨fun v hv => ?_, ih⟩
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hv)
      exact ⟨a, List.mem_cons_self, w, List.mem_cons_of_mem _ hw, rfl, rfl, h1 w hw⟩

theorem match_values {L0 : List α} {L : List β} {f0 : α → ℤ} {f : β → ℤ} {p0 : α → ℕ} {p : β → ℕ} {R : α → β → Prop}
    (s0 : L0.Pairwise fun y w => p0 y < p0 w) (s : L.Pairwise fun y w => p y < p w)
    (h1 : ∀ y ∈ L, ∃ y0 ∈ L0, R y0 y)
    (h2 : ∀ y0 ∈ L0, ∀ w0 ∈ L0, ∀ y ∈ L, ∀ w ∈ L, R y0 y → R w0 w → f0 y0 = f0 w0 → f y = f w)
    (h3 : ((L0.map f0).dedup).length = ((L.map f).dedup).length)
    (h4 : ∀ y0 ∈ L0, ∀ w0 ∈ L0, ∀ y ∈ L, ∀ w ∈ L, R y0 y → R w0 w → f0 y0 ≠ f0 w0 → p y < p w → p0 y0 < p0 w0)
    (h5 : ∀ y ∈ L0, ∀ w ∈ L0, ∀ u ∈ L0, f0 y = f0 w → p0 y ≤ p0 u → p0 u ≤ p0 w → f0 u = f0 y)
    {r : ℕ} {y0 : α} {y : β} (hy0 : y0 ∈ L0) (hy : y ∈ L) (hR : R y0 y) :
    ((L0.map f0).dedup)[r]? = some (f0 y0) ↔ ((L.map f).dedup)[r]? = some (f y) := by
  set D0 := (L0.map f0).dedup with hD0
  set D := (L.map f).dedup with hD
  have n0 : D0.Nodup := List.nodup_dedup _
  have n : D.Nodup := List.nodup_dedup _
  have m0 : ∀ u, u ∈ D0 ↔ ∃ y ∈ L0, f0 y = u := fun u => by simp [hD0]
  have m : ∀ u, u ∈ D ↔ ∃ y ∈ L, f y = u := fun u => by simp [hD]
  -- partners
  have : Nonempty α := ⟨y0⟩
  choose! φ g1 g2 using h1
  let ψ : ℤ → ℤ := fun u => if h : ∃ y ∈ L, f y = u then f0 (φ h.choose) else 0
  have ψ_eq : ∀ u ∈ D, ∃ y ∈ L, f y = u ∧ ψ u = f0 (φ y) := by
    intro u hu
    have h := (m u).1 hu
    exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2, dite_eq_left h⟩
  have ψ_mem : ∀ u ∈ D, ψ u ∈ D0 := by
    intro u hu
    obtain ⟨y, a, -, e⟩ := ψ_eq u hu
    exact (m0 _).2 ⟨φ y, g1 y a, e.symm⟩
  have ψ_inj : ∀ u ∈ D, ∀ v ∈ D, ψ u = ψ v → u = v := by
    intro u hu v hv e
    obtain ⟨y, a, rfl, e1⟩ := ψ_eq u hu
    obtain ⟨w, b, rfl, e2⟩ := ψ_eq v hv
    exact h2 _ (g1 y a) _ (g1 w b) _ a _ b (g2 y a) (g2 w b) (by rw [← e1, ← e2, e])
  have nm : (D.map ψ).Nodup := n.map_on ψ_inj
  have sub : D.map ψ ⊆ D0 := fun t ht => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht; exact ψ_mem u hu
  have perm : (D.map ψ).Perm D0 := (nm.subperm sub).perm_of_length_le (by rw [List.length_map, h3])
  -- a partner of any kind has the same value
  have any : ∀ y0 ∈ L0, ∀ y ∈ L, R y0 y → ψ (f y) = f0 y0 := by
    intro y0 a y b hR
    obtain ⟨u, hu, e⟩ := List.mem_map.1 (perm.mem_iff.2 ((m0 _).2 ⟨y0, a, rfl⟩))
    obtain ⟨w, hw, rfl, e1⟩ := ψ_eq u hu
    rw [h2 y0 a (φ w) (g1 w hw) y b w hw hR (g2 w hw) (by rw [← e, e1]), e]
  -- both lists are sorted in the same way
  have q0 := dedup_order f0 s0
  have q : (D.map ψ).Pairwise fun u v => u ≠ v → ∃ y ∈ L0, ∃ w ∈ L0, f0 y = u ∧ f0 w = v ∧ p0 y < p0 w := by
    rw [List.pairwise_map]
    refine (dedup_order f s).imp ?_
    rintro u v ⟨y, a, w, b, rfl, rfl, h⟩ hne
    refine ⟨φ y, g1 y a, φ w, g1 w b, (any _ (g1 y a) y a (g2 y a)).symm, (any _ (g1 w b) w b (g2 w b)).symm, ?_⟩
    refine h4 _ (g1 y a) _ (g1 w b) _ a _ b (g2 y a) (g2 w b) (fun e => hne ?_) h
    rw [any _ (g1 y a) y a (g2 y a), any _ (g1 w b) w b (g2 w b), e]
  have q0' : D0.Pairwise fun u v => u ≠ v → ∃ y ∈ L0, ∃ w ∈ L0, f0 y = u ∧ f0 w = v ∧ p0 y < p0 w := by
    refine q0.imp ?_; intro u v h _; exact h
  have eq : D.map ψ = D0 := by
    refine perm.eq_of_pairwise (le := fun u v => u ≠ v → ∃ y ∈ L0, ∃ w ∈ L0, f0 y = u ∧ f0 w = v ∧ p0 y < p0 w) ?_ q q0'
    intro u v _ _ a b
    by_contra hne
    obtain ⟨y, y1, w, w1, rfl, rfl, l1⟩ := a hne
    obtain ⟨w', w2, y', y2, e1, e2, l2⟩ := b (Ne.symm hne)
    rcases le_or_gt (p0 y') (p0 w) with h | h
    · rcases le_or_gt (p0 w') (p0 y) with h' | h'
      · exact hne ((h5 w' w2 w w1 y y1 e1 h' l1.le).trans e1)
      · exact hne ((h5 y y1 y' y2 w' w2 e2.symm h'.le l2.le).symm.trans e1)
    · exact hne (h5 y y1 y' y2 w w1 e2.symm l1.le h.le).symm
  have fin : D0[r]? = (D[r]?).map ψ := by rw [← eq, List.getElem?_map]
  rw [fin, ← any y0 hy0 y hy hR]
  constructor
  · intro h
    obtain ⟨u, hu, e⟩ := Option.map_eq_some_iff.1 h
    rw [hu, ψ_inj u (List.mem_of_getElem? hu) (f y) ((m _).2 ⟨y, hy, rfl⟩) e]
  · intro h; rw [h]; rfl

end CriticalFK.P1801
#print axioms CriticalFK.P1801.match_values
