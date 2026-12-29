import CriticalFK.S22StatementsEquality

noncomputable section
open scoped BigOperators Classical
namespace CriticalFK.S22

/-- U11.4b (explicit parentheses), p.205. Cross-coordinate rows have one
nonchunk shift. from: U11.4a, L11.1, E11.5. Definitionally equal to U11_4b;
the suspected scope issue was disproved by Lean. -/
def U11_4b_repaired : Prop :=
  ∀ (e k : ℕ) (H : Finset ℤ) (C : Fin k → Finset ℤ)
    (u v : Fin e → ℤ) (a b : Fin e → Fin 2),
    (∀ j, C j ⊆ H) → Pairwise (fun i j => Disjoint (C i) (C j)) →
    (∀ i j, NoSplit (C j) (u i) ∧ NoSplit (C j) (v i)) →
    (∀ i j, equalityMatrix C u v a b i j ∈ ({-1, 0, 1} : Finset ℤ)) ∧
    (∀ (x : ℤ → Fin 2 → ℤ) i,
      horizonHeight H x (u i) (a i) - horizonHeight H x (v i) (b i) =
      (∑ j : Fin k × Fin 2,
        equalityMatrix C u v a b i j * chunkDisplacement (C j.1) x j.2) +
      (horizonHeight (H \ Finset.univ.biUnion C) x (u i) (a i) -
       horizonHeight (H \ Finset.univ.biUnion C) x (v i) (b i))) ∧
    ∀ (w : Fin e → ℝ) (s : Fin k × Fin 2 → ℝ),
      ∃ D : F09.Minor (equalityMatrix C u v a b), D.size = 0 ∧ D.profit w s = 0

theorem equality_row_parentheses : U11_4b = U11_4b_repaired := rfl

end CriticalFK.S22
