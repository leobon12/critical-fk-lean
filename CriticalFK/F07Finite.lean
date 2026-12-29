import CriticalFK.F07Product
import Mathlib.Basic.Finite.Prod

namespace CriticalFK.F07

theorem intBox_finite (n R : ℕ) : (intBox n R).Finite := by
  exact Set.Finite.pi' (fun _ => Set.finite_Icc (-(R : ℤ)) (R : ℤ))

theorem local_type_of_counting {m n k R : ℕ} (M : IntVec m →ₗ[ℤ] IntVec n)
    (G : Set (IntVec m)) (hspan : Submodule.span ℤ G = ⊤)
    (hbounded : ∀ g ∈ G, M g ∈ intBox n R)
    (C : Fin k → IntVec n) (c : IntVec n)
    (hcolumns : ∀ a, ∃ y, M y + C a ∈ intBox n R)
    (hconstant : ∃ y, M y + c ∈ intBox n R) :
    BoundedLocalType R (localType (LinearMap.range M) C c) := by
  have hL : Submodule.span ℤ (M '' G) = LinearMap.range M := by
    rw [Submodule.span_image, hspan, Submodule.map_top]
  choose y hy using hcolumns
  obtain ⟨w, hw⟩ := hconstant
  refine ⟨M '' G, ?_, (fun a => M (y a) + C a), hy, M w + c, hw, ?_⟩
  · rintro x ⟨g, hg, rfl⟩
    exact hbounded g hg
  · rw [hL]
    have translate (v : IntVec m) (a : IntVec n) :
        affineLattice (LinearMap.range M) a = affineLattice (LinearMap.range M) (M v + a) := by
      apply (affineLattice_eq_iff _ _ _).mpr
      have h : a - (M v + a) = M (-v) := by rw [map_neg]; abel
      exact ⟨-v, h.symm⟩
    exact Prod.ext rfl (Prod.ext (funext (fun a => translate (y a) (C a))) (translate w c))

theorem bounded_local_types (n k R : ℕ) :
    {T : LocalType n k | BoundedLocalType R T}.Finite := by
  have hbox := intBox_finite n R
  have hcols : {C : Fin k → IntVec n | ∀ a, C a ∈ intBox n R}.Finite :=
    Set.Finite.pi' (fun _ => hbox)
  have hfin := (hbox.powerset.prod (hcols.prod hbox)).image
    (fun p => localType (Submodule.span ℤ p.1) p.2.1 p.2.2)
  apply hfin.subset
  rintro T ⟨S, hS, C, hC, c, hc, rfl⟩
  exact ⟨(S, C, c), ⟨hS, hC, hc⟩, rfl⟩

theorem bounded_dimension_types (D K R : ℕ) :
    {T : Σ n, Σ k, LocalType n k |
      T.1 ≤ D ∧ T.2.1 ≤ K ∧ BoundedLocalType R T.2.2}.Finite := by
  let encode (n : Fin (D + 1)) (k : Fin (K + 1)) (T : LocalType n k) :
      Σ n, Σ k, LocalType n k := ⟨n, k, T⟩
  have hfin : (⋃ n : Fin (D + 1), ⋃ k : Fin (K + 1),
      encode n k '' {T | BoundedLocalType R T}).Finite :=
    Set.finite_iUnion (fun n => Set.finite_iUnion
      (fun k => (bounded_local_types n k R).image (encode n k)))
  apply hfin.subset
  rintro ⟨n, k, T⟩ ⟨hn, hk, hT⟩
  apply Set.mem_iUnion.mpr
  refine ⟨⟨n, Nat.lt_succ_of_le hn⟩, Set.mem_iUnion.mpr ?_⟩
  exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, T, hT, rfl⟩

end CriticalFK.F07
