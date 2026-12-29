import CriticalFK.P1021Plan
import CriticalFK.P1119Cells

/-! P1021.Gap1: strict descendants of a side which avoids both roots agree. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1119
open S10 P801

/-- STAR gives a strictly smaller cell. -/
theorem star_cell {p : Bool} {T : WallSystem} (hT : ValidSystem p T) {b : ST3.Sphere}
    {V X : S10.Wall} {t u : Side} (hV : Occurs T V) (hb : b ∉ V.side t)
    (hX : DirectChild T V t X) (hu : X.side u ⊆ V.side t) :
    Cell b T (X.side u) ∧ X.side u ⊂ V.side t :=
  ⟨⟨X, u, hX.1, fun h => hb (hu h), rfl⟩, ssubset_of_closure (P202.valid_of hT hX.1)
    (closure_of_inn hT hV (P209.inn_of_child hT hV hX hu))⟩

theorem descendants {p : Bool} {a b : ST3.Sphere} {h k : PlaneField} {S T : WallSystem} {d : ℝ}
    (hS : ValidSystem p S) (hT : ValidSystem p T) (eb : RootExhaustion b T)
    (hs : RootedSphereHierarchy a h S) (ht : RootedSphereHierarchy b k T)
    (hc : RootedComparison a b h k S T d) (hc' : RootedComparison b a k h T S (-d))
    (hm : SmallCommonCells univ S T) : P1021.RootAvoidingDescendants a b h k S T d := by
  intro W s hW haW hbW V u hV hVt hVW
  have hWv := P202.valid_of hS hW
  have hVv := P202.valid_of hS hV
  have haV : a ∉ V.side u := fun h => haW (hVW h)
  have hclV : closure (V.side u) ⊆ W.side s := by
    rw [(P209.sides hVv u).closureA]; exact union_subset hVW hVt
  -- a small common cell
  obtain ⟨Z, -, hZd, hZ⟩ := hm
  obtain ⟨z, hzV, hzZ⟩ := hZd.inter_open_nonempty _ (P209.side_open hVv u)
    (P209.sides hVv u).connA.nonempty
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (P209.side_open hVv u) z hzV
  obtain ⟨X₀, X₁, s₀, s₁, hX₀, hX₁, he₀, hz₀, hsub₀⟩ := hZ z ⟨hzZ, mem_univ z⟩ ε hε
  have h₀V : X₀.side s₀ ⊆ V.side u := (hsub₀.trans inter_subset_left).trans hball
  -- the largest common cell inside the given one
  have hf := (cells_finite (a := a) hS (u := s₀) (t := u) (P202.valid_of hS hX₀) hVv).subset
    (show {C | Cell a S C ∧ Cell b T C ∧ X₀.side s₀ ⊆ C ∧ C ⊆ V.side u} ⊆ _ from
      fun C h => ⟨h.1, h.2.2⟩)
  obtain ⟨M, ⟨hMS, hMT, h₀M, hMV⟩, hmax⟩ := hf.exists_maximal ⟨X₀.side s₀,
    ⟨X₀, s₀, hX₀, fun h => haV (h₀V h), rfl⟩,
    ⟨X₁, s₁, hX₁, fun h => hbW (hVW (h₀V (he₀ ▸ h))), he₀.symm⟩, Subset.rfl, h₀V⟩
  have key : M = V.side u := by
    refine core (F := Cell a S) (G := Cell b T) (q := cellMean a h S)
      (w := fun A => cellMean b k T A - d) (g := 2 * heightGap)
      (mul_pos two_pos heightGap_pos) (Q := W.side s) ?_ ?_ (fun _ _ => cells_laminar hS)
      ?_ ?_ ?_ ⟨V, u, hV, haV, rfl⟩ ⟨W, s, hW, haW, rfl⟩ (ssubset_of_closure hVv hclV)
      hMS hMT hMV ⟨z, h₀M hz₀⟩ ?_ ?_
    · intro A B hA hB hAB
      obtain ⟨Y, hY, hYB⟩ := exists_parent hS hA hB hAB
      exact ⟨Y, hY, hYB, parent_mean hS hs hA hY⟩
    · intro A hA hAV
      obtain ⟨X, v, hX, hbX, hAX⟩ := eb (closure A) isClosed_closure.isCompact
        fun h => hbW (hclV (closure_mono hAV h))
      have hlt : A ⊂ X.side v := by
        obtain ⟨X', v', hX', -, rfl⟩ := id hA
        exact ssubset_of_closure (P202.valid_of hT hX') hAX
      obtain ⟨Y, hY, -⟩ := exists_parent hT hA ⟨X, v, hX, hbX, rfl⟩ hlt
      refine ⟨Y, hY, ?_⟩
      rcases parent_mean hT ht hA hY with h1 | h1
      · left; linarith
      · right; linarith
    · rintro _ _ ⟨X, v, hX, haX, rfl⟩ ⟨Y, w, hY, hbY, rfl⟩ hXY hg
      rw [cellMean_eq hS hs.1 hX haX, cellMean_eq hT ht.1 hY hbY] at hg
      obtain ⟨C, r, hC, h1, h2⟩ := hc.1 X Y v w hX hY haX hbY hXY hg
      obtain ⟨h3, h4⟩ := star_cell hT hY hbY hC h2
      exact ⟨_, h3, h1, h4⟩
    · rintro _ _ ⟨X, v, hX, hbX, rfl⟩ ⟨Y, w, hY, haY, rfl⟩ hXY hg
      rw [cellMean_eq hT ht.1 hX hbX, cellMean_eq hS hs.1 hY haY, abs_sub_comm] at hg
      obtain ⟨C, r, hC, h1, h2⟩ := hc'.1 X Y v w hX hY hbX haY hXY
        (by rwa [show realSideMean k X v - (realSideMean h Y w - -d) =
          realSideMean k X v - d - realSideMean h Y w by ring])
      obtain ⟨h3, h4⟩ := star_cell hS hY haY hC h2
      exact ⟨_, h3, h1, h4⟩
    · rintro _ _ ⟨X, v, hX, haX, rfl⟩ ⟨Y, w, hY, hbY, rfl⟩ hXW hmeet hg
      rw [cellMean_eq hS hs.1 hX haX, cellMean_eq hT ht.1 hY hbY] at hg
      by_contra hn
      rw [not_or] at hn
      exact hc.2.1 X Y v w hX hY haX hbY hg
        (exists_properBoundaryComponent (P202.valid_of hS hX) (P202.valid_of hT hY)
          (fun h => hbW (hXW h)) hbY hmeet hn.1 hn.2)
    · obtain ⟨X, v, hX, haX, rfl⟩ := hMS
      obtain ⟨Y, w, hY, hbY, hYX⟩ := hMT
      rw [cellMean_eq hS hs.1 hX haX, ← hYX, cellMean_eq hT ht.1 hY hbY]
      exact hc.2.2 X Y v w hX hY haX hbY hYX.symm
    · intro C hCS hCT hMC hCV
      exact (hmax ⟨hCS, hCT, h₀M.trans hMC, hCV⟩ hMC).antisymm hMC
  obtain ⟨X, t, hX, hbX, hXM⟩ := hMT
  have hside : V.side u = X.side t := (hXM.trans key).symm
  exact ⟨X, t, hX, hside, hc.2.2 V X u t hV hX haV hbX hside⟩

theorem smallCommonCells_symm {S T : WallSystem} (h : SmallCommonCells univ S T) :
    SmallCommonCells univ T S := by
  obtain ⟨Z, hZc, hZd, hZ⟩ := h
  refine ⟨Z, hZc, hZd, fun z hz ε hε => ?_⟩
  obtain ⟨W, V, s, t, hW, hV, he, hzW, hsub⟩ := hZ z hz ε hε
  exact ⟨V, W, t, s, hV, hW, he.symm, he ▸ hzW, he ▸ hsub⟩

theorem Gap1_of : P1021.Gap1 := by
  intro p a b h k S T j hS hT ea eb hs ht hc hc' hm
  exact ⟨descendants hS hT eb hs ht hc hc' hm,
    descendants hT hS ea ht hs hc' (by rwa [neg_neg]) (smallCommonCells_symm hm)⟩

end CriticalFK.P1119
