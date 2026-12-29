import CriticalFK.P1247Core
import CriticalFK.P1065Geometry
import CriticalFK.P1066Rooted
import CriticalFK.P1225Plan

/-! P1247: the separating loop with equal heights is a child loop, for one sample. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1247
open S10 P801 P1119 P1120

variable {a b : ST3.Sphere} {h k : PlaneField} {S T : WallSystem} {d : ℝ}

/-- A nonempty open set of the sphere is not negligible in the plane. -/
theorem open_not_null {G : Set ST3.Sphere} (hG : IsOpen G) (hne : G.Nonempty) :
    volume (pt ⁻¹' G) ≠ 0 := by
  have ho : IsOpen (pt ⁻¹' G) := hG.preimage P209.hcoe.continuous
  refine (ho.measure_pos volume ?_).ne'
  obtain ⟨x, hx⟩ := hne
  by_contra hn
  rw [not_nonempty_iff_eq_empty] at hn
  induction x using OnePoint.rec with
  | infty =>
    obtain ⟨n, hn'⟩ := P209.exists_far hG hx
    have h1 : ((n : ℝ) : ℂ) ∈ pt ⁻¹' G := hn' (show ((n : ℝ) : ℂ) ∈ {w : ℂ | (n : ℝ) ≤ ‖w‖} by simp)
    rw [hn] at h1; exact h1
  | coe z => exact (hn ▸ (show z ∈ pt ⁻¹' G from hx) : z ∈ (∅ : Set ℂ))

/-- **One sample.** The annulus estimate and the two enclosure facts give the equal height case. -/
theorem near_of {j : ℤ} (hd : d = (j : ℝ) * commonPeriod) (D : Data a b h k S T d) (hA : Ann a b h k S T d) (hE : Enc a b h k S T d)
    (hE' : Enc b a k h T S (-d)) : P1225.NearSeparator a b h k S T d := by
  intro P R t r hP hR ha hbP hb haR hsub hg
  have hpos := heightGap_pos
  have hPv := P202.valid_of D.vS hP
  have hRv := P202.valid_of D.vT hR
  have hPs := P209.sides hPv t
  have hRs := P209.sides hRv r
  -- the heights are equal
  have heq : realSideMean h P t = realSideMean k R r - d := by
    by_contra hne
    have := P1066.gap_of_ne (hd ▸ P1066.sideMean_lattice D.vS D.vT hP hR (D.hS.1 P hP)
      (D.hT.1 R hR) t r j) hne
    rw [abs_sub_comm] at this
    exact absurd hg (not_lt.2 this)
  -- the parent of `R`
  have hbK : b ∉ closure (R.side r) := by
    rw [hRs.closureA]
    rintro (h1 | h1)
    · exact hb h1
    · exact root_off D.vT D.eT hR h1
  obtain ⟨R₀, r₀, hR₀, hbR₀, hK₀⟩ := D.eT _ isClosed_closure.isCompact hbK
  have hRc : Cell b T (R.side r) := ⟨R, r, hR, hb, rfl⟩
  obtain ⟨_, hpar, -⟩ := P1119.exists_parent D.vT hRc ⟨R₀, r₀, hR₀, hbR₀, rfl⟩
    (ssubset_of_closure hRv hK₀)
  obtain ⟨Y, y, hY, hbY, rfl⟩ := hpar.cell
  have hYv := P202.valid_of D.vT hY
  have hYs := P209.sides hYv y
  have hRY : closure (R.side r) ⊆ Y.side y := cell_closure D.vT hRc hpar.cell hpar.lt
  have hstep : |realSideMean k Y y - d - realSideMean h P t| = 2 * heightGap := by
    have := parent_mean D.vT D.hT hRc hpar
    rw [cellMean_eq D.vT D.hT.1 hY hbY, cellMean_eq D.vT D.hT.1 hR hb] at this
    rcases this with h1 | h1
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith
  -- the complement of the parent lies in a child of `P`
  have hRopp : R.side r.opp ⊆ P.side t := subset_closure.trans hsub
  have hcY := closure_opp hYv y
  have hcR := closure_opp hRv r
  have hYP : closure (Y.side y.opp) ⊆ P.side t := by
    rw [hcY]; rw [hcR] at hsub
    exact (compl_subset_compl.2 (subset_closure.trans hRY)).trans hsub
  obtain ⟨X, u, hX, hXP, hYX⟩ := hA P Y t y hP hY ha hbY hYP hstep.ge
  have hXv := P202.valid_of D.vS hX.1
  have hXs := P209.sides hXv u
  have haX : a ∉ X.side u := fun h' => ha (hXP h')
  have hbX : b ∈ X.side u := hYX (by rw [hcY]; exact hbY)
  have hbRo : b ∈ R.side r.opp := by
    have : b ∈ R.side r ∪ R.side r.opp := hRs.union ▸ root_off D.vT D.eT hR
    exact this.resolve_left hb
  refine ⟨X, u, hX, hXP, ?_⟩
  -- the boundary of `R` does not cross the child
  have hnc := D.cS.2.1 X R u r hX.1 hR haX hb (by
    rcases child_mean D.vS D.hS hP ha hX hXP with h1 | h1
    · refine le_trans ?_ (le_abs_self _); linarith
    · refine le_trans ?_ (neg_le_abs _); linarith)
  rw [P1065.properBoundary_iff hXs.openA hRv r] at hnc
  by_cases hmeet : (R.loop.trace ∩ X.side u).Nonempty
  · left
    have hin : R.loop.trace ⊆ X.side u := by
      by_contra hn; exact hnc ⟨hmeet, hn⟩
    rw [hRs.symm.closureA]
    refine union_subset ?_ hin
    -- the far side of `X` contains `a`, hence lies in `R`
    have haXo : a ∈ X.side u.opp := by
      have : a ∈ X.side u ∪ X.side u.opp := hXs.union ▸ root_off D.vS D.eS hX.1
      exact this.resolve_left haX
    have h1 : X.side u.opp ⊆ R.side r := P202.sub_side hRv hXs.connB.isPreconnected
      (hXs.disj.symm.mono_right hin) ⟨a, haXo, haR⟩
    rw [P209.sub_iff hXv hRs.openB]
    exact hRs.disj.symm.mono_right h1
  · right
    have hXR : X.side u ⊆ R.side r.opp := P202.sub_side hRv hXs.connA.isPreconnected
      (disjoint_left.2 fun x hx hx' => hmeet ⟨x, hx', hx⟩) ⟨b, hbX, hbRo⟩
    refine ⟨Subset.antisymm ?_ hXR, heq⟩
    by_contra hn
    -- otherwise an open set of the annulus is left over
    have hG : (R.side r.opp \ closure (X.side u)).Nonempty := by
      by_contra he
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at he
      apply hn
      rw [P209.sub_iff hXv hRs.openB]
      exact (disjoint_of_subset_left he (hXs.disj.closure_left hXs.openB))
    have hGo : IsOpen (R.side r.opp \ closure (X.side u)) :=
      hRs.openB.sdiff isClosed_closure
    have hGY : R.side r.opp \ closure (X.side u) ⊆ Y.side y := by
      intro x hx
      by_contra hxY
      exact hx.2 (subset_closure (hYX (by rw [hcY]; exact hxY)))
    have n1 := carpet_null D.vS D.hS hP ha
    have n2 := carpet_null D.vT D.hT hY hbY
    obtain ⟨z, hzG, hz1, hz2⟩ : ∃ z ∈ R.side r.opp \ closure (X.side u),
        (∃ V o, DirectChild S P t V ∧ V.side o ⊆ P.side t ∧ z ∈ V.side o) ∧
        ∃ Z w, DirectChild T Y y Z ∧ Z.side w ⊆ Y.side y ∧ z ∈ Z.side w := by
      by_contra hno
      push Not at hno
      refine open_not_null hGo hG (measure_mono_null ?_ (measure_union_null n1 n2))
      intro z hz
      by_cases h1 : ∃ V o, DirectChild S P t V ∧ V.side o ⊆ P.side t ∧ pt z ∈ V.side o
      · refine .inr ⟨hGY hz, ?_⟩
        rintro ⟨Z, w, hZ, hZY, hzZ⟩
        obtain ⟨V, o, hV, hVP, hzV⟩ := h1
        exact hno _ hz ⟨V, o, hV, hVP, hzV⟩ Z w hZ hZY hzZ
      · exact .inl ⟨hRopp hz.1, h1⟩
    obtain ⟨V, o, hV, hVP, hzV⟩ := hz1
    obtain ⟨Z, w, hZ, hZY, hzZ⟩ := hz2
    have hVv := P202.valid_of D.vS hV.1
    have hZv := P202.valid_of D.vT hZ.1
    have hVs := P209.sides hVv o
    have hZs := P209.sides hZv w
    -- `V` is not the child `X`, so its closure lies in `Y`
    have hVX : Disjoint (V.side o) (X.side u) := by
      by_contra hm
      rw [not_disjoint_iff_nonempty_inter] at hm
      have := child_unique D.vS hP ha hV hVP hX hXP hm
      exact hzG.2 (subset_closure (this ▸ hzV))
    have hVY : closure (V.side o) ⊆ Y.side y := by
      intro x hx
      by_contra hxY
      exact (hVX.closure_left hXs.openA).le_bot ⟨hx, hYX (by rw [hcY]; exact hxY)⟩
    have hRchild : DirectChild T Y y R := by
      obtain ⟨M, m, hM, hMc, hRM⟩ := P209.exists_child D.vT hY
        (inn_of_ssubset D.vT hR hY hpar.lt)
      have hMcell := star_cell D.vT hY hbY hMc hM.2.2
      have he : R.side r = M.side m := by
        by_contra hne
        exact hpar.min _ hMcell.1 (hRM.ssubset_of_ne hne) hMcell.2
      have := eq_of_loop D.vT hR hM.1 (loop_eq_of_side_eq hRv (P202.valid_of D.vT hM.1) he)
      exact this ▸ hMc
    have hZR : Disjoint (Z.side w) (R.side r) := by
      by_contra hm
      rw [not_disjoint_iff_nonempty_inter] at hm
      have := child_unique D.vT hY hbY hZ hZY hRchild hpar.lt.subset hm
      exact hRs.disj.le_bot ⟨this ▸ hzZ, hzG.1⟩
    have hZP : closure (Z.side w) ⊆ P.side t := by
      refine Subset.trans ?_ hsub
      rw [hcR]
      exact fun x hx hxR => (hZR.closure_left hRs.openA).le_bot ⟨hx, hxR⟩
    obtain ⟨Z', w', hZ', hZY', hVZ⟩ := hE P Y V t y o hP hY ha hbY hV hVP hVY hstep
    obtain ⟨V', o', hV', hVP', hZV⟩ := hE' Y P Z y t w hY hP hbY ha hZ hZY hZP (by
      rw [abs_sub_comm] at hstep
      rw [← hstep]
      congr 1; ring)
    have e1 := child_unique D.vT hY hbY hZ hZY hZ' hZY' ⟨z, hzZ, hVZ (subset_closure hzV)⟩
    have e2 := child_unique D.vS hP ha hV hVP hV' hVP' ⟨z, hzV, hZV (subset_closure hzZ)⟩
    have hcl : closure (V.side o) ⊆ V.side o := by
      refine hVZ.trans ?_
      rw [← e1, e2]
      exact subset_closure.trans hZV
    obtain ⟨x, hx⟩ := (P202.trace_connected hVv).nonempty
    exact hVs.disjA.le_bot ⟨hcl (hVs.clA hx), hx⟩

end CriticalFK.P1247
