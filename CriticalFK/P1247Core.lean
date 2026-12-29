import CriticalFK.P1120Roots

/-! P1247: equal heights, one sample. If every child of the base cell lies in a child of the
other cell as soon as its closure does (`Enc`, both orders), then the two separating loops agree. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1247
open S10 P801 P1119 P1120

section one
variable {p : Bool} {S : WallSystem} (hS : ValidSystem p S) {a : ST3.Sphere}
include hS

/-- A direct child has its cell as parent. -/
theorem child_parent {P X : S10.Wall} {t o : Side} (hP : Occurs S P) (ha : a ∉ P.side t)
    (hX : DirectChild S P t X) (ho : X.side o ⊆ P.side t) :
    Parent (Cell a S) (X.side o) (P.side t) := by
  have hc := star_cell hS hP ha hX ho
  refine ⟨⟨P, t, hP, ha, rfl⟩, hc.2, ?_⟩
  rintro _ ⟨V, v, hV, -, rfl⟩ h1 h2
  have i1 := inn_of_ssubset hS hX.1 hV h1
  have i2 := inn_of_ssubset hS hV hP h2
  exact hX.2.2 ⟨V, hV, fun e => i1.2.1 e.symm, P209.inn_trace hS hP i2, v,
    P209.inn_trace hS hV i1, h2.subset⟩

/-- Two children which meet are the same cell. -/
theorem child_unique {P X Z : S10.Wall} {t o v : Side} (hP : Occurs S P) (ha : a ∉ P.side t)
    (hX : DirectChild S P t X) (ho : X.side o ⊆ P.side t)
    (hZ : DirectChild S P t Z) (hv : Z.side v ⊆ P.side t)
    (hm : (X.side o ∩ Z.side v).Nonempty) : X.side o = Z.side v := by
  have p1 := child_parent hS hP ha hX ho
  have p2 := child_parent hS hP ha hZ hv
  have c1 := star_cell hS hP ha hX ho
  have c2 := star_cell hS hP ha hZ hv
  by_contra hn
  rcases cells_laminar hS c1.1 c2.1 hm with h | h
  · exact p1.min _ c2.1 (h.ssubset_of_ne hn) c2.2
  · exact p2.min _ c1.1 (h.ssubset_of_ne (Ne.symm hn)) c1.2

/-- The height of a child. -/
theorem child_mean {h : PlaneField} (hh : RootedSphereHierarchy a h S) {P X : S10.Wall}
    {t o : Side} (hP : Occurs S P) (ha : a ∉ P.side t)
    (hX : DirectChild S P t X) (ho : X.side o ⊆ P.side t) :
    realSideMean h X o = realSideMean h P t + 2 * heightGap ∨
      realSideMean h X o = realSideMean h P t - 2 * heightGap := by
  have hc := star_cell hS hP ha hX ho
  have hm := parent_mean hS hh hc.1 (child_parent hS hP ha hX ho)
  rw [cellMean_eq hS hh.1 hP ha, cellMean_eq hS hh.1 hX.1 (fun h' => ha (ho h'))] at hm
  rcases hm with h1 | h1
  · right; linarith
  · left; linarith

/-- The first layer fills the cell up to a null set, so an open set meets a child. -/
theorem carpet_null {h : PlaneField} (hh : RootedSphereHierarchy a h S) {P : S10.Wall}
    {t : Side} (hP : Occurs S P) (ha : a ∉ P.side t) :
    volume (pt ⁻¹' (P.side t \ {z | ∃ X o, DirectChild S P t X ∧ X.side o ⊆ P.side t ∧
      z ∈ X.side o})) = 0 := by
  obtain ⟨D, ⟨hd0, -, hfw, -⟩, hvol, -⟩ := hh.2 P hP t ha
  refine measure_mono_null (preimage_mono ?_) (hvol [] D.root_active)
  rintro z ⟨hz, hn⟩
  refine ⟨hd0 ▸ hz, fun hi => hn ?_⟩
  simp only [mem_iUnion, exists_prop] at hi
  obtain ⟨i, hact, hzi⟩ := hi
  obtain ⟨V, v, hV, hVd, -⟩ := hfw [i] (by simp) hact
  have hcl : closure (V.side v) ⊆ P.side t := by
    rw [hVd, ← hd0]
    simpa only [List.append_nil] using
      D.tree.closure_proper_suffix (s := [i]) (by simp) [] (by simpa using hact)
  have hlt := ssubset_of_closure (P202.valid_of hS hV) hcl
  obtain ⟨X, o, hX, hXc, hsub⟩ := P209.exists_child hS hP (inn_of_ssubset hS hV hP hlt)
  exact ⟨X, o, hXc, hX.2.2, hsub (hVd ▸ hzi)⟩

end one

/-- The closed set `closure O` lies in one child of the cell `R.side r`. -/
def Enclosed (T : WallSystem) (R : S10.Wall) (r : Side) (O : Set ST3.Sphere) : Prop :=
  ∃ Z u, DirectChild T R r Z ∧ Z.side u ⊆ R.side r ∧ closure O ⊆ Z.side u

/-- One sample: two systems with one root each, compared in aligned lifts. -/
structure Data (a b : ST3.Sphere) (h k : PlaneField) (S T : WallSystem) (d : ℝ) : Prop where
  vS : ValidSystem false S
  vT : ValidSystem false T
  eS : RootExhaustion a S
  eT : RootExhaustion b T
  hS : RootedSphereHierarchy a h S
  hT : RootedSphereHierarchy b k T
  cS : RootedComparison a b h k S T d
  cT : RootedComparison b a k h T S (-d)

/-- The annulus estimate in aligned heights. -/
def Ann (a b : ST3.Sphere) (h k : PlaneField) (S T : WallSystem) (d : ℝ) : Prop :=
  ∀ P R t r, Occurs S P → Occurs T R → a ∉ P.side t → b ∉ R.side r →
    closure (R.side r.opp) ⊆ P.side t →
    2 * heightGap ≤ |realSideMean k R r - d - realSideMean h P t| →
    ∃ X u, DirectChild S P t X ∧ X.side u ⊆ P.side t ∧ closure (R.side r.opp) ⊆ X.side u

/-- Children of `P` whose closure lies in the cell `R`, one step apart, lie in a child of `R`. -/
def Enc (a b : ST3.Sphere) (h k : PlaneField) (S T : WallSystem) (d : ℝ) : Prop :=
  ∀ P R X t r o, Occurs S P → Occurs T R → a ∉ P.side t → b ∉ R.side r →
    DirectChild S P t X → X.side o ⊆ P.side t → closure (X.side o) ⊆ R.side r →
    |realSideMean k R r - d - realSideMean h P t| = 2 * heightGap →
    Enclosed T R r (X.side o)

variable {a b : ST3.Sphere} {h k : PlaneField} {S T : WallSystem} {d : ℝ}

theorem Data.symm (D : Data a b h k S T d) : Data b a k h T S (-d) :=
  ⟨D.vT, D.vS, D.eT, D.eS, D.hT, D.hS, D.cT, by rw [neg_neg]; exact D.cS⟩

/-- STAR twice: the child with the other label is enclosed. -/
theorem enclosed_of_ne (D : Data a b h k S T d) {P R X : S10.Wall} {t r o : Side}
    (hP : Occurs S P) (hR : Occurs T R) (ha : a ∉ P.side t) (hb : b ∉ R.side r)
    (hX : DirectChild S P t X) (ho : X.side o ⊆ P.side t) (hc : closure (X.side o) ⊆ R.side r)
    (hg : |realSideMean k R r - d - realSideMean h P t| = 2 * heightGap)
    (hne : realSideMean h X o ≠ realSideMean k R r - d) : Enclosed T R r (X.side o) := by
  have hpos := heightGap_pos
  have haX : a ∉ X.side o := fun h' => ha (ho h')
  have hm := child_mean D.vS D.hS hP ha hX ho
  have h4 : 2 * heightGap ≤ |realSideMean h X o - (realSideMean k R r - d)| := by
    rcases hm with h1 | h1 <;>
      rcases abs_eq (by positivity : (0 : ℝ) ≤ 2 * heightGap) |>.1 hg with h2 | h2
    · exact (hne (by linarith)).elim
    · refine le_trans ?_ (le_abs_self _); linarith
    · refine le_trans ?_ (neg_le_abs _); linarith
    · exact (hne (by linarith)).elim
  have h5 : |realSideMean h X o - (realSideMean k R r - d)| = 4 * heightGap := by
    rcases hm with h1 | h1 <;>
      rcases abs_eq (by positivity : (0 : ℝ) ≤ 2 * heightGap) |>.1 hg with h2 | h2
    · exact (hne (by linarith)).elim
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith
    · exact (hne (by linarith)).elim
  obtain ⟨Z, u, hZ, h1, h2⟩ := D.cS.1 X R o r hX.1 hR haX hb (subset_closure.trans hc) h4
  have hbZ : b ∉ Z.side u := fun h' => hb (h2 h')
  have h6 : 2 * heightGap ≤ |realSideMean h X o - (realSideMean k Z u - d)| := by
    rcases child_mean D.vT D.hT hR hb hZ h2 with h7 | h7 <;>
      rcases abs_eq (by positivity : (0 : ℝ) ≤ 4 * heightGap) |>.1 h5 with h8 | h8
    · refine le_trans ?_ (le_abs_self _); linarith
    · refine le_trans ?_ (neg_le_abs _); linarith
    · refine le_trans ?_ (le_abs_self _); linarith
    · refine le_trans ?_ (neg_le_abs _); linarith
  obtain ⟨Y, w, hY, h9, h10⟩ := D.cS.1 X Z o u hX.1 hZ.1 haX hbZ h1 h6
  exact ⟨Z, u, hZ, h2, (closure_mono h9).trans
    (closure_of_inn D.vT hZ.1 (P209.inn_of_child D.vT hZ.1 hY h10))⟩

end CriticalFK.P1247
