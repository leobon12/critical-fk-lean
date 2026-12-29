import CriticalFK.P1021SelfComparison
import CriticalFK.P1119Crosscut
import CriticalFK.P1119Core

/-! The root-avoiding cells of one valid system: laminarity, parents, and the
labels of a parent and its child. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1119
open S10 P801

/-- The sides which avoid the root. -/
def Cell (a : ST3.Sphere) (S : WallSystem) (A : Set ST3.Sphere) : Prop :=
  ∃ W s, Occurs S W ∧ a ∉ W.side s ∧ W.side s = A

/-- The real mean of a cell, read on any wall which bounds it. -/
def cellMean (a : ST3.Sphere) (h : PlaneField) (S : WallSystem) (A : Set ST3.Sphere) : ℝ :=
  if H : ∃ x : S10.Wall × Side, Occurs S x.1 ∧ a ∉ x.1.side x.2 ∧ x.1.side x.2 = A
  then realSideMean h H.choose.1 H.choose.2 else 0

theorem ssubset_of_closure {W : S10.Wall} (hW : W.Valid) {s : Side} {A : Set ST3.Sphere}
    (h : closure (W.side s) ⊆ A) : W.side s ⊂ A := by
  refine (subset_closure.trans h).ssubset_of_ne fun e => ?_
  obtain ⟨x, hx⟩ := (P202.trace_connected hW).nonempty
  exact (P202.side_disj hW s).le_bot ⟨e ▸ h ((P209.sides hW s).clA hx), hx⟩

variable {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
include hS

theorem cellMean_eq {a : ST3.Sphere} {h : PlaneField}
    (hh : ∀ W, Occurs S W → IsActualLevel h W (actualLevel h W)) {W : S10.Wall} {s : Side}
    (hW : Occurs S W) (ha : a ∉ W.side s) : cellMean a h S (W.side s) = realSideMean h W s := by
  have H : ∃ x : S10.Wall × Side, Occurs S x.1 ∧ a ∉ x.1.side x.2 ∧ x.1.side x.2 = W.side s :=
    ⟨(W, s), hW, ha, rfl⟩
  rw [cellMean, dite_eq_left H]
  obtain ⟨h1, h2, h3⟩ := H.choose_spec
  have := (P1021.rootedComparison_self hS hh a).2.2 _ W _ s h1 hW h2 ha h3
  rwa [sub_zero] at this

theorem inn_of_ssubset {V B : S10.Wall} {u t : Side} (hV : Occurs S V) (hB : Occurs S B)
    (h : V.side u ⊂ B.side t) : P209.Inn S B t V u := by
  refine ⟨hV, fun e => ?_, h.subset⟩
  have hVv := P202.valid_of hS hV
  obtain ⟨n, hn⟩ := hV
  obtain ⟨m, hm⟩ := hB
  have hnm := hS.2.1 n m V B hn hm e
  subst m
  obtain rfl : V = B := Option.some.inj (hn.symm.trans hm)
  rcases P209.side_cases t u with rfl | rfl
  · exact h.ne rfl
  · obtain ⟨x, hx⟩ := (P209.sides hVv t).connB.nonempty
    exact (P209.sides hVv t).disj.le_bot ⟨h.subset hx, hx⟩

theorem closure_of_inn {V B : S10.Wall} {u t : Side} (hB : Occurs S B)
    (h : P209.Inn S B t V u) : closure (V.side u) ⊆ B.side t := by
  rw [(P209.sides (P202.valid_of hS h.1) u).closureA]
  exact union_subset h.2.2 (P209.inn_trace hS hB h)

theorem cells_laminar {a : ST3.Sphere} {A B : Set ST3.Sphere} (hA : Cell a S A)
    (hB : Cell a S B) (hm : (A ∩ B).Nonempty) : A ⊆ B ∨ B ⊆ A := by
  obtain ⟨W, s, hW, haW, rfl⟩ := hA
  obtain ⟨V, t, hV, haV, rfl⟩ := hB
  by_contra hn
  rw [not_or] at hn
  exact P1021.noProperBoundaryComponent_self hS hW hV s t
    (exists_properBoundaryComponent (P202.valid_of hS hW) (P202.valid_of hS hV)
      haW haV hm hn.1 hn.2)

/-- Only finitely many cells lie between two cells. -/
theorem cells_finite {a : ST3.Sphere} {V B : S10.Wall} {u t : Side} (hV : V.Valid)
    (hB : B.Valid) : {C | Cell a S C ∧ V.side u ⊆ C ∧ C ⊆ B.side t}.Finite := by
  refine (P209.sep_finite hS (P209.side_nontrivial hV u) (P209.side_nontrivial hB t.opp)
    (P209.sides hV u).connA.isPreconnected).subset ?_
  rintro C ⟨⟨X, v, hX, -, rfl⟩, h1, h2⟩
  refine ⟨X, v, hX, h1, ?_, rfl⟩
  rw [P209.sub_iff (P202.valid_of hS hX) (P209.side_open hB _), P209.opp_opp]
  exact ((P209.sides hB t).disj.mono_left h2).symm

theorem exists_parent {a : ST3.Sphere} {A B : Set ST3.Sphere} (hA : Cell a S A)
    (hB : Cell a S B) (hAB : A ⊂ B) : ∃ Y, Parent (Cell a S) A Y ∧ Y ⊆ B := by
  obtain ⟨V, u, hV, haV, rfl⟩ := hA
  obtain ⟨W, t, hW, haW, rfl⟩ := hB
  have hf := (cells_finite (a := a) hS (u := u) (t := t) (P202.valid_of hS hV)
    (P202.valid_of hS hW)).subset
    (show {C | Cell a S C ∧ V.side u ⊂ C ∧ C ⊆ W.side t} ⊆ _ from
      fun C h => ⟨h.1, h.2.1.subset, h.2.2⟩)
  obtain ⟨Y, hY, hmin⟩ := hf.exists_minimal ⟨_, ⟨W, t, hW, haW, rfl⟩, hAB, Subset.rfl⟩
  exact ⟨Y, ⟨hY.1, hY.2.1, fun Z hZ hVZ hZY =>
    hZY.not_subset (hmin ⟨hZ, hVZ, hZY.subset.trans hY.2.2⟩ hZY.subset)⟩, hY.2.2⟩

/-- The labels of a parent and its child differ by one step. -/
theorem parent_mean {a : ST3.Sphere} {h : PlaneField} (hh : RootedSphereHierarchy a h S)
    {A Y : Set ST3.Sphere} (hA : Cell a S A) (hY : Parent (Cell a S) A Y) :
    cellMean a h S Y = cellMean a h S A + 2 * heightGap ∨
      cellMean a h S Y = cellMean a h S A - 2 * heightGap := by
  obtain ⟨V, u, hV, haV, rfl⟩ := hA
  obtain ⟨⟨B, t, hB, haB, rfl⟩, hlt, hmin⟩ := hY
  have hVv := P202.valid_of hS hV
  have hBv := P202.valid_of hS hB
  have hI := inn_of_ssubset hS hV hB hlt
  obtain ⟨D, ⟨hd0, hh0, hfw, hbw⟩, -, -⟩ := hh.2 B hB t haB
  obtain ⟨e, v, he, hact, hside⟩ := hbw V hV (P209.inn_trace hS hB hI)
  have hsub : D.tree.domain e ⊆ B.side t := by
    rw [← hd0]
    simpa only [List.append_nil] using D.tree.domain_suffix e [] (by simpa using hact)
  have hvu : v = u := by
    rcases P209.side_cases u v with h1 | rfl
    · exact h1
    · exfalso
      have h2 : B.side t.opp ⊆ V.side u.opp := by
        rw [P209.sub_iff hVv (P209.side_open hBv _), P209.opp_opp]
        exact ((P209.sides hBv t).disj.mono_left hlt.subset).symm
      obtain ⟨x, hx⟩ := (P209.sides hBv t).connB.nonempty
      exact (P209.sides hBv t).disj.le_bot ⟨hsub (hside ▸ h2 hx), hx⟩
  subst v
  obtain ⟨i, s, rfl⟩ := List.exists_cons_of_ne_nil he
  have hs : s = [] := by
    by_contra hs
    have hsa := D.tree.parent_active i s hact
    obtain ⟨X, v, hX, hXd, -⟩ := hfw s hs hsa
    have h1 : closure (X.side v) ⊆ B.side t := by
      rw [hXd, ← hd0]
      simpa only [List.append_nil] using
        D.tree.closure_proper_suffix hs [] (by simpa using hsa)
    have h2 : closure (V.side u) ⊆ X.side v := by
      rw [hside, hXd]; exact D.tree.child_closure i s hact
    exact hmin _ ⟨X, v, hX, fun hx => haB (h1 (subset_closure hx)), rfl⟩
      (ssubset_of_closure hVv h2) (ssubset_of_closure (P202.valid_of hS hX) h1)
  subst s
  obtain ⟨X, v, hX, hXd, hXh⟩ := hfw [i] (by simp) hact
  have hXV : X.side v = V.side u := hXd.trans hside.symm
  have hm : cellMean a h S (V.side u) = D.height [i] := by
    rw [← hXV, cellMean_eq hS hh.1 hX (hXV ▸ haV), hXh]
  rw [hm, cellMean_eq hS hh.1 hB haB, ← hh0]
  rcases D.steps i [] hact with h1 | h1
  · left; linarith
  · right; linarith

end CriticalFK.P1119
