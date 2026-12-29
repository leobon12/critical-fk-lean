import CriticalFK.P1021Plan
import CriticalFK.P1119

/-! P1120: rerooting with ONE common root. `P1021.Gap2` as stated is false:
the marks need aligned fields and two different roots need more than topology. With one root the matched
strict descendants and the exhaustion give equality of all loops, which is what both users need. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1120
open S10 P801 P1021

/-- `P1021.Gap2` with one common root and equality of loops. Two roots: `P1120Roots`. -/
def Gap2One : Prop :=
  ∀ (p : Bool) (a : ST3.Sphere) (h k : PlaneField) (S T : WallSystem) (j : ℤ),
    ValidSystem p S → ValidSystem p T → P801.RootExhaustion a S → P801.RootExhaustion a T →
    RootedSphereHierarchy a h S → RootedSphereHierarchy a k T →
    RootAvoidingDescendants a a h k S T ((j : ℝ) * commonPeriod) →
    RootAvoidingDescendants a a k h T S (-((j : ℝ) * commonPeriod)) →
    P208.SameLoops S T

/-- `P801.RerootingTopology` with one common root and equality of loops. -/
def RerootingOneRoot : Prop :=
  ∀ (p : Bool) (a : ST3.Sphere) (h k : PlaneField) (S T : WallSystem) (j : ℤ),
    ValidSystem p S → ValidSystem p T → P801.RootExhaustion a S → P801.RootExhaustion a T →
    RootedSphereHierarchy a h S → RootedSphereHierarchy a k T →
    RootedComparison a a h k S T ((j : ℝ) * commonPeriod) →
    RootedComparison a a k h T S (-((j : ℝ) * commonPeriod)) →
    SmallCommonCells univ S T → P208.SameLoops S T

theorem eq_of_loop {p : Bool} {T : WallSystem} (hT : ValidSystem p T) {X Y : S10.Wall}
    (hX : Occurs T X) (hY : Occurs T Y) (he : X.loop = Y.loop) : X = Y := by
  obtain ⟨n, hn⟩ := hX
  obtain ⟨m, hm⟩ := hY
  obtain rfl := hT.2.1 n m X Y hn hm he
  exact Option.some.inj (hn.symm.trans hm)

/-- An exhausting root lies on no loop. -/
theorem root_off {p : Bool} {S : WallSystem} (hS : ValidSystem p S) {a : ST3.Sphere}
    (ea : P801.RootExhaustion a S) {W : S10.Wall} (hW : Occurs S W) : a ∉ W.loop.trace := by
  intro ha
  have hWv := P202.valid_of hS hW
  have hs := P209.sides hWv .left
  obtain ⟨x, hx⟩ := hs.connA.nonempty
  obtain ⟨y, hy⟩ := hs.connB.nonempty
  have hK : a ∉ ({x, y} : Set ST3.Sphere) := by
    rintro (rfl | rfl)
    · exact hs.disjA.le_bot ⟨hx, ha⟩
    · exact hs.symm.disjA.le_bot ⟨hy, ha⟩
  obtain ⟨P, t, hP, haP, hsub⟩ := ea {x, y} (toFinite _).isCompact hK
  have hPv := P202.valid_of hS hP
  have hxP : x ∈ P.side t := hsub (mem_insert _ _)
  have hyP : y ∈ P.side t := hsub (mem_insert_of_mem _ rfl)
  by_cases hd : Disjoint (P.side t) W.loop.trace
  · rcases hs.side_of (P209.sides hPv t).connA.isPreconnected hd with h1 | h1
    · exact hs.disj.le_bot ⟨h1 hyP, hy⟩
    · exact hs.disj.le_bot ⟨hx, h1 hxP⟩
  · obtain ⟨z, hzP, hzW⟩ := not_disjoint_iff.1 hd
    have hne : W.loop ≠ P.loop := fun e =>
      (P202.side_disj hPv t).le_bot ⟨hzP, e ▸ hzW⟩
    exact haP (P202.sub_side hPv (P202.trace_connected hWv).isPreconnected
      (P202.disj_of hS hW hP hne) ⟨z, hzW, hzP⟩ ha)

/-- Every side avoiding the root is a strict descendant of a larger side avoiding the root,
hence it is matched, with its aligned mean. -/
theorem side_matched {p : Bool} {S T : WallSystem} (hS : ValidSystem p S) {a : ST3.Sphere}
    {h k : PlaneField} {d : ℝ} (ea : P801.RootExhaustion a S)
    (hd : RootAvoidingDescendants a a h k S T d) {W : S10.Wall} {s : Side} (hW : Occurs S W)
    (ha : a ∉ W.side s) :
    ∃ X t, Occurs T X ∧ W.side s = X.side t ∧ realSideMean h W s = realSideMean k X t - d := by
  have hs := P209.sides (P202.valid_of hS hW) s
  have hac : a ∉ closure (W.side s) := by
    rw [hs.closureA]
    rintro (h1 | h1)
    · exact ha h1
    · exact root_off hS ea hW h1
  obtain ⟨P, t, hP, haP, hsub⟩ := ea _ isClosed_closure.isCompact hac
  exact hd P t hP haP haP W s hW (hs.clA.trans hsub) (subset_closure.trans hsub)

theorem loop_eq_of_side_eq {W X : S10.Wall} (hW : W.Valid) (hX : X.Valid) {s t : Side}
    (he : W.side s = X.side t) : W.loop = X.loop := by
  apply P209.loop_eq_of_trace_eq hW.1 hX.1
  rw [← (P209.sides hW s).frontierA, ← (P209.sides hX t).frontierA, he]

theorem exists_side_avoiding {W : S10.Wall} (hW : W.Valid) (a : ST3.Sphere) :
    ∃ s, a ∉ W.side s := by
  by_cases h : a ∈ W.side .left
  · exact ⟨.right, fun h' => (P209.sides hW .left).disj.le_bot ⟨h, h'⟩⟩
  · exact ⟨.left, h⟩

theorem loops_matched {p q : Bool} {S T : WallSystem} (hS : ValidSystem p S)
    (hT : ValidSystem q T) {a : ST3.Sphere} {h k : PlaneField} {d : ℝ}
    (ea : P801.RootExhaustion a S) (hd : RootAvoidingDescendants a a h k S T d)
    {W : S10.Wall} (hW : Occurs S W) : ∃ X, Occurs T X ∧ W.loop = X.loop := by
  have hWv := P202.valid_of hS hW
  obtain ⟨s, hs⟩ := exists_side_avoiding hWv a
  obtain ⟨X, t, hX, he, -⟩ := side_matched hS ea hd hW hs
  exact ⟨X, hX, loop_eq_of_side_eq hWv (P202.valid_of hT hX) he⟩

/-- **Gap2 with one root.** -/
theorem gap2One : Gap2One := by
  intro p a h k S T j hS hT ea eb _ _ hST hTS
  refine ⟨fun W hW => loops_matched hS hT ea hST hW, fun V hV => ?_⟩
  obtain ⟨W, hW, he⟩ := loops_matched hT hS eb hTS hV
  exact ⟨W, hW, he.symm⟩

/-- **Rerooting with one root**, unconditional by `P1119.Gap1_of`. -/
theorem rerootingOneRoot : RerootingOneRoot := by
  intro p a h k S T j hS hT ea eb hs ht hc hd hm
  obtain ⟨hST, hTS⟩ := P1119.Gap1_of p a a h k S T j hS hT ea eb hs ht hc hd hm
  exact gap2One p a h k S T j hS hT ea eb hs ht hST hTS

/-- Equality of the marks when the two real fields differ by the period shift. -/
theorem sameSystem_of_aligned {p : Bool} {a : ST3.Sphere} {h k : PlaneField}
    {S T : WallSystem} {j : ℤ} (hk : k = shift h ((j : ℝ) * commonPeriod))
    (hS : ValidSystem p S) (hT : ValidSystem p T)
    (ea : P801.RootExhaustion a S) (eb : P801.RootExhaustion a T)
    (hs : RootedSphereHierarchy a h S) (ht : RootedSphereHierarchy a k T)
    (hc : RootedComparison a a h k S T ((j : ℝ) * commonPeriod))
    (hd : RootedComparison a a k h T S (-((j : ℝ) * commonPeriod)))
    (hm : SmallCommonCells univ S T) : SameSystem S T :=
  sameSystem_of_actual_lifts hS hT hk hs ht
    (rerootingOneRoot p a h k S T j hS hT ea eb hs ht hc hd hm)

end CriticalFK.P1120
