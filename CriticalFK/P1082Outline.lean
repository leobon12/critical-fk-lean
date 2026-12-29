import CriticalFK.P1014Plan
import Mathlib.Topology.Baire.LocallyCompactRegular

noncomputable section
set_option autoImplicit false
open Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P1082
open S10 P801

/-- A physical shrinking branch, retaining its original real heights. -/
structure Branch (h : PlaneField) (S : WallSystem) (z : ST3.Sphere) where
  wall : ℕ → S10.Wall
  side : ℕ → Side
  occurs : ∀ n, Occurs S (wall n)
  mem : ∀ n, z ∈ (wall n).side (side n)
  nested : ∀ n, (wall (n + 1)).side (side (n + 1)) ⊆ (wall n).side (side n)
  step : ∀ n, realSideMean h (wall (n + 1)) (side (n + 1)) ≠
    realSideMean h (wall n) (side n)
  small : ∀ ε > 0, ∃ n, (wall n).side (side n) ⊆ Metric.ball z ε
  next : ∀ n X u, DirectChild S (wall n) (side n) X →
    z ∈ X.side u → X.side u ⊆ (wall n).side (side n) →
      X.side u = (wall (n + 1)).side (side (n + 1))
  nonperiodic : ∀ v p : ℕ, 0 < p → ∃ i,
    realSideMean h (wall (v + p + i)) (side (v + p + i)) ≠
      realSideMean h (wall (v + i)) (side (v + i))

/-- The geometric construction must supply a dense G-delta of branches. -/
def DenseBranches (h : PlaneField) (S : WallSystem) : Prop :=
  ∃ G : Set ST3.Sphere, IsGδ G ∧ Dense G ∧ ∀ z ∈ G, Nonempty (Branch h S z)

theorem branch_common {p : Bool} {h : PlaneField} {S T : WallSystem}
    (hS : ValidSystem p S) (hT : ValidSystem p T)
    (hs : P1014.PairStar h S T) (ht : P1014.PairStar h T S)
    {z : ST3.Sphere} (A : Branch h S z) (B : Branch h T z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ W V s t, Occurs S W ∧ Occurs T V ∧ W.side s = V.side t ∧
      z ∈ W.side s ∧ W.side s ⊆ Metric.ball z ε := by
  let U := fun n => (A.wall n).side (A.side n)
  let V := fun n => (B.wall n).side (B.side n)
  let u := fun n => realSideMean h (A.wall n) (A.side n)
  let v := fun n => realSideMean h (B.wall n) (B.side n)
  have hAB : ∀ j k, U j ⊆ V k → u j ≠ v k → U j ⊆ V (k + 1) := by
    intro j k hsub hne
    obtain ⟨X, t, hX, h1, h2⟩ := hs _ _ _ _ (A.occurs j) (B.occurs k) hsub hne
    change U j ⊆ (B.wall (k + 1)).side (B.side (k + 1))
    rw [← B.next k X t hX (h1 (A.mem j)) h2]
    exact h1
  have hBA : ∀ j k, V k ⊆ U j → v k ≠ u j → V k ⊆ U (j + 1) := by
    intro j k hsub hne
    obtain ⟨X, t, hX, h1, h2⟩ := ht _ _ _ _ (B.occurs k) (A.occurs j) hsub hne
    change V k ⊆ (A.wall (j + 1)).side (A.side (j + 1))
    rw [← A.next j X t hX (h1 (B.mem k)) h2]
    exact h1
  obtain ⟨a, ha⟩ := A.small ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.isOpen_iff.1
    (P205.side_twoSides (hS.1 _ (A.occurs a)).1 _).choose_spec.openA z (A.mem a)
  obtain ⟨r, hr⟩ := B.small δ hδ
  have hVA : V r ⊆ U a := hr.trans hd
  obtain ⟨η, hη, he⟩ := Metric.isOpen_iff.1
    (P205.side_twoSides (hT.1 _ (B.occurs r)).1 _).choose_spec.openA z (B.mem r)
  obtain ⟨b, hb⟩ := A.small η hη
  have hm : Antitone U := antitone_nat_of_succ_le A.nested
  have hUV : U (a + b) ⊆ V r := (hm (by omega)).trans (hb.trans he)
  obtain ⟨j, hj, k, _, hjk⟩ := P1014.chain_common A.nested B.nested A.step B.step
    hAB hBA A.nonperiodic b a r hUV hVA
  exact ⟨A.wall j, B.wall k, A.side j, B.side k, A.occurs j, B.occurs k,
    hjk, A.mem j, (hm hj).trans ha⟩

theorem smallCommonCells_of_branches {p : Bool} {h : PlaneField} {S T : WallSystem}
    (hS : ValidSystem p S) (hT : ValidSystem p T)
    (hs : P1014.PairStar h S T) (ht : P1014.PairStar h T S)
    (hA : DenseBranches h S) (hB : DenseBranches h T) : SmallCommonCells univ S T := by
  obtain ⟨G, hG, hdG, hA⟩ := hA
  obtain ⟨H, hH, hdH, hB⟩ := hB
  obtain ⟨Z, hZG, hZc, hZd⟩ := (hdG.inter_of_Gδ hG hH hdH).exists_countable_dense_subset
  refine ⟨Z, hZc, hZd, ?_⟩
  intro z hz ε hε
  obtain ⟨A⟩ := hA z (hZG hz.1).1
  obtain ⟨B⟩ := hB z (hZG hz.1).2
  obtain ⟨W, V, s, t, hW, hV, he, hzW, hsub⟩ := branch_common hS hT hs ht A B hε
  exact ⟨W, V, s, t, hW, hV, he, hzW, fun x hx => ⟨hsub hx, mem_univ _⟩⟩

/-- Initial outline: geometry is independent of the two STAR hypotheses. -/
theorem Gap3_outline
    (hbranches : ∀ (p : Bool) (h : PlaneField) (S : WallSystem),
      ValidSystem p S → SphericalHierarchy h S → (∃ W, Occurs S W) →
        DenseBranches h S) : P1014.Gap3 := by
  intro p h S T hS hT hgS hgT hnS hnT hs ht
  exact smallCommonCells_of_branches hS hT hs ht
    (hbranches p h S hS hgS hnS) (hbranches p h T hT hgT hnT)

end CriticalFK.P1082
