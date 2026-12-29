import CriticalFK.P1082Outline
import CriticalFK.P208Children

noncomputable section
set_option autoImplicit false
open Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P1082
open S10 P801

/-- Active cells meeting at a point have comparable suffix addresses. -/
theorem overlap_suffix {X : Type*} [TopologicalSpace X]
    (T : P38.SeparatedDomainTree X) {a b : List ℕ} {z : X}
    (ha : T.active a) (hb : T.active b)
    (hza : z ∈ T.domain a) (hzb : z ∈ T.domain b) :
    a <:+ b ∨ b <:+ a := by
  induction a using List.reverseRecOn generalizing T b with
  | nil => exact Or.inl ⟨b, by simp⟩
  | append_singleton a i ih =>
    rcases List.eq_nil_or_concat' b with rfl | ⟨b, j, rfl⟩
    · exact Or.inr ⟨a ++ [i], by simp⟩
    · by_cases hij : i = j
      · subst j
        rcases ih (T.shift i) ha hb hza hzb with h | h
        · obtain ⟨r, hr⟩ := h
          exact Or.inl ⟨r, by rw [← List.append_assoc, hr]⟩
        · obtain ⟨r, hr⟩ := h
          exact Or.inr ⟨r, by rw [← List.append_assoc, hr]⟩
      · exact False.elim ((T.siblings [] i j
          (T.active_suffix a [i] ha) (T.active_suffix b [j] hb) hij).le_bot
          ⟨subset_closure (T.domain_suffix a [i] ha hza),
            subset_closure (T.domain_suffix b [j] hb hzb)⟩)

/-- At a fixed depth there is at most one active cell containing a point. -/
theorem overlap_eq_of_length {X : Type*} [TopologicalSpace X]
    (T : P38.SeparatedDomainTree X) {a b : List ℕ} {z : X}
    (ha : T.active a) (hb : T.active b)
    (hza : z ∈ T.domain a) (hzb : z ∈ T.domain b) (hlen : a.length = b.length) :
    a = b := by
  rcases overlap_suffix T ha hb hza hzb with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hr : r = [] := List.length_eq_zero_iff.mp (by simp only [List.length_append] at hlen; omega)
    simp [hr]
  · have hr : r = [] := List.length_eq_zero_iff.mp (by simp only [List.length_append] at hlen; omega)
    simp [hr]

/-- An original addressed branch with unbounded heights. -/
structure TreeBranch (D : JordanHierarchy) (z : ST3.Sphere) where
  address : ℕ → Address
  root : address 0 = []
  active : ∀ n, D.tree.active (address n)
  child : ∀ n, ∃ i, address (n + 1) = i :: address n
  mem : ∀ n, z ∈ D.tree.domain (address n)
  high : ∀ M : ℝ, ∃ n, M < D.height (address n)

/-- A finite eventual period forces a real sequence to be bounded. -/
theorem nonperiodic_of_unbounded {w : ℕ → ℝ}
    (hw : ∀ M : ℝ, ∃ n, M < w n) :
    ∀ v p : ℕ, 0 < p → ∃ i, w (v + p + i) ≠ w (v + i) := by
  intro v p hp
  by_contra hn
  push Not at hn
  obtain ⟨M, hM⟩ := ((Finset.range (v + p)).finite_toSet.image w).bddAbove
  have hb : ∀ n, w n ≤ M := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hlt : n < v + p
      · exact hM ⟨n, Finset.mem_range.mpr hlt, rfl⟩
      · have hprev := ih (n - p) (by omega)
        have he := hn (n - (v + p))
        have h1 : v + p + (n - (v + p)) = n := by omega
        have h2 : v + (n - (v + p)) = n - p := by omega
        rw [h1, h2] at he
        rw [he]
        exact hprev
  obtain ⟨n, hn⟩ := hw M
  exact (not_lt_of_ge (hb n)) hn

theorem TreeBranch.small {D : JordanHierarchy} {z : ST3.Sphere}
    (A : TreeBranch D z) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, D.tree.domain (A.address n) ⊆ Metric.ball z ε := by
  obtain ⟨n, hn⟩ := ((tendsto_order.1 (D.shrink A.address A.active A.child)).2 ε hε).exists
  refine ⟨n, fun x hx => lt_of_le_of_lt ?_ hn⟩
  exact Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace hx (A.mem n)

/-- Every active address, including the root, represents a physical side. -/
theorem represents_node {h : PlaneField} {S : WallSystem} {W : S10.Wall}
    {s : Side} {D : JordanHierarchy} (hW : Occurs S W) (hD : SideTree h S W s D)
    (a : Address) (ha : D.tree.active a) :
    ∃ V t, Occurs S V ∧ V.side t = D.tree.domain a ∧
      realSideMean h V t = D.height a := by
  by_cases he : a = []
  · subst a
    exact ⟨W, s, hW, hD.1.symm, hD.2.1.symm⟩
  · exact hD.2.2.1 a he ha

/-- The purely geometric immediate-child assertion used by the assembly. -/
def TreeChildren : Prop :=
  ∀ (p : Bool) (h : PlaneField) (S : WallSystem), ValidSystem p S →
  ∀ (W : S10.Wall) (s : Side) (D : JordanHierarchy),
    Occurs S W → SideTree h S W s D →
  ∀ (a : Address) (i : ℕ), D.tree.active (i :: a) →
  ∀ (V X : S10.Wall) (t u : Side), Occurs S V → Occurs S X →
    V.side t = D.tree.domain a → X.side u = D.tree.domain (i :: a) →
      DirectChild S V t X

/-- Transfer addressed branches to physical walls. Child uniqueness is the
compiled carpet-component theorem, so no comparison of enumerations is needed. -/
theorem physical_branch (hc : TreeChildren) {p : Bool} {h : PlaneField}
    {S : WallSystem} (hv : ValidSystem p S) {W : S10.Wall} {s : Side}
    {D : JordanHierarchy} (hW : Occurs S W) (hD : SideTree h S W s D)
    {z : ST3.Sphere} (A : TreeBranch D z) : Nonempty (Branch h S z) := by
  choose V t hV hdom hheight using fun n => represents_node hW hD (A.address n) (A.active n)
  have hnested : ∀ n, (V (n + 1)).side (t (n + 1)) ⊆ (V n).side (t n) := by
    intro n
    rw [hdom, hdom]
    obtain ⟨i, hi⟩ := A.child n
    rw [hi]
    exact subset_closure.trans (D.tree.child_closure i _ (hi ▸ A.active (n + 1)))
  refine ⟨{
    wall := V, side := t, occurs := hV
    mem := fun n => (hdom n).symm ▸ A.mem n
    nested := hnested
    step := ?_
    small := ?_
    next := ?_
    nonperiodic := ?_ }⟩
  · intro n
    rw [hheight, hheight]
    obtain ⟨i, hi⟩ := A.child n
    rw [hi]
    have hs := D.steps i (A.address n) (hi ▸ A.active (n + 1))
    have hg := heightGap_pos
    rcases hs with hs | hs <;> rw [hs] <;> linarith
  · intro ε hε
    obtain ⟨n, hn⟩ := A.small hε
    exact ⟨n, (hdom n).symm ▸ hn⟩
  · intro n X u hX hzX hsub
    obtain ⟨i, hi⟩ := A.child n
    have hchild : DirectChild S (V n) (t n) (V (n + 1)) :=
      hc p h S hv W s D hW hD (A.address n) i (hi ▸ A.active (n + 1))
        (V n) (V (n + 1)) (t n) (t (n + 1)) (hV n) (hV (n + 1)) (hdom n)
        ((hdom (n + 1)).trans (congrArg D.tree.domain hi))
    exact (P208.child_component hv (hV n) hX hsub hzX).symm.trans
      (P208.child_component hv (hV n) hchild (hnested n)
        ((hdom (n + 1)).symm ▸ A.mem (n + 1)))
  · have hnp := nonperiodic_of_unbounded A.high
    simpa only [hheight] using hnp

end CriticalFK.P1082
