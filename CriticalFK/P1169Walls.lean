import CriticalFK.P1169Nodes
import CriticalFK.P203MixedValidity
import CriticalFK.P205Side

/-! P1169: the two sides of an actual signed node and their data. One integer
period, the same on both sides, separates the heights of the disk field from
the data stored with the wall. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1169
open S10 P38 P203

theorem trace_shift {f : SphereMap} {V : Region} {U : Window} (hf : Extended f disc V)
    (hVU : frontier V ⊆ onSphere U) {h : Fld U} {c : ℝ} (hc : AngularTrace h f c) (d : ℝ) :
    AngularTrace (shift h d) f (c + d) := by
  intro θ ψ hψ
  have h1 := (hc θ ψ hψ).add_const (d * ∫ t, ψ t)
  rw [← add_mul] at h1
  refine h1.congr' ?_
  filter_upwards [sleeve_coe hf U hVU θ hψ, P205.mass_sleeve hf θ hψ] with n h2 h3
  have h4 : mass (transportedSleeve U f θ n ψ) = ∫ t, ψ t := by
    rw [← h3]
    show ∫ z, transportedSleeve U f θ n ψ z = ∫ z, transportedSleeve ⊤ f θ n ψ z
    rw [h2]
  rw [Lib.N21_2.shift_apply_window, h4]

/-- A connected open set whose boundary is the loop is one of its sides. -/
theorem side_eq {T A B S : Set Sph} (h : P209.TwoSides T A B) (hS : IsOpen S)
    (hc : IsConnected S) (hT : frontier S = T) {x : Sph} (hx : x ∈ S) :
    connectedComponentIn Tᶜ x = S ∧ Tᶜ \ S = (closure S)ᶜ := by
  have hd : Disjoint S T := by
    rw [← hT]
    exact (disjoint_frontier_iff_isOpen.2 hS).symm
  have key : ∀ {A B}, P209.TwoSides T A B → S ⊆ A → connectedComponentIn Tᶜ x = S := by
    intro A B h hSA
    rw [h.compA (hSA hx)]
    refine (h.connA.isPreconnected.subset_of_closure_inter_subset hS ⟨x, hSA hx, hx⟩ ?_).antisymm hSA
    rintro y ⟨hy, hyA⟩
    by_contra hn
    refine h.disjA.le_bot ⟨hyA, ?_⟩
    rw [← hT, hS.frontier_eq]
    exact ⟨hy, hn⟩
  constructor
  · rcases h.side_of hc.isPreconnected hd with h1 | h1
    · exact key h h1
    · exact key h.symm h1
  · rw [closure_eq_self_union_frontier, hT, compl_union, inter_comm]
    rfl

/-- Both sides of a node wall, with their data up to one common period. -/
theorem node_sides {U : Window} (hU : Bornology.IsBounded (points U)) {m : ℤ} {h : Fld U}
    (hh : ∀ s, ActiveNode U (integerHeight m) h s →
      RootLabelSteps (nodeState U (integerHeight m) h s).1
        (nodeState U (integerHeight m) h s).2
        (restrictField (nodeState U (integerHeight m) h s).1 h))
    {i : ℕ} {s : List ℕ} (hs : ActiveNode U (integerHeight m) h (i :: s))
    (hj : (nestingLoopReader U (integerHeight m) h (i :: s)).IsSimple)
    (ht : (nestingLoopReader U (integerHeight m) h (i :: s)).trace =
      frontier (onSphere (nodeState U (integerHeight m) h (i :: s)).1)) :
    ∃ q : ℤ, ∀ e : Side, ∃ a : Bool,
      (nodeWall U (integerHeight m) h (i :: s)).side e =
        region (nodeState U (integerHeight m) h (i :: s)).1 a ∧
      (nodeWall U (integerHeight m) h (i :: s)).datum e =
        (if a then (nodeState U (integerHeight m) h s).2
          else (nodeState U (integerHeight m) h (i :: s)).2) + (q : ℝ) * commonPeriod := by
  set c := integerHeight m with hc
  set D := (nodeState U c h (i :: s)).1 with hD
  have hb : Bornology.IsBounded (points D) := node_domain_bounded hU c h (i :: s)
  have hx : pt (rationalPoint i) ∈ onSphere D :=
    mem_image_of_mem _ (rationalPoint_mem_cell hs.2)
  have hpole : pole ∉ closure (onSphere D) := by
    rw [closure_eq_self_union_frontier, frontier_onSphere_of_bounded hb]
    rintro (⟨z, -, hz⟩ | ⟨z, -, hz⟩) <;> exact OnePoint.coe_ne_infty z hz
  have hpT : pole ∉ (nestingLoopReader U c h (i :: s)).trace := by
    rw [ht]
    exact fun h' => hpole (frontier_subset_closure h')
  obtain ⟨A, B, hAB⟩ := P209.exists_twoSides hj hpT
  have hconn : IsConnected (onSphere D) := by
    refine ⟨⟨_, hx⟩, ?_⟩
    have h1 : IsPreconnected (points D) := by
      show IsPreconnected (points (cell (nodeState U c h s).1 (nodeLayer U c h s) i))
      rw [P202.points_cell hs.2]
      exact isPreconnected_connectedComponentIn
    exact h1.image _ OnePoint.continuous_coe.continuousOn
  obtain ⟨h1, h2⟩ := side_eq hAB (P202.isOpen_onSphere D) hconn ht.symm hx
  -- the side which contains the pole
  have h3 : connectedComponentIn (nestingLoopReader U c h (i :: s)).traceᶜ pole =
      (closure (onSphere D))ᶜ := by
    have hp : pole ∈ A ∪ B := hAB.union ▸ hpT
    have key : ∀ {A B}, P209.TwoSides (nestingLoopReader U c h (i :: s)).trace A B → pole ∈ A →
        connectedComponentIn (nestingLoopReader U c h (i :: s)).traceᶜ pole =
          (closure (onSphere D))ᶜ := by
      intro A B h hA
      have h4 : pt (rationalPoint i) ∈ B := by
        have h5 : pt (rationalPoint i) ∈ A ∪ B := h.union ▸ fun h' =>
          (disjoint_frontier_iff_isOpen.2 (P202.isOpen_onSphere D)).le_bot ⟨ht ▸ h', hx⟩
        refine h5.resolve_left fun h6 => ?_
        have h7 : A = onSphere D := (h.compA h6).symm.trans h1
        exact hpole (subset_closure (h7 ▸ hA))
      have h8 : B = onSphere D := (h.symm.compA h4).symm.trans h1
      rw [h.compA hA, ← h2, ← h.union, ← h8, union_sdiff_right]
      exact h.disj.sdiff_eq_left.symm
    rcases hp with hp | hp
    · exact key hAB hp
    · exact key hAB.symm hp
  have h4 : (nestingLoopReader U c h (i :: s)).traceᶜ \ (closure (onSphere D))ᶜ = onSphere D := by
    rw [← h2, Set.sdiff_sdiff_right_self]
    exact inter_eq_right.2 fun y hy h' =>
      (disjoint_frontier_iff_isOpen.2 (P202.isOpen_onSphere D)).le_bot ⟨ht ▸ h', hy⟩
  obtain ⟨k, hk⟩ := node_height_lattice hh s hs.1
  have hstep := hh s hs.1 i hs.2
  change (nodeState U c h (i :: s)).2 = (nodeState U c h s).2 - 2 * heightGap ∨
    (nodeState U c h (i :: s)).2 = (nodeState U c h s).2 + 2 * heightGap at hstep
  have hg := heightGap_pos
  have hmod (r : ℤ) : integerHeight (r % 4) =
      integerHeight r + ((-(r / 4) : ℤ) : ℝ) * commonPeriod := by
    have : (r : ℝ) = 4 * ((r / 4 : ℤ) : ℝ) + ((r % 4 : ℤ) : ℝ) := by
      exact_mod_cast (Int.mul_ediv_add_emod r 4).symm
    unfold integerHeight commonPeriod
    push_cast at this ⊢
    rw [this]
    ring
  rcases hstep with hstep | hstep
  · have hlt : ¬ (nodeState U c h s).2 < (nodeState U c h (i :: s)).2 := by
      rw [hstep]; linarith
    have hl : (nodeWall U c h (i :: s)).left = onSphere D := by
      show connectedComponentIn (nestingLoopReader U c h (i :: s)).traceᶜ (if _ then _ else _) = _
      rw [ite_eq_right hlt]
      exact h1
    have hlev : (nodeWall U c h (i :: s)).level = (m + 2 * k + -1) % 4 := by
      show midpointResidue _ _ = _
      rw [hstep, hk, ← midpointResidue_step]
      congr 1
      push_cast
      ring
    refine ⟨-((m + 2 * k + -1) / 4), fun e => ?_⟩
    cases e
    · refine ⟨false, hl, ?_⟩
      show integerHeight (nodeWall U c h (i :: s)).level + (-1 : ℝ) * heightGap = _
      rw [hlev, hmod]
      simp only [Bool.false_eq_true, ite_false]
      rw [hstep, hk]
      unfold integerHeight
      push_cast
      ring
    · refine ⟨true, ?_, ?_⟩
      · show (nestingLoopReader U c h (i :: s)).traceᶜ \ (nodeWall U c h (i :: s)).left = _
        rw [hl]
        exact h2
      · show integerHeight (nodeWall U c h (i :: s)).level + (1 : ℝ) * heightGap = _
        rw [hlev, hmod]
        simp only [ite_true]
        rw [hk]
        unfold integerHeight
        push_cast
        ring
  · have hlt : (nodeState U c h s).2 < (nodeState U c h (i :: s)).2 := by
      rw [hstep]; linarith
    have hl : (nodeWall U c h (i :: s)).left = (closure (onSphere D))ᶜ := by
      show connectedComponentIn (nestingLoopReader U c h (i :: s)).traceᶜ (if _ then _ else _) = _
      rw [ite_eq_left hlt]
      exact h3
    have hlev : (nodeWall U c h (i :: s)).level = (m + 2 * k + 1) % 4 := by
      show midpointResidue _ _ = _
      rw [hstep, hk, ← midpointResidue_step]
      congr 1
      push_cast
      ring
    refine ⟨-((m + 2 * k + 1) / 4), fun e => ?_⟩
    cases e
    · refine ⟨true, hl, ?_⟩
      show integerHeight (nodeWall U c h (i :: s)).level + (-1 : ℝ) * heightGap = _
      rw [hlev, hmod]
      simp only [ite_true]
      rw [hk]
      unfold integerHeight
      push_cast
      ring
    · refine ⟨false, ?_, ?_⟩
      · show (nestingLoopReader U c h (i :: s)).traceᶜ \ (nodeWall U c h (i :: s)).left = _
        rw [hl]
        exact h4
      · show integerHeight (nodeWall U c h (i :: s)).level + (1 : ℝ) * heightGap = _
        rw [hlev, hmod]
        simp only [Bool.false_eq_true, ite_false]
        rw [hstep, hk]
        unfold integerHeight
        push_cast
        ring

end CriticalFK.P1169
