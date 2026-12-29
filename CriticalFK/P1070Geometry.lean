import CriticalFK.P1016Excursion
import CriticalFK.P1080Geometry
import CriticalFK.P208CutChildren
import CriticalFK.P202SideSmall
import CriticalFK.P206SideDomains

/-! Jordan geometry of two walls: boundary components, the child which
contains a side missing the layer, and measurable forms of the events. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1070
open S10 P801 P209

variable {W V : S10.Wall} {s u : Side}

/-- A boundary component forces the second loop to enter the side and to
touch the first loop. -/
theorem component_contact (hW : W.Valid) (hV : V.Valid)
    (h : ProperBoundaryComponent (W.side s) (V.side u)) :
    (V.loop.trace ∩ W.side s).Nonempty ∧ (V.loop.trace ∩ W.loop.trace).Nonempty := by
  obtain ⟨f, hf, -, I, -, -, ⟨t, ht⟩, -, hin, hlo, -, -⟩ := h
  have hfr : ∀ r : ℝ, f (cis r) ∈ V.loop.trace := fun r => by
    rw [← (sides hV u).frontierA, Lib.N77_4Narrow.frontier_eq_image hf]
    refine mem_image_of_mem f ?_
    exact mem_image_of_mem pt (mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I r))
  exact ⟨⟨_, hfr t, hin t ht⟩, ⟨_, hfr _, (sides hW s).frontierA ▸ hlo⟩⟩

theorem component_of_contact (hW : W.Valid) (hV : V.Valid)
    (h1 : (V.loop.trace ∩ W.side s).Nonempty)
    (h2 : (V.loop.trace ∩ W.loop.trace).Nonempty) :
    ProperBoundaryComponent (W.side s) (V.side u) := by
  have hf := P205.sideChart_spec hV u
  refine P1016.properBoundaryComponent_of_meets (side_open hW s) hf.1 hf.2 ?_ ?_
  · rwa [(sides hV u).frontierA]
  · rwa [(sides hV u).frontierA, (sides hW s).frontierA]

/-- The loop enters an open set exactly when both of its sides do so,
if the set is a side of a wall. -/
theorem enters_iff (hW : W.Valid) (hV : V.Valid) :
    (V.loop.trace ∩ W.side s).Nonempty ↔
      Meet (V.side u) (W.side s) ∧ Meet (V.side u.opp) (W.side s) := by
  have hv := sides hV u
  have hw := sides hW s
  constructor
  · rintro ⟨x, hx, hxW⟩
    obtain ⟨a, ha, hb⟩ := mem_closure_iff.1 (hv.clA hx) _ hw.openA hxW
    obtain ⟨b, hc, hd⟩ := mem_closure_iff.1 (hv.clB hx) _ hw.openA hxW
    obtain ⟨n, hn⟩ := exists_rp (hv.openA.inter hw.openA) ⟨a, hb, ha⟩
    obtain ⟨m, hm⟩ := exists_rp (hv.openB.inter hw.openA) ⟨b, hd, hc⟩
    exact ⟨⟨n, hn⟩, ⟨m, hm⟩⟩
  · rintro ⟨⟨n, h1, h2⟩, ⟨m, h3, h4⟩⟩
    by_contra hn
    have hd : Disjoint (W.side s) V.loop.trace :=
      disjoint_left.2 fun x hx ht => hn ⟨x, ht, hx⟩
    rcases hv.side_of hw.connA.isPreconnected hd with h | h
    · exact hv.disj.le_bot ⟨h h4, h3⟩
    · exact hv.disj.le_bot ⟨h1, h h2⟩

theorem subset_iff_not_meet (hW : W.Valid) (hV : V.Valid) :
    V.side u ⊆ W.side s ↔ ¬ Meet (V.side u) (W.side s.opp) := by
  rw [not_meet (side_open hV u) (side_open hW _)]
  exact sub_iff hW (side_open hV u)

/-- A side which misses the first layer off the coordinate pole lies in one
child. The pole itself cannot be an isolated point of a loop. -/
theorem child_of_disjoint {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
    {P : S10.Wall} (hP : Occurs S P) {t : Side} (hV : V.Valid)
    (hsub : V.side u ⊆ P.side t) {A : Set ℂ}
    (hA : pt '' A = sideCarpet S P t \ {pole})
    (hd : Disjoint (points (sideWindow V u)) A) :
    ∃ X v, DirectChild S P t X ∧ V.side u ⊆ X.side v ∧ X.side v ⊆ P.side t := by
  have hv := sides hV u
  have hoff : ∀ x ∈ V.side u, x ≠ pole → x ∉ sideCarpet S P t := by
    intro x hx hp hc
    obtain ⟨z, hz, rfl⟩ : x ∈ pt '' A := hA ▸ ⟨hc, hp⟩
    exact hd.le_bot ⟨by rw [points_sideWindow hV]; exact hx, hz⟩
  obtain ⟨n, hn⟩ := exists_rp hv.openA hv.connA.nonempty
  have hhol : rp n ∈ hol S P t := by
    by_contra h
    refine hoff _ hn (OnePoint.coe_ne_infty _) ?_
    rw [sideCarpet_eq hS hP]
    exact ⟨subset_closure (hsub hn), h⟩
  obtain ⟨Y, w, hY, hnY⟩ := hhol
  obtain ⟨X, v, hX, hXc, hYX⟩ := exists_child hS hP hY
  have hXv := (hS.1 X hX.1).1
  have htr : X.loop.trace ⊆ (V.side u)ᶜ := by
    apply P208.trace_subset_closed_of_off_point hXv hv.openA.isClosed_compl (a := pole)
    intro z hz hzV
    exact hoff z hzV hz.2 (P202.trace_sub_sideCarpet hS hXc hz.1)
  refine ⟨X, v, hXc, ?_, hX.2.2⟩
  have hdis : Disjoint (V.side u) X.loop.trace := disjoint_left.2 fun x hx ht => htr ht hx
  rcases (sides hXv v).side_of hv.connA.isPreconnected hdis with h | h
  · exact h
  · exact ((sides hXv v).disj.le_bot ⟨hYX hnY, h hn⟩).elim

/-- A child of a wall does not touch the wall. -/
theorem no_contact_of_child {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
    {P X : S10.Wall} (hP : Occurs S P) {t v : Side} (hV : V.Valid)
    (hX : DirectChild S P t X) (h1 : V.side u ⊆ X.side v) (h2 : X.side v ⊆ P.side t) :
    ¬ (V.loop.trace ∩ P.loop.trace).Nonempty := by
  rintro ⟨x, hx, hxP⟩
  have hXv := sides (hS.1 X hX.1).1 v
  have h3 : x ∈ X.side v ∪ X.loop.trace := by
    rw [← hXv.closureA]; exact closure_mono h1 ((sides hV u).clA hx)
  have hPs := (sides (hS.1 P hP).1 t).disjA
  rcases h3 with h3 | h3
  · exact hPs.le_bot ⟨h2 h3, hxP⟩
  · exact hPs.le_bot ⟨hX.2.1 h3, hxP⟩

section Meas
variable {Y : Type*} [MeasurableSpace Y] {f g : Y → S10.Wall}

theorem measurableSet_meet (hf : Measurable f) (hg : Measurable g) (a b : Side) :
    MeasurableSet {y | Meet ((f y).side a) ((g y).side b)} := by
  have he : {y | Meet ((f y).side a) ((g y).side b)} =
      ⋃ n, (f ⁻¹' {W | rp n ∈ W.side a}) ∩ (g ⁻¹' {W | rp n ∈ W.side b}) := by
    ext y; simp only [Meet, mem_ofPred_eq, mem_iUnion]; rfl
  rw [he]
  exact .iUnion fun n => (hf (measurableSet_side _ a)).inter (hg (measurableSet_side _ b))

theorem measurableSet_layer_disjoint (hf : Measurable f) {A : Y → Layer} (hA : Measurable A)
    (a : Side) : MeasurableSet {y | Disjoint (points (sideWindow (f y) a)) (A y).trace} := by
  have he : {y | Disjoint (points (sideWindow (f y) a)) (A y).trace} =
      ⋂ i : ℕ × ℕ, (f ⁻¹' {W | closedBall (rationalPoint i.1) (1 / ((i.2 : ℝ) + 1)) ⊆
          points (sideWindow W a)})ᶜ ∪
        (A ⁻¹' {B | (B.trace ∩ ball (rationalPoint i.1) (1 / ((i.2 : ℝ) + 1))).Nonempty})ᶜ := by
    ext y
    simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, mem_preimage]
    constructor
    · intro h i
      by_contra hn
      push Not at hn
      obtain ⟨z, hz, hzb⟩ := hn.2
      exact h.le_bot ⟨hn.1 (ball_subset_closedBall hzb), hz⟩
    · intro h
      refine disjoint_left.2 fun z hz hzA => ?_
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (sideWindow (f y) a).isOpen z hz
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
      obtain ⟨n, hn⟩ := P202.denseRange_rationalPoint.exists_mem_open
        (isOpen_ball (x := z) (ε := 1 / ((m : ℝ) + 1))) ⟨z, mem_ball_self (by positivity)⟩
      rcases h (n, m) with h | h
      · apply h
        intro w hw
        apply hb
        rw [mem_ball] at hn ⊢
        rw [mem_closedBall] at hw
        calc dist w z ≤ dist w (rationalPoint n) + dist (rationalPoint n) z := dist_triangle _ _ _
          _ < ε := by dsimp only at hw; linarith
      · exact h ⟨z, hzA, by rw [mem_ball, dist_comm]; exact hn⟩
  rw [he]
  exact .iInter fun i => ((hf (P206.measurableSet_side (isCompact_closedBall _ _) a)).compl).union
    (hA (P202.measurable_layer_hit isOpen_ball)).compl

end Meas
end CriticalFK.P1070
