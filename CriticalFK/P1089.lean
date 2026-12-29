import CriticalFK.P1025Plan
import CriticalFK.P1089Trees
import CriticalFK.P1089Cells
import CriticalFK.P1109
import CriticalFK.P1112SideLaw
import CriticalFK.P1113
import CriticalFK.P1014CommonLift

/-! P1089: the finite-generation mean tables of both sides of every listed wall are functions of
the wall list, on one common conull set of samples. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P1089
open S10 P801 P202

section code
variable {U : Window} {c : ℝ} {g : Fld U} {D : JordanHierarchy}

theorem active_iff (hr : RealizesHierarchy (diskHierarchy U c g) D) (a : List ℕ) :
    D.tree.active a ↔ P38.ActiveNode U c g a := by
  refine (hr.1 a).trans ?_
  change decide (S43.ActiveNode U c g a) = true ↔ _
  rw [decide_eq_true_iff, P38.s43_activeNode]

theorem window_eq (hr : RealizesHierarchy (diskHierarchy U c g) D) {a : List ℕ}
    (ha : D.tree.active a) : points (P38.nodeState U c g a).1 = pt ⁻¹' D.tree.domain a := by
  have h : points (S43.nodeState U c g a).1 = _ := hr.2.1 a ha
  rwa [P38.s43_nodeState] at h

theorem height_eq (hr : RealizesHierarchy (diskHierarchy U c g) D) {a : List ℕ}
    (ha : D.tree.active a) : D.height a = (P38.nodeState U c g a).2 := by
  have h : D.height a = (S43.nodeState U c g a).2 := hr.2.2 a ha
  rwa [P38.s43_nodeState] at h

/-- The last step of an address is the first rational point of the cell. -/
theorem index_spec {i : ℕ} {a : List ℕ} (ha : P38.ActiveNode U c g (i :: a)) :
    rationalPoint i ∈ points (P38.nodeState U c g (i :: a)).1 ∧
      ∀ m < i, rationalPoint m ∉ points (P38.nodeState U c g (i :: a)).1 := by
  have hc : points (P38.nodeState U c g (i :: a)).1 =
      connectedComponentIn (points (P38.nodeState U c g a).1 \ (P38.nodeLayer U c g a).trace)
        (rationalPoint i) := points_cell ha.2
  rw [hc]
  exact ⟨mem_connectedComponentIn ha.2.1, ha.2.2⟩

end code

variable {p : Bool} {h k : PlaneField} {S : WallSystem}

/-- **The addresses, the domains and the heights agree**, for two lifts of one wall system. -/
theorem nodes_match (hS : ValidSystem p S) (hH : SphericalHierarchy h S)
    (hK : SphericalHierarchy k S) {W : Wall} (hW : Occurs S W) {s : Side}
    {D E : JordanHierarchy} (hD : SideTree h S W s D) (hE : SideTree k S W s E)
    {U : Window} {c : ℝ} {g f : Fld U}
    (hg : RealizesHierarchy (diskHierarchy U c g) D)
    (hf : RealizesHierarchy (diskHierarchy U c f) E) (a : List ℕ) :
    D.tree.active a → E.tree.active a ∧ D.tree.domain a = E.tree.domain a ∧
      D.height a = E.height a := by
  induction a with
  | nil =>
    intro _
    refine ⟨E.root_active, hD.1.trans hE.1.symm, ?_⟩
    rw [height_eq hg D.root_active, height_eq hf E.root_active]
    rfl
  | cons i a ih =>
    intro hi
    obtain ⟨hEa, hd, hh⟩ := ih (D.tree.parent_active i a hi)
    obtain ⟨j, hj, hd', hh'⟩ := child_match hS hH hK hW hD hE hi hEa hd hh
    have h1 := index_spec ((active_iff hg _).1 hi)
    have h2 := index_spec ((active_iff hf _).1 hj)
    rw [window_eq hg hi, hd'] at h1
    rw [window_eq hf hj] at h2
    have hij : i = j := by
      rcases lt_trichotomy i j with hl | hl | hl
      · exact (h2.2 i hl h1.1).elim
      · exact hl
      · exact (h1.2 j hl h2.1).elim
    subst hij
    exact ⟨hj, hd', hh'⟩

/-- The layer of an active node stays in the closure of its window. -/
theorem layer_fits (hS : ValidSystem p S) (hc : P1077.CarpetsAgree h S) {W : Wall}
    (hW : Occurs S W) {s : Side} {D : JordanHierarchy} (hD : SideTree h S W s D) {c : ℝ}
    (hr : RealizesHierarchy (diskHierarchy (sideWindow W s) c
      (restrictField (sideWindow W s) h)) D) (a : List ℕ)
    (ha : P38.ActiveNode (sideWindow W s) c (restrictField (sideWindow W s) h) a) :
    (P38.nodeLayer (sideWindow W s) c (restrictField (sideWindow W s) h) a).trace ⊆
      closure (points (P38.nodeState (sideWindow W s) c
        (restrictField (sideWindow W s) h) a).1) := by
  have haD := (active_iff hr a).2 ha
  obtain ⟨V, t, hV, hVe, hVh⟩ := node_side hW hD haD
  have hVv := valid_of hS hV
  have hw := window_eq hr haD
  have hst : P38.nodeState (sideWindow W s) c (restrictField (sideWindow W s) h) a =
      (sideWindow V t, realSideMean h V t) := by
    refine Prod.ext (TopologicalSpace.Opens.ext ?_) ?_
    · change points _ = points _
      rw [hw, P209.points_sideWindow hVv t, hVe]
    · exact (height_eq hr haD).symm.trans hVh.symm
  have hle : sideWindow V t ≤ sideWindow W s := by
    change points (sideWindow V t) ⊆ points (sideWindow W s)
    rw [P209.points_sideWindow hVv t, P209.points_sideWindow (valid_of hS hW) s, hVe, ← hD.1]
    exact preimage_mono (by simpa using D.tree.domain_suffix a [] (by simpa using haD))
  have hl : P38.nodeLayer (sideWindow W s) c (restrictField (sideWindow W s) h) a =
      P1077.physicalLayer h V t := by
    unfold P38.nodeLayer
    rw [hst]
    change twoValued (sideWindow V t) (realSideMean h V t) _ _
      (restrictField (sideWindow V t) (restrictField (sideWindow W s) h)) = _
    rw [restrict_restrict le_top hle]
    rfl
  rw [hl, hst]
  change _ ⊆ closure (points (sideWindow V t))
  intro z hz
  have h1 : pt z ∈ sideCarpet S V t \ {pole} := hc V hV t ▸ mem_image_of_mem pt hz
  have h2 : pt z ∈ closure (V.side t) := h1.1.1
  rw [P209.points_sideWindow hVv t]
  exact (OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_eq_closure_preimage
    OnePoint.continuous_coe _).subset h2

/-- What is used of a sample: nothing compares two samples, and nothing depends on a wall
chosen before the null set. -/
def Good (p : Bool) (x : WallSample) : Prop :=
  ValidSystem p x.2 ∧ ∀ W, Occurs x.2 W →
    SphericalHierarchy (liftAtWall x.1 W) x.2 ∧ P1077.CarpetsAgree (liftAtWall x.1 W) x.2 ∧
    ∀ s, ∃ D : JordanHierarchy, SideTree (liftAtWall x.1 W) x.2 W s D ∧
      RealizesHierarchy (diskHierarchy (sideWindow W s) (W.datum s)
        (restrictField (sideWindow W s) (liftAtWall x.1 W))) D

/-- **Equal wall lists have equal mean tables.** -/
theorem geometric (p : Bool) : P1025.GeometricMeans {x | Good p x} := by
  rintro ⟨J, S⟩ hx ⟨J', S'⟩ hy (hxy : S = S') W hW s
  subst hxy
  obtain ⟨hS, hx⟩ := hx
  obtain ⟨-, hy⟩ := hy
  obtain ⟨hH, hc, hT⟩ := hx W hW
  obtain ⟨hK, hc', hT'⟩ := hy W hW
  obtain ⟨D, hD, hg⟩ := hT s
  obtain ⟨E, hE, hf⟩ := hT' s
  have h1 := nodes_match hS hH hK hW hD hE hg hf
  have h2 := nodes_match hS hK hH hW hE hD hf hg
  funext n j
  have hm := P203.generation_mean_eq_of_nodes
    (generationCells (layer_fits hS hc hW hD hg) n)
    (generationCells (layer_fits hS hc' hW hE hf) n)
    (fun a => by
      rw [← active_iff hg, ← active_iff hf]
      exact ⟨fun ha => (h1 a ha).1, fun ha => (h2 a ha).1⟩)
    (fun a ha => by
      have haD := (active_iff hg a).2 ha
      obtain ⟨haE, hd, hh⟩ := h1 a haD
      refine Prod.ext (TopologicalSpace.Opens.ext ?_) ?_
      · change points _ = points _
        rw [window_eq hg haD, window_eq hf haE, hd]
      · rw [← height_eq hg haD, ← height_eq hf haE, hh])
  change P203.generationScalar _ _ _ _ _ = P203.generationScalar _ _ _ _ _
  unfold P203.generationScalar
  rw [hm]

/-- Each listed wall has a second loop beside it, by the first children of its side tree. -/
theorem has_neighbour {Q : Measure WallSample} (hQ : PreliminaryCoupling p Q)
    (hH : ∀ᵐ x ∂Q, ∃ h : PlaneField, IsRealLift x.1 h ∧ SphericalHierarchy h x.2) :
    P1075.PoleHasNeighbour Q := by
  filter_upwards [hQ.2.2.1, hH] with y hv hh W hW _
  obtain ⟨h, -, hh⟩ := hh
  have hWv := valid_of hv.1 hW
  obtain ⟨D, hD, -, hinf⟩ := hh.2 W hW .left
  obtain ⟨i, hi, -⟩ := (hinf [] D.root_active 1 (Or.inl rfl)).nonempty
  obtain ⟨V, t, hV, -, -, -, hVs, -⟩ :=
    P1087.node_wall hv.1 hD (List.cons_ne_nil i []) hi
  refine ⟨V, hV, fun e => ?_⟩
  obtain ⟨z, hz⟩ := (trace_connected hWv).nonempty
  exact (side_disj hWv .left).le_bot ⟨hVs (e ▸ hz), hz⟩

/-- **The piece of the plan of P1025.** -/
theorem Gap1_of : CriticalFK.P1025.Gap1 := by
  intro hF hD hR p Q hQ hG
  refine ⟨{x | Good p x}, ?_, geometric p⟩
  obtain ⟨hH, L, hm, he, hT, -⟩ := hG
  have hs := P1112.Gap1_of p Q hQ L hm he
  have hp := P1075.no_pole_of_neighbour hQ (has_neighbour hQ hH)
    (P1113.Gap2_of hF p Q hQ L hm he hs)
  have hj : P1013.JointSideLaws Q L := by
    intro B hB hfin
    obtain ⟨K, hK, hj, hk⟩ := hs B hB hfin
    refine ⟨K, hK, hj, ?_⟩
    have hp' : ∀ᵐ W ∂(P1013.wallWindow Q B).map Prod.snd, pole ∉ W.loop.trace :=
      (ae_map_iff measurable_snd.aemeasurable (P209.measurableSet_trace pole).compl).2
        (ae_restrict_of_ae hp)
    filter_upwards [hk, hp'] with W hw hpW
    exact ⟨hw.1, hpW, hw.2⟩
  have hc := P1013.ae_wallCampbell_iff.1 (P1109.Gap1_of hF hD hR p Q hQ L hm he hj)
  have he' := P1013.ae_wallCampbell_iff.1 he
  have hT' := P1013.ae_wallCampbell_iff.1 hT
  have hl := P1013.ae_wallCampbell_iff.1 hQ.2.2.2.2.2.2.1
  filter_upwards [hQ.2.2.1, hH, hc, he', hT', hl] with x hv hh hc he hT hl
  obtain ⟨h, hh, hsph⟩ := hh
  refine ⟨hv.1, fun W hW => ⟨?_, ?_, fun s => ?_⟩⟩
  · exact P1014.sphericalHierarchy_of_realLift hv.1 hh (hl W hW).1 hsph
  · have h1 := hc W hW
    rwa [he W hW] at h1
  · obtain ⟨D, h1, h2⟩ := hT W hW s
    rw [he W hW] at h1 h2
    exact ⟨D, h1, h2⟩

end CriticalFK.P1089
