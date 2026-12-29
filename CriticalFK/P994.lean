import CriticalFK.P893Plan
import CriticalFK.P626Charts
import CriticalFK.P613Exterior

/-! Local transitions between flat charts on the same side of a simple loop.
Both charts are flattened using the negative inverse of one normalized ring chart. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT MoT.Anc
open scoped Classical

namespace CriticalFK.P994
open P721 P893 S49 ST3

/-- A normalized coordinate on a physical side together with its loop edge. -/
structure DiskCoordinate (D K : Set ℂ) (p : ℂ) where
  f : ℂ → ℂ
  hol : DifferentiableOn ℂ f D
  cont : ContinuousOn f (D ∪ K)
  inj : InjOn f (D ∪ K)
  maps : MapsTo f D (points dWin)
  edge : ∀ z ∈ K, ‖f z‖ = 1
  root : f p = -1

/-- Invert a normalized ring chart and negate its inverse. The proved
inverse-edge results supply continuity through the physical loop. -/
def CoordinatesExist : Prop :=
  ∀ (L : Loop), L.IsSimple → L.trace ⊆ pt '' points pWin →
    S08.surroundsZero L → ∀ D : Set ℂ,
      (D = inside L ∨ D = outside pWin L) →
      ∀ p ∈ flat L.trace, Nonempty (DiskCoordinate D (flat L.trace) p)

/-- Delete the boundary preimage of one, compose with uncayley, and apply
P893.patch_of_flattened. Both edges contain their chosen source point. -/
def DiskTransitions : Prop :=
  ∀ (h : PField) (D K A B : Set ℂ) (u : FlatSide h D A) (v : FlatSide h D B),
    A ⊆ K → B ⊆ K → ∀ x ∈ u.I, ∀ y ∈ v.I,
      u.f x = v.f y → DiskCoordinate D K (u.f x) →
        ∃ p : Patch u v, x ∈ p.I

theorem Gap1_plan (hc : CoordinatesExist) (ht : DiskTransitions) : P893.Gap1 := by
  intro h L hs hsub h0 D hD A B u v hA hB x hx hBx
  obtain ⟨y, hy, he⟩ := v.image.symm ▸ hBx
  obtain ⟨c⟩ := hc L hs hsub h0 D hD (u.f x) (hB hBx)
  exact ht h D (flat L.trace) A B u v hA hB x hx y hy he.symm c

variable {h : PField} {D K A : Set ℂ} {p : ℂ}

def cutEdge (c : DiskCoordinate D K p) (u : FlatSide h D A) : Set ℝ :=
  u.I ∩ {t | c.f (u.f t) ≠ 1}

def flattened (c : DiskCoordinate D K p) (u : FlatSide h D A) : ℂ → ℂ :=
  S04.uncayley ∘ (c.f ∘ u.f)

theorem side_maps (u : FlatSide h D A) (hA : A ⊆ K) :
    MapsTo u.f (points u.W ∪ onLine u.I) (D ∪ K) := by
  rintro z (hz | ⟨t, ht, rfl⟩)
  · exact Or.inl (u.maps hz)
  · exact Or.inr (hA (u.image.subset ⟨t, ht, rfl⟩))

theorem disk_conf (c : DiskCoordinate D K p) (u : FlatSide h D A) :
    Conf (c.f ∘ u.f) u.W dWin :=
  ⟨c.hol.comp u.conf.diff u.maps,
    (c.inj.mono subset_union_left).comp u.conf.inj u.maps,
    c.maps.comp u.maps⟩

theorem cut_open (c : DiskCoordinate D K p) (u : FlatSide h D A) (hA : A ⊆ K) :
    IsOpen (cutEdge c u) := by
  have hc : ContinuousOn (fun t : ℝ => c.f (u.f t)) u.I :=
    (c.cont.comp u.cont (side_maps u hA)).comp
      Complex.continuous_ofReal.continuousOn (fun t ht => Or.inr ⟨t, ht, rfl⟩)
  exact hc.isOpen_inter_preimage u.edge.1 isOpen_compl_singleton

theorem disk_ne_one (c : DiskCoordinate D K p) (u : FlatSide h D A)
    {z : ℂ} (hz : z ∈ points u.W ∪ onLine (cutEdge c u)) :
    c.f (u.f z) ≠ 1 := by
  rcases hz with hz | ⟨t, ht, rfl⟩
  · intro he
    have hn := P88.mem_disk.1 (c.maps (u.maps hz))
    rw [he, norm_one] at hn
    exact (lt_irrefl _ hn)
  · exact ht.2

theorem flatten_side (c : DiskCoordinate D K p) (u : FlatSide h D A) (hA : A ⊆ K) :
    EdgeChart (flattened c u) u.W hWin (cutEdge c u) univ
      (fun t => (flattened c u t).re) ∧
    ContinuousOn (flattened c u) (points u.W ∪ onLine (cutEdge c u)) ∧
    ∀ t ∈ cutEdge c u, flattened c u t = ((flattened c u t).re : ℂ) := by
  have hc := c.cont.comp u.cont (side_maps u hA)
  have hb : ∀ t ∈ cutEdge c u, ‖c.f (u.f t)‖ = 1 ∧ c.f (u.f t) ≠ 1 := by
    intro t ht
    exact ⟨c.edge _ (hA (u.image.subset ⟨t, ht.1, rfl⟩)), ht.2⟩
  refine ⟨P625.circle_edge (P62.Boundary.flat_sub u.edge (cut_open c u hA)
    inter_subset_left) (disk_conf c u)
    (fun t ht => (hc t (Or.inr ⟨t, ht.1, rfl⟩)).mono subset_union_left) hb, ?_, ?_⟩
  · intro z hz
    change ContinuousWithinAt (S04.uncayley ∘ (c.f ∘ u.f)) _ z
    exact (P223.unc_cont (disk_ne_one c u hz)).comp_continuousWithinAt (f := c.f ∘ u.f)
      ((hc z ((union_subset_union subset_rfl (image_mono inter_subset_left)) hz)).mono
        (union_subset_union subset_rfl (image_mono inter_subset_left)))
  · intro t ht
    exact (P223.unc_real (hb t ht).2 (hb t ht).1).symm

theorem diskTransitions_of : DiskTransitions := by
  intro h D K A B u v hA hB x hx y hy he c
  obtain ⟨hF, cF, rF⟩ := flatten_side c u hA
  obtain ⟨hG, _, rG⟩ := flatten_side c v hB
  have hx' : x ∈ cutEdge c u := by
    refine ⟨hx, ?_⟩
    change c.f (u.f x) ≠ 1
    rw [c.root]
    norm_num
  have hy' : y ∈ cutEdge c v := by
    refine ⟨hy, ?_⟩
    change c.f (v.f y) ≠ 1
    rw [← he, c.root]
    norm_num
  refine patch_of_flattened u v inter_subset_left inter_subset_left hF hG cF rF rG
    ?_ hx' hy' ?_
  · intro z hz w hw hh
    apply c.inj
      (side_maps u hA ((union_subset_union subset_rfl (image_mono inter_subset_left)) hz))
      (side_maps v hB ((union_subset_union subset_rfl (image_mono inter_subset_left)) hw))
    have eq := congrArg S04.cayley hh
    change S04.cayley (S04.uncayley (c.f (u.f z))) =
      S04.cayley (S04.uncayley (c.f (v.f w))) at eq
    rwa [P88.cayley_uncayley (disk_ne_one c u hz),
      P88.cayley_uncayley (disk_ne_one c v hw)] at eq
  · change (S04.uncayley (c.f (u.f x))).re = (S04.uncayley (c.f (v.f y))).re
    exact congrArg (fun z => (S04.uncayley (c.f z)).re) he

/-- The negative inverse sends the marked physical point to minus one. -/
theorem coordinate_of_chart {r : ℝ} {D K : Set ℂ} {p : ℂ} {a : ℂ → ℂ}
    (ha : RingChart r D K p a)
    (hc : ContinuousOn (Function.invFunOn a (ring r ∪ S04.boundaryCircle))
      (a '' (ring r ∪ S04.boundaryCircle))) :
    Nonempty (DiskCoordinate D K p) := by
  have him : a '' (ring r ∪ S04.boundaryCircle) = D ∪ K := by
    rw [image_union, ha.image, ha.edge]
  refine ⟨{ f := fun z => -Function.invFunOn a (ring r ∪ S04.boundaryCircle) z
            hol := ?_, cont := ?_, inj := ?_, maps := ?_, edge := ?_, root := ?_ }⟩
  · rw [← ha.image]
    exact (P613.inverse_hol (P615.isOpen_ring r) subset_union_left ha.hol ha.inj).neg
  · rw [← him]
    exact hc.neg
  · intro z hz w hw he
    have hz' := him.symm ▸ hz
    have hw' := him.symm ▸ hw
    exact (Function.invFunOn_eq hz').symm.trans
      ((congrArg a (neg_injective he)).trans (Function.invFunOn_eq hw'))
  · intro z hz
    rw [← ha.image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    apply P88.mem_disk.2
    dsimp only
    rw [ha.inj.leftInvOn_invFunOn (Or.inl hw), norm_neg]
    exact hw.2
  · intro z hz
    rw [← ha.edge] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [ha.inj.leftInvOn_invFunOn (Or.inr hw), norm_neg]
    exact hw
  · rw [← ha.root, ha.inj.leftInvOn_invFunOn
      (Or.inr (show (1 : ℂ) ∈ S04.boundaryCircle by change ‖(1 : ℂ)‖ = 1; simp))]

theorem coordinatesExist_of : CoordinatesExist := by
  intro L hs hsub h0 D hD p hp
  obtain ⟨q, a, b, ha, _, hb⟩ := P626.disk_charts hs hsub h0 hp
  rcases hD with rfl | rfl
  · have hinf : pole ∉ L.trace := by
      intro h
      obtain ⟨z, _, hz⟩ := hsub h
      exact OnePoint.coe_ne_infty z hz
    exact coordinate_of_chart hb (P613.inverse_edge_inner hs hinf h0 hb)
  · exact coordinate_of_chart ha
      (P613.inverse_edge_outer (Or.inl rfl) hs hsub h0 ha)

/-- The local geometric transition required by the flat-side comparison. -/
theorem Gap1_of : CriticalFK.P893.Gap1 :=
  Gap1_plan coordinatesExist_of diskTransitions_of

end CriticalFK.P994

#print axioms CriticalFK.P994.Gap1_of
