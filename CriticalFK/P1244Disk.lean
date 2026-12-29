import CriticalFK.P1166Plan

/-! P1244: every wall of the disk reader is one of the four labelled walls of its
loop, and a shift of the boundary height by half a period moves the level by two. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1244
open S10 P38 P203 P1084 P1166

/-- The stored left point is the pole or the first rational point inside the loop. -/
def Anchored (W : S10.Wall) : Prop :=
  W.leftPoint = pole ∨ W.leftPoint = pt (rationalPoint (insideIndex W.loop))

def signBit (W : S10.Wall) : Bool := decide (W.leftPoint = pole)
def levelBit (W : S10.Wall) : Bool := decide (2 ≤ W.level)

theorem measurable_signBit : Measurable signBit := by
  have h : MeasurableSet {W : S10.Wall | W.leftPoint = pole} :=
    P206.measurable_wallCode.snd.fst (measurableSet_singleton pole)
  have he : signBit = fun W => if W ∈ {W : S10.Wall | W.leftPoint = pole} then true else false := by
    funext W
    by_cases hW : W.leftPoint = pole <;> simp [signBit, hW]
  rw [he]
  exact Measurable.ite h measurable_const measurable_const

theorem measurable_levelBit : Measurable levelBit :=
  (measurable_of_countable fun n : ℤ => decide (2 ≤ n)).comp P206.measurable_wallCode.snd.snd

/-- The labels of an anchored wall with the right parity. -/
theorem eq_labelled {p : Bool} {W : S10.Wall} (ha : Anchored W) (h1 : WallParity p W)
    (h2 : 0 ≤ W.level) (h3 : W.level < 4) :
    W = labelled p (signBit W) (levelBit W) W.loop := by
  obtain ⟨L, x, n⟩ := W
  unfold WallParity at h1
  simp only [labelled, S10.Wall.mk.injEq, true_and] at *
  constructor
  · by_cases hx : x = pole
    · have h : signBit ⟨L, x, n⟩ = true := decide_eq_true hx
      rw [h, ite_eq_left rfl, hx]
    · have h : signBit ⟨L, x, n⟩ = false := decide_eq_false hx
      rw [h]
      exact ha.resolve_left hx
  · by_cases hn : 2 ≤ n
    · have h : levelBit ⟨L, x, n⟩ = true := decide_eq_true hn
      rw [h]
      cases p <;> simp at h1 ⊢ <;> omega
    · have h : levelBit ⟨L, x, n⟩ = false := decide_eq_false hn
      rw [h]
      cases p <;> simp at h1 ⊢ <;> omega

theorem signBit_labelled (p e k : Bool) (L : ST3.Loop) : signBit (labelled p e k L) = e := by
  cases e
  · exact decide_eq_false (OnePoint.coe_ne_infty _)
  · exact decide_eq_true rfl

theorem levelBit_labelled (p e k : Bool) (L : ST3.Loop) : levelBit (labelled p e k L) = k := by
  cases p <;> cases k <;> simp [levelBit, labelled]

/-- The bounded side of the boundary loop of a bounded connected cell is the cell. -/
theorem offRegion_cell {W : S10.Wall} (hW : W.Valid) {V : Window}
    (hb : Bornology.IsBounded (points V)) (hc : IsPreconnected (onSphere V))
    (ht : W.loop.trace = frontier (onSphere V)) {q : ℂ} (hq : pt q ∈ onSphere V) :
    offRegion W.loop pole = onSphere V := by
  have hO := P202.isOpen_onSphere V
  have hd : Disjoint (onSphere V) W.loop.trace :=
    ht ▸ (disjoint_frontier_iff_isOpen.2 hO).symm
  have hcomp : connectedComponentIn W.loop.traceᶜ (pt q) = onSphere V := by
    refine Subset.antisymm ?_ (hc.subset_connectedComponentIn hq fun x hx h => hd.le_bot ⟨hx, h⟩)
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hO
      isClosed_closure.isOpen_compl
      (disjoint_left.2 fun x hx hn => hn (subset_closure hx)) (fun x hx => ?_)
      ⟨pt q, mem_connectedComponentIn fun h => hd.le_bot ⟨hq, h⟩, hq⟩
    by_cases hxV : x ∈ onSphere V
    · exact Or.inl hxV
    · refine Or.inr fun hcl => connectedComponentIn_subset _ _ hx ?_
      rw [ht, hO.frontier_eq]
      exact ⟨hcl, hxV⟩
  have hpV : pole ∉ onSphere V := by
    rintro ⟨w, _, hw⟩
    exact OnePoint.coe_ne_infty w hw
  have hpt : pole ∉ W.loop.trace := by
    rw [ht, frontier_onSphere_of_bounded hb]
    rintro ⟨w, _, hw⟩
    exact OnePoint.coe_ne_infty w hw
  have hside (s : Side) (hs : pt q ∈ W.side s) : offRegion W.loop pole = onSphere V := by
    have h := P209.sides hW s
    have h1 : W.side s = onSphere V := (h.compA hs).symm.trans hcomp
    have h2 : pole ∈ W.side s ∪ W.side s.opp := h.union ▸ hpt
    have h3 : pole ∈ W.side s.opp := h2.resolve_left (h1 ▸ hpV)
    rw [← (inner_side hW h3).2, h1]
  have h : pt q ∈ W.side .left ∪ W.side .right :=
    (P209.sides hW .left).union ▸ fun h => hd.le_bot ⟨hq, h⟩
  exact h.elim (hside _) (hside _)

/-- The point of a cell index is the first rational point of its cell. -/
theorem index_first {U : Window} {A : Layer} {i m : ℕ} (hi : CellIndex U A i) (hm : m < i) :
    rationalPoint m ∉ points (S10.cell U A i) := by
  intro h
  refine hi.2 m hm ?_
  unfold S10.cell at h
  rw [ite_eq_left hi] at h
  exact interior_subset h

theorem nodeWall_anchored {U : Window} (hU : Bornology.IsBounded (points U)) {c : ℝ} {h : Fld U}
    (s : List ℕ) (hn : s ≠ []) (hs : ActiveNode U c h s)
    (hj : (nestingLoopReader U c h s).IsSimple)
    (ht : (nestingLoopReader U c h s).trace = frontier (onSphere (nodeState U c h s).1))
    (hd : S43.BoundedDisk (nodeState U c h s).1) : Anchored (nodeWall U c h s) := by
  have hv := nodeWall_valid hU s hn hs hj ht
  have hl := nodeWall_loop U c h s hn
  cases s with
  | nil => exact (hn rfl).elim
  | cons i s =>
    have hi : rationalPoint i ∈ points (nodeState U c h (i :: s)).1 := rationalPoint_mem_cell hs.2
    have hoff := offRegion_cell hv hd.2 (hc := by
      obtain ⟨⟨f, hf⟩, _⟩ := hd
      exact (P201.conn_of_unif hf).isPreconnected.image _
        OnePoint.continuous_coe.continuousOn) (hl ▸ ht) (mem_image_of_mem _ hi)
    have hidx : insideIndex (nodeWall U c h (i :: s)).loop = i := by
      unfold insideIndex
      rw [hoff]
      refine le_antisymm (Nat.sInf_le (mem_image_of_mem _ hi)) (not_lt.1 fun hlt => ?_)
      obtain ⟨w, hw, he⟩ := Nat.sInf_mem (s := {j : ℕ | pt (rationalPoint j) ∈
        onSphere (nodeState U c h (i :: s)).1}) ⟨i, mem_image_of_mem _ hi⟩
      rw [OnePoint.coe_injective he] at hw
      exact index_first hs.2 hlt hw
    unfold Anchored
    rw [hidx]
    change (if (nodeState U c h s).2 < (nodeState U c h (i :: s)).2 then pole
      else pt (rationalPoint i)) = pole ∨ (if (nodeState U c h s).2 < (nodeState U c h (i :: s)).2
      then pole else pt (rationalPoint i)) = pt (rationalPoint i)
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem ae_anchored (hF : S43.U6_1a) {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ W, Occurs (signedDiskSystem U c h) W → Anchored W := by
  filter_upwards [s43_ae_node_jordanTrace hF hU c, s43_ae_node_boundedDisk hF hU c] with h hj hd
  intro W hW
  obtain ⟨s, hs, ha, rfl⟩ := (occurs_signedDiskSystem U c h W).1 hW
  exact nodeWall_anchored hU.2 s hs ha (hj ⟨s, hs, ha⟩).reader_spec.1
    (hj ⟨s, hs, ha⟩).reader_spec.2 (hd s ha)

theorem mixed_anchored (hF : S43.U6_1a) (p : Bool) (R : ℕ) :
    ∀ᵐ x ∂mixedDiskSamples p R, ∀ W, Occurs x.2 W → Anchored W := by
  have he (e : Bool) : ∀ᵐ x ∂(gffLaw (fieldBall R) (fun _ => diskBoundary p e)).map
      (signedDiskSample (fieldBall R) (diskBoundary p e)), ∀ W, Occurs x.2 W → Anchored W :=
    (signedDiskSample_embedding hF (fieldBall_boundedDisk R).2 _).ae_map_iff.2
      (ae_anchored hF (fieldBall_boundedDisk R) _)
  exact ae_add_measure_iff.2
    ⟨Measure.ae_smul_measure (he false) _, Measure.ae_smul_measure (he true) _⟩

/-! Half a period of the height. -/

def bump (W : S10.Wall) : S10.Wall := ⟨W.loop, W.leftPoint, (W.level + 2) % 4⟩

theorem midpointResidue_half (a b : ℝ) :
    midpointResidue (a + integerHeight 2) (b + integerHeight 2) =
      (midpointResidue a b + 2) % 4 := by
  have he : (a + integerHeight 2 + (b + integerHeight 2)) / (2 * heightGap) =
      (a + b) / (2 * heightGap) + ((2 : ℤ) : ℝ) := by
    unfold integerHeight
    push_cast
    field_simp [heightGap_pos.ne']
    ring
  unfold midpointResidue
  rw [he, Int.floor_add_intCast]
  omega

theorem signedDiskSystem_half {U : Window} {c : ℝ} {h : Fld U}
    (hh : ∀ s, ActiveNode U c h s →
      HeightCompatible (integerHeight 2) (nodeState U c h s).1 (nodeState U c h s).2
        (restrictField (nodeState U c h s).1 h)) (n : ℕ) :
    signedDiskSystem U (c + integerHeight 2) (fieldHeightEquiv U (integerHeight 2) h) n =
      (signedDiskSystem U c h n).map bump := by
  unfold signedDiskSystem
  cases hd : Encodable.decode₂ (List ℕ) n with
  | none => rfl
  | some s =>
    simp only [signedNode, (heightCompatible_tree hh s).1]
    split_ifs with hs
    · cases s with
      | nil => exact (hs.1 rfl).elim
      | cons i s =>
        have hp := (heightCompatible_tree hh s).2 hs.2.1
        have hc := (heightCompatible_tree hh (i :: s)).2 hs.2
        simp only [Option.map_some, bump, nodeWall, nestingLoopReader,
          hp, hc, add_lt_add_iff_right, midpointResidue_half]
    · rfl

theorem levelBit_bump {W : S10.Wall} (h2 : 0 ≤ W.level) (h3 : W.level < 4) :
    levelBit (bump W) = !levelBit W := by
  unfold levelBit bump
  by_cases h : 2 ≤ W.level
  · rw [decide_eq_true h, decide_eq_false (by dsimp only; omega)]; rfl
  · rw [decide_eq_false h, decide_eq_true (by dsimp only; omega)]; rfl

theorem diskBoundary_true (p : Bool) :
    diskBoundary p true = diskBoundary p false + integerHeight 2 := by
  unfold diskBoundary integerHeight
  cases p <;> simp
  ring

end CriticalFK.P1244
