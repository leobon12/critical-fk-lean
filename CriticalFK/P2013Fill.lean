import CriticalFK.P2012Ball
import CriticalFK.P489Aper
import CriticalFK.P184Swallow
import CriticalFK.P2013Contact

/-! P2013: a part of the contour with the jump disks which hang on it, as a set in the closed disc (`fill`): compact, connected, and disjoint
for two parts which are not in contact. -/
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Classical
namespace CriticalFK.P2013
open S07 S09 S48 P489

variable {X : StepData}

theorem isJ_of (h : StepGeometry X) {n : ℕ} {c : S05.PinchDisk S05.D} (hc : X.piece n = some c) :
    ∃ a, jumpEnumeration X.path n = some (c.time, a) ∧ IsJ X.branch c a :=
  exists_isJ (T := P2012.tree X) (ω := none) h hc

theorem label_of (h : StepGeometry X) : LabelInput X.branch := h.2.2.1
theorem polar_of (h : StepGeometry X) : Polarity X.path := h.2.2.2.1

theorem toBool_inj {a a' : Side} (h : S07.toBool a = S07.toBool a') : a = a' := by
  cases a <;> cases a' <;> first | rfl | exact absurd h (by simp [S07.toBool])

/-- Points of the contour lie in the closed disc. -/
theorem point_ball (h : StepGeometry X) (hk : P2012.Rims X) (a : Side) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ contourEnd X.path a) :
    branchPoint X.branch a r ∈ closedBall (0:ℂ) 1 := by
  have hb := label_of h
  rcases le_or_gt r 1 with h2 | h2
  · rw [P183.point_le_one hb a h0 h2]
    exact parent_ball (T := P2012.tree X) (ω := none) h a _
  rcases h1.lt_or_eq with h3 | h3
  swap
  · rw [h3, show contourEnd X.path a = contourEnd (branchPath X.branch) a from rfl, P183.point_end hb a]
    exact target_ball (T := P2012.tree X) (ω := none) h
  obtain ⟨t, ht, h4, h5⟩ := exists_time hb.1 h2.le h3
  rcases (P183.before_le_after X.path a t).lt_or_eq with h6 | h6
  · obtain ⟨n, c, hc, hct, hcs⟩ := exists_piece (T := P2012.tree X) (ω := none) h (P184.isJump_of_duration h6)
    obtain ⟨a', -, hJ⟩ := isJ_of h hc
    obtain rfl : a' = a := toBool_inj (hJ.side.trans hcs)
    subst hct
    obtain ⟨s, hs, rfl⟩ := crd_surj hb hJ ⟨h4, h5⟩
    rw [aperture_point hb hJ hs]
    have hp := hJ.jordan.1
    refine P2012.image_ball (T := P2012.tree X) (ω := none) h hk hc ?_
    split_ifs <;> constructor <;> nlinarith [hs.1, hs.2]
  · have e : r = stateCoordinate (branchPath X.branch) a t true := by
      change r = contourAfter X.path a t
      exact le_antisymm h5 (h6 ▸ h4)
    rw [e, P183.point_state hb a true ht (by simp)]
    have := P2012.trunk_ball (T := P2012.tree X) (ω := none) h hk t
    change completedTrunk X.branch t ∈ _ at this
    rwa [completedTrunk_before _ _ ht] at this

/-- The points of a part of the contour. -/
def skel (X : StepData) (I : Side → Set ℝ) : Set ℂ := ⋃ a, branchPoint X.branch a '' I a

/-- The jumps whose aperture lies in the part. -/
def inn (X : StepData) (I : Side → Set ℝ) : Set ℕ :=
  {j | ∃ c a, X.piece j = some c ∧ IsJ X.branch c a ∧ Icc (contourBefore X.path a c.time) (contourAfter X.path a c.time) ⊆ I a}

/-- The part with its jump disks. -/
def fill (X : StepData) (I : Side → Set ℝ) : Set ℂ := skel X I ∪ ⋃ j ∈ inn X I, X.map j '' closedBall 0 1

section Fill
variable (h : StepGeometry X) (hk : P2012.Rims X) {I : Side → Set ℝ} (hI : ∀ a, I a ⊆ Icc 0 (contourEnd X.path a))
include h hk

theorem rim_sub {j : ℕ} (hj : j ∈ inn X I) : X.map j '' sphere 0 1 ⊆ skel X I := by
  obtain ⟨c, a, hc, hJ, hs⟩ := hj
  rw [hk j c hc]
  rintro _ ⟨x, hx, rfl⟩
  have hp := hJ.jordan.1
  obtain ⟨b1, b2, b3⟩ := P228.aperture_bounds (label_of h).1 hJ.jump
  have key : ∀ s ∈ Icc (0:ℝ) 1, ((if c.positive then s else 1 - s) * c.perimeter) = x → c.image x ∈ skel X I := by
    intro s hs' e
    rw [← e, ← aperture_point (label_of h) hJ hs']
    refine mem_iUnion.2 ⟨a, mem_image_of_mem _ (hs ?_)⟩
    change crd X.branch a c.time s ∈ Icc (contourBefore (branchPath X.branch) a c.time) (contourAfter (branchPath X.branch) a c.time)
    unfold crd; constructor <;> nlinarith [hs'.1, hs'.2]
  have h1 : x / c.perimeter ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hx.1 hp.le, (div_le_one hp).2 hx.2⟩
  have h2 : x / c.perimeter * c.perimeter = x := div_mul_cancel₀ _ hp.ne'
  rcases hpos : c.positive with _ | _
  · exact key (1 - x / c.perimeter) ⟨by linarith [h1.2], by linarith [h1.1]⟩ (by simp [hpos, h2])
  · exact key _ h1 (by simp [hpos, h2])

omit hk in
theorem map_ball {j : ℕ} (hj : j ∈ inn X I) : X.map j '' closedBall 0 1 ⊆ closedBall 0 1 := by
  obtain ⟨c, a, hc, -⟩ := hj
  exact (P1491.ext_maps (h.2.2.2.2.2.2.2.2.2.1 j c hc).2.1).image_subset

include hI in
theorem fill_ball : fill X I ⊆ closedBall 0 1 := by
  refine union_subset (iUnion_subset fun a => ?_) (iUnion₂_subset fun j hj => map_ball h hj)
  rintro _ ⟨r, hr, rfl⟩
  exact point_ball h hk a (hI a hr).1 (hI a hr).2

omit hk in
include hI in
theorem skel_compact (hc : ∀ a, IsCompact (I a)) : IsCompact (skel X I) :=
  have : Finite Side := Finite.of_injective S07.toBool fun _ _ => toBool_inj
  isCompact_iUnion fun a => (hc a).image_of_continuousOn (((label_of h).2.2.2 a).2.mono (hI a))

include hI in
theorem fill_compact (hc : ∀ a, IsCompact (I a)) (hne : (skel X I).Nonempty) : IsCompact (fill X I) := by
  have hK := skel_compact h hI hc
  refine Metric.isCompact_of_isClosed_isBounded ?_ (Metric.isBounded_closedBall.subset (fill_ball h hk hI))
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro z hz
  have hz1 : z ∉ skel X I := fun e => hz (.inl e)
  have hδ : 0 < infDist z (skel X I) := (hK.isClosed.notMem_iff_infDist_pos hne).1 hz1
  set δ := infDist z (skel X I)
  have hfin : {n | (X.piece n).isSome ∧ δ/2 ≤ diam (X.map n '' closedBall 0 1)}.Finite := h.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (by linarith)
  set F := {n | (X.piece n).isSome ∧ δ/2 ≤ diam (X.map n '' closedBall 0 1)}
  have hcD : ∀ j, IsCompact (X.map j '' closedBall 0 1) := fun j => (isCompact_closedBall _ _).image_of_continuousOn (P1491.ext_cont _)
  have hC : IsClosed (⋃ j ∈ F ∩ inn X I, X.map j '' closedBall 0 1) :=
    ((hfin.inter_of_left _).isCompact_biUnion fun j _ => hcD j).isClosed
  have hz2 : z ∈ (⋃ j ∈ F ∩ inn X I, X.map j '' closedBall 0 1)ᶜ := fun e => by
    obtain ⟨j, hj, h1⟩ := mem_iUnion₂.1 e
    exact hz (.inr (mem_iUnion₂.2 ⟨j, hj.2, h1⟩))
  obtain ⟨η, hη, h1⟩ := Metric.isOpen_iff.1 hC.isOpen_compl z hz2
  refine ⟨min η (δ/2), by positivity, fun y hy hyF => ?_⟩
  have hy1 : dist y z < η := (mem_ball.1 hy).trans_le (min_le_left _ _)
  have hy2 : dist y z < δ/2 := (mem_ball.1 hy).trans_le (min_le_right _ _)
  rcases hyF with hy3 | hy3
  · have := infDist_le_dist_of_mem (x := z) hy3
    rw [dist_comm] at this; linarith
  obtain ⟨j, hj, hy4⟩ := mem_iUnion₂.1 hy3
  by_cases hF : j ∈ F
  · exact h1 (mem_ball.2 hy1) (mem_iUnion₂.2 ⟨j, ⟨hF, hj⟩, hy4⟩)
  have hd : diam (X.map j '' closedBall 0 1) < δ/2 := by
    by_contra hcon
    obtain ⟨c, a, hc', -⟩ := hj
    exact hF ⟨by rw [hc']; rfl, not_lt.1 hcon⟩
  have hq : X.map j 1 ∈ X.map j '' closedBall 0 1 := mem_image_of_mem _ (by simp)
  have h2 := dist_le_diam_of_mem (hcD j).isBounded hy4 hq
  have h3 := infDist_le_dist_of_mem (x := z) (rim_sub h hk hj (mem_image_of_mem _ (by simp : (1:ℂ) ∈ sphere (0:ℂ) 1)))
  have h4 := dist_triangle z y (X.map j 1)
  rw [dist_comm z y] at h4
  linarith

theorem fill_connected (hc : IsConnected (skel X I)) : IsConnected (fill X I) := by
  obtain ⟨x, hx⟩ := hc.1
  refine ⟨⟨x, .inl hx⟩, isPreconnected_of_forall x fun y hy => ?_⟩
  rcases hy with hy | hy
  · exact ⟨skel X I, subset_union_left, hx, hy, hc.2⟩
  obtain ⟨j, hj, hy⟩ := mem_iUnion₂.1 hy
  refine ⟨skel X I ∪ X.map j '' closedBall 0 1, union_subset_union_right _ (subset_biUnion_of_mem (u := fun j => X.map j '' closedBall 0 1) hj),
    .inl hx, .inr hy, ?_⟩
  have h1 : (1:ℂ) ∈ sphere (0:ℂ) 1 := by simp
  exact hc.2.union _ (rim_sub h hk hj (mem_image_of_mem _ h1)) (mem_image_of_mem _ (sphere_subset_closedBall h1))
    ((convex_closedBall _ _).isPreconnected.image _ (P1491.ext_cont _))

theorem mem_fill {z : ℂ} (hz : z ∈ fill X I) : z ∈ skel X I ∨ ∃ j ∈ inn X I, z ∈ X.map j '' ball 0 1 := by
  rcases hz with hz | hz
  · exact .inl hz
  obtain ⟨j, hj, u, hu, rfl⟩ := mem_iUnion₂.1 hz
  rcases (mem_closedBall.1 hu).lt_or_eq with h1 | h1
  · exact .inr ⟨j, hj, u, mem_ball.2 h1, rfl⟩
  · exact .inl (rim_sub h hk hj ⟨u, mem_sphere.2 h1, rfl⟩)

include hI in
/-- Two parts which are not in contact have disjoint fillings. -/
theorem fill_disjoint {I' : Side → Set ℝ} (hI' : ∀ a, I' a ⊆ Icc 0 (contourEnd X.path a))
    (hn : ∀ u w : S07.Occurrence X.path, u.val.2 ∈ I u.val.1 → w.val.2 ∈ I' w.val.1 → ¬ Contact X.path u w) :
    Disjoint (fill X I) (fill X I') := by
  have occ : ∀ {K : Side → Set ℝ}, (∀ a, K a ⊆ Icc 0 (contourEnd X.path a)) → ∀ {z}, z ∈ skel X K →
      ∃ u : S07.Occurrence X.path, u.val.2 ∈ K u.val.1 ∧ z = occurrenceImage X.branch u := by
    intro K hK z hz
    obtain ⟨a, r, hr, rfl⟩ := mem_iUnion.1 hz
    exact ⟨⟨(a, r), hK a hr⟩, hr, point_occ (hK a hr)⟩
  have hin := h.2.2.2.2.2.2.2.2.2.2.2.1
  have hdj := h.2.2.2.2.2.2.2.2.2.2.1
  have som : ∀ {K : Side → Set ℝ} {j}, j ∈ inn X K → (X.piece j).isSome := by
    rintro K j ⟨c, a, hc, -⟩; rw [hc]; rfl
  rw [disjoint_left]
  intro z h1 h2
  rcases mem_fill h hk h1 with h3 | ⟨j, hj, h3⟩ <;> rcases mem_fill h hk h2 with h4 | ⟨j', hj', h4⟩
  · obtain ⟨u, hu, e⟩ := occ hI h3
    obtain ⟨w, hw, e'⟩ := occ hI' h4
    exact hn u w hu hw (((label_of h).2.1 u w).1 (e.symm.trans e'))
  · obtain ⟨u, hu, e⟩ := occ hI h3
    exact hin j' (som hj') u (e ▸ h4)
  · obtain ⟨w, hw, e'⟩ := occ hI' h4
    exact hin j (som hj) w (e' ▸ h3)
  · by_cases e : j = j'
    · subst e
      obtain ⟨c, a, hc, hJ, hs⟩ := hj
      obtain ⟨c', a', hc', hJ', hs'⟩ := hj'
      obtain rfl := Option.some.inj (hc.symm.trans hc')
      obtain rfl : a = a' := toBool_inj (hJ.side.trans hJ'.side.symm)
      have hm := left_mem_Icc.2 (P183.before_le_after X.path a c.time)
      let u : S07.Occurrence X.path := ⟨(a, contourBefore X.path a c.time), hI a (hs hm)⟩
      exact hn u u (hs hm) (hs' hm) (Relation.EqvGen.refl u)
    · exact (hdj j j' e (som hj) (som hj')).le_bot ⟨h3, h4⟩
end Fill

end CriticalFK.P2013
