import CriticalFK.P2012Round
import CriticalFK.P2012Clear

/-! P2012: images of sets of positions together with pieces: compact and connected (`mix_compact`, `mix_conn`), and when two of them are disjoint. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2012
open S07 S09

instance : Finite Side := Finite.of_injective S07.toBool fun a b h => by
  cases a <;> cases b <;> first | rfl | exact absurd h (by simp [S07.toBool])

/-- The points of the positions `A` and the closed pieces with numbers in `J`. -/
def mix (X : S48.StepData) (A : Side → Set ℝ) (J : Set ℕ) : Set ℂ :=
  (⋃ a, branchPoint X.branch a '' A a) ∪ ⋃ j ∈ J, X.map j '' Metric.closedBall 0 1

/-- The number `j` is the piece `c` of a jump of the side `a`. -/
def Pc (X : S48.StepData) (j : ℕ) (c : S05.PinchDisk S05.D) (a : Side) : Prop := X.piece j = some c ∧ P489.IsJ X.branch c a

variable {X : S48.StepData}

theorem pc_exists (hg : S48.StepGeometry X) {j : ℕ} {c : S05.PinchDisk S05.D} (hc : X.piece j = some c) : ∃ a, Pc X j c a := by
  obtain ⟨a, -, h⟩ := P489.exists_isJ (T := tree X) (ω := none) hg hc
  exact ⟨a, hc, h⟩

/-- The rim of a piece in positions. -/
theorem Pc.rim (hg : S48.StepGeometry X) (hR : Rims X) {j : ℕ} {c : S05.PinchDisk S05.D} {a : Side} (h : Pc X j c a) :
    X.map j '' Metric.sphere 0 1 = branchPoint X.branch a '' Icc (bef X.branch a c.time) (aft X.branch a c.time) := by
  have hb : LabelInput X.branch := hg.2.2.1
  obtain ⟨b1, b2, b3⟩ := P228.aperture_bounds hb.1 h.2.jump
  have hp := h.2.jordan.1
  rw [hR j c h.1]
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : x / c.perimeter ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hx.1 hp.le, (div_le_one hp).2 hx.2⟩
    have e : x / c.perimeter * c.perimeter = x := div_mul_cancel₀ _ hp.ne'
    have hs : (if c.positive then x / c.perimeter else 1 - x / c.perimeter) ∈ Icc (0:ℝ) 1 := by
      split_ifs
      exacts [hx', ⟨by linarith [hx'.2], by linarith [hx'.1]⟩]
    refine ⟨P489.crd X.branch a c.time (if c.positive then x / c.perimeter else 1 - x / c.perimeter), ?_, ?_⟩
    · unfold P489.crd
      constructor <;> nlinarith [hs.1, hs.2]
    · rw [P489.aperture_point hb h.2 hs]
      congr 1
      split_ifs <;> linear_combination e
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨s, hs, rfl⟩ := P489.crd_surj hb h.2 hr
    rw [P489.aperture_point hb h.2 hs]
    refine mem_image_of_mem _ ?_
    split_ifs <;> constructor <;> nlinarith [hs.1, hs.2]

theorem map_split (j : ℕ) : X.map j '' Metric.closedBall 0 1 = X.map j '' Metric.ball 0 1 ∪ X.map j '' Metric.sphere 0 1 := by
  rw [← image_union, Metric.ball_union_sphere]

theorem piece_compact (j : ℕ) : IsCompact (X.map j '' Metric.closedBall 0 1) :=
  (isCompact_closedBall _ _).image_of_continuousOn (P1491.ext_cont (X.shut j))

theorem piece_conn (j : ℕ) : IsPreconnected (X.map j '' Metric.closedBall 0 1) :=
  (convex_closedBall (0:ℂ) 1).isPreconnected.image _ (P1491.ext_cont (X.shut j))

theorem pt_cont (hb : LabelInput X.branch) (a : Side) : ContinuousOn (branchPoint X.branch a) (Icc 0 (en X.branch a)) := (hb.2.2.2 a).2

/-- A point of a position is in no open piece. -/
theorem pt_ball (hg : S48.StepGeometry X) {j : ℕ} {c : S05.PinchDisk S05.D} (hc : X.piece j = some c) {a : Side} {r : ℝ}
    (hr : r ∈ Icc 0 (en X.branch a)) : branchPoint X.branch a r ∉ X.map j '' Metric.ball 0 1 := by
  rw [P489.point_occ hr]
  exact hg.2.2.2.2.2.2.2.2.2.2.2.1 j (by rw [hc]; rfl) _

theorem mix_compact (hg : S48.StepGeometry X) {A : Side → Set ℝ} {J : Set ℕ} (hA : ∀ a, IsClosed (A a)) (hA' : ∀ a, A a ⊆ Icc 0 (en X.branch a))
    (hJ : ∀ j ∈ J, ∃ c a, Pc X j c a ∧ bef X.branch a c.time ∈ A a) (hR : Rims X) : IsCompact (mix X A J) := by
  have hb : LabelInput X.branch := hg.2.2.1
  set K : Set ℂ := ⋃ a, branchPoint X.branch a '' A a with hK
  have hKc : IsCompact K := isCompact_iUnion fun a =>
    ((isCompact_Icc.of_isClosed_subset (hA a) (hA' a)).image_of_continuousOn ((pt_cont hb a).mono (hA' a)))
  have hsub : mix X A J ⊆ K ∪ Metric.closedBall 0 1 := by
    rintro x (hx | hx)
    · exact .inl hx
    · obtain ⟨j, hj, u, hu, rfl⟩ := mem_iUnion₂.1 hx
      obtain ⟨c, a, h, -⟩ := hJ j hj
      exact .inr (P1491.ext_maps (hg.2.2.2.2.2.2.2.2.2.1 j c h.1).2.1 hu)
  refine (hKc.union (isCompact_closedBall _ _)).of_isClosed_subset ?_ hsub
  refine isClosed_of_closure_subset fun x hx => ?_
  by_cases hxK : x ∈ K
  · exact .inl hxK
  obtain ⟨δ, hδ, hB⟩ := Metric.isOpen_iff.1 hKc.isClosed.isOpen_compl x hxK
  have hfin := hg.2.2.2.2.2.2.2.2.2.2.2.2.1 (δ/4) (by linarith)
  set J₀ : Set ℕ := J ∩ {n | (X.piece n).isSome ∧ δ/4 ≤ Metric.diam (X.map n '' Metric.closedBall 0 1)}
  have hJ₀ : J₀.Finite := hfin.subset inter_subset_right
  set L : Set ℂ := K ∪ ⋃ j ∈ J₀, X.map j '' Metric.closedBall 0 1
  have hL : IsClosed L := hKc.isClosed.union (hJ₀.isClosed_biUnion fun j _ => (piece_compact j).isClosed)
  have hLs : L ⊆ mix X A J := union_subset_union_right _ (biUnion_mono inter_subset_left fun _ _ => Subset.rfl)
  apply hLs
  rw [← hL.closure_eq]
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx (min ε (δ/2)) (lt_min hε (by linarith))
  refine ⟨y, ?_, hxy.trans_le (min_le_left _ _)⟩
  rcases hy with hy | hy
  · exact .inl hy
  obtain ⟨j, hj, hy⟩ := mem_iUnion₂.1 hy
  refine .inr (mem_iUnion₂.2 ⟨j, ⟨hj, ?_⟩, hy⟩)
  obtain ⟨c, a, h, hr⟩ := hJ j hj
  refine ⟨by rw [h.1]; rfl, ?_⟩
  by_contra hc
  have h1 : branchPoint X.branch a (bef X.branch a c.time) ∈ X.map j '' Metric.closedBall 0 1 := by
    rw [map_split, h.rim hg hR]
    exact .inr (mem_image_of_mem _ ⟨le_rfl, P183.before_le_after _ _ _⟩)
  have h2 := Metric.dist_le_diam_of_mem (piece_compact j).isBounded hy h1
  have h3 : branchPoint X.branch a (bef X.branch a c.time) ∈ K := mem_iUnion.2 ⟨a, mem_image_of_mem _ hr⟩
  refine hB ?_ h3
  rw [Metric.mem_ball, dist_comm]
  have := dist_triangle x y (branchPoint X.branch a (bef X.branch a c.time))
  have h4 := hxy.trans_le (min_le_right _ _)
  linarith [not_le.1 hc]

/-- Pieces hang on their tips. -/
theorem mix_conn (hg : S48.StepGeometry X) {A : Side → Set ℝ} {J : Set ℕ}
    (hJ : ∀ j ∈ J, ∃ c a, Pc X j c a ∧ bef X.branch a c.time ∈ A a) (hR : Rims X) (hA : IsConnected (⋃ a, branchPoint X.branch a '' A a)) :
    IsConnected (mix X A J) := by
  set K : Set ℂ := ⋃ a, branchPoint X.branch a '' A a with hK
  obtain ⟨x₀, hx₀⟩ := hA.nonempty
  refine ⟨⟨x₀, .inl hx₀⟩, isPreconnected_of_forall x₀ ?_⟩
  rintro y (hy | hy)
  · exact ⟨K, subset_union_left, hx₀, hy, hA.isPreconnected⟩
  · obtain ⟨j, hj, hy⟩ := mem_iUnion₂.1 hy
    obtain ⟨c, a, h, hr⟩ := hJ j hj
    have h1 : branchPoint X.branch a (bef X.branch a c.time) ∈ X.map j '' Metric.closedBall 0 1 := by
      rw [map_split, h.rim hg hR]
      exact .inr (mem_image_of_mem _ ⟨le_rfl, P183.before_le_after _ _ _⟩)
    refine ⟨K ∪ X.map j '' Metric.closedBall 0 1, union_subset_union_right _ (subset_iUnion₂_of_subset j hj Subset.rfl), .inl hx₀, .inr hy,
      hA.isPreconnected.union _ (mem_iUnion.2 ⟨a, mem_image_of_mem _ hr⟩) h1 (piece_conn j)⟩

/-- Every point of a mixed set is a position or lies in an open piece. -/
theorem mix_cases (hg : S48.StepGeometry X) (hR : Rims X) {A : Side → Set ℝ} {J : Set ℕ}
    (hJ : ∀ j ∈ J, ∃ c a, Pc X j c a ∧ Icc (bef X.branch a c.time) (aft X.branch a c.time) ⊆ A a) {x : ℂ} (hx : x ∈ mix X A J) :
    (∃ a, ∃ r ∈ A a, x = branchPoint X.branch a r) ∨ ∃ j ∈ J, x ∈ X.map j '' Metric.ball 0 1 := by
  rcases hx with hx | hx
  · obtain ⟨a, r, hr, rfl⟩ := mem_iUnion.1 hx
    exact .inl ⟨a, r, hr, rfl⟩
  · obtain ⟨j, hj, hx⟩ := mem_iUnion₂.1 hx
    rw [map_split] at hx
    rcases hx with hx | hx
    · exact .inr ⟨j, hj, hx⟩
    · obtain ⟨c, a, h, hs⟩ := hJ j hj
      rw [h.rim hg hR] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      exact .inl ⟨a, r, hs hr, rfl⟩

/-- Two mixed sets are disjoint if their positions have no common point. -/
theorem mix_disjoint (hg : S48.StepGeometry X) (hR : Rims X) {A A' : Side → Set ℝ} {J J' : Set ℕ}
    (hA : ∀ a, A a ⊆ Icc 0 (en X.branch a)) (hA' : ∀ a, A' a ⊆ Icc 0 (en X.branch a))
    (hJ : ∀ j ∈ J, ∃ c a, Pc X j c a ∧ Icc (bef X.branch a c.time) (aft X.branch a c.time) ⊆ A a)
    (hJ' : ∀ j ∈ J', ∃ c a, Pc X j c a ∧ Icc (bef X.branch a c.time) (aft X.branch a c.time) ⊆ A' a)
    (hd : Disjoint J J') (H : ∀ a a', ∀ r ∈ A a, ∀ s ∈ A' a', branchPoint X.branch a r ≠ branchPoint X.branch a' s) :
    Disjoint (mix X A J) (mix X A' J') := by
  refine disjoint_left.2 fun x hx hx' => ?_
  rcases mix_cases hg hR hJ hx with ⟨a, r, hr, rfl⟩ | ⟨j, hj, h⟩
  · rcases mix_cases hg hR hJ' hx' with ⟨a', s, hs, e⟩ | ⟨j', hj', h'⟩
    · exact H a a' r hr s hs e
    · obtain ⟨c, a', hc, -⟩ := hJ' j' hj'
      exact pt_ball hg hc.1 (hA a hr) h'
  · rcases mix_cases hg hR hJ' hx' with ⟨a', s, hs, rfl⟩ | ⟨j', hj', h'⟩
    · obtain ⟨c, a, hc, -⟩ := hJ j hj
      exact pt_ball hg hc.1 (hA' a' hs) h
    · obtain ⟨c, a, hc, -⟩ := hJ j hj
      obtain ⟨c', a', hc', -⟩ := hJ' j' hj'
      exact (hg.2.2.2.2.2.2.2.2.2.2.1 j j' (hd.ne_of_mem hj hj') (by rw [hc.1]; rfl) (by rw [hc'.1]; rfl)).le_bot ⟨h, h'⟩

/-- Positions lie in the closed disc. -/
theorem inside (hg : S48.StepGeometry X) (hR : Rims X) (a : Side) {r : ℝ} (hr : r ∈ Icc 0 (en X.branch a)) :
    branchPoint X.branch a r ∈ Metric.closedBall (0:ℂ) 1 := by
  have hb : LabelInput X.branch := hg.2.2.1
  rcases le_or_gt r 1 with h | h
  · rw [P183.point_le_one hb a hr.1 h]
    exact P489.parent_ball (T := tree X) (ω := none) hg a _
  rcases eq_or_lt_of_le hr.2 with rfl | h'
  · rw [show branchPoint X.branch a (en X.branch a) = _ from P183.point_end hb a]
    exact P489.target_ball (T := tree X) (ω := none) hg
  obtain ⟨t, k1, k2, k3⟩ := P489.exists_time hb.1 (a := a) h.le h'
  by_cases ht : Tip X.branch t a r
  · rw [tip_pt hb ht, ← completedTrunk_before X.branch t k1]
    exact trunk_ball (T := tree X) (ω := none) hg hR t
  · have g1 : bef X.branch a t < r := lt_of_le_of_ne k2 fun h => ht ⟨k1, .inl h.symm⟩
    have g2 : r < aft X.branch a t := lt_of_le_of_ne k3 fun h => ht ⟨k1, .inr h⟩
    obtain ⟨n, c, hc, rfl, c2⟩ := P489.exists_piece (T := tree X) (ω := none) hg (P184.isJump_of_duration (g1.trans g2))
    obtain ⟨a', h3⟩ := pc_exists hg hc
    obtain rfl : a' = a := by
      have := h3.2.side.trans c2
      cases a <;> cases a' <;> first | rfl | exact absurd this (by simp [S07.toBool])
    have h4 : branchPoint X.branch a' r ∈ X.map n '' Metric.sphere 0 1 := by rw [h3.rim hg hR]; exact mem_image_of_mem _ ⟨k2, k3⟩
    obtain ⟨u, hu, hx⟩ := h4
    rw [← hx]
    exact P1491.ext_maps (hg.2.2.2.2.2.2.2.2.2.1 n c h3.1).2.1 (Metric.sphere_subset_closedBall hu)

end CriticalFK.P2012
