import CriticalFK.P566Core
import CriticalFK.P705Walls

/-! P1466: a whole wall around the annular buffer of the prototype surrounds the closed ball of radius 4 around the
centre 10, since the complement of a Jordan disk is connected. This ball is one of the protected balls. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1466
open I01 P566

def hull : Set ℂ := Metric.closedBall 10 4

theorem hull_compact : IsCompact hull := isCompact_closedBall _ _

theorem buffer_image : Subtype.val '' buffer =
    {z : ℂ | z ∈ prototypeChart.1 ∧ 3 / 4 < dist z 10 ∧ dist z 10 < 4} := by
  ext z
  simp only [buffer, S17.buffer, shellGeometry, prototypeShell, mem_image, mem_preimage, mem_ofPred_eq]
  constructor
  · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
    exact ⟨w.2, by norm_num at h1 ⊢; linarith, by simpa using h2⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨⟨z, h0⟩, ⟨by norm_num at h1 ⊢; linarith, by simpa using h2⟩, rfl⟩

theorem mem_chart {z : ℂ} (h : dist z 10 < 9) : z ∈ prototypeChart.1 := by
  have h0 : z ≠ 0 := by rintro rfl; norm_num [dist_eq_norm] at h
  have h1 : z ≠ 1 := by
    rintro rfl
    rw [dist_eq_norm, show (1 : ℂ) - 10 = ((-9 : ℝ) : ℂ) by push_cast; norm_num, Complex.norm_real] at h
    norm_num at h
  have h2 : (S01.sampledPlaneWindow : Set ℂ) = ({0, 1} : Set ℂ)ᶜ := by
    change interior _ = _
    exact (Set.toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl.interior_eq
  change z ∈ (S01.sampledPlaneWindow : Set ℂ)
  rw [h2]
  simp [h0, h1]

theorem buffer_subset_hull : Subtype.val '' buffer ⊆ hull := by
  rw [buffer_image]
  exact fun z hz => hz.2.2.le

theorem closure_buffer_subset_hull : Subtype.val '' closure buffer ⊆ hull :=
  (image_closure_subset_closure_image continuous_subtype_val).trans
    (closure_minimal buffer_subset_hull Metric.isClosed_closedBall)

/-- The outer circle is within every positive distance of the buffer. -/
theorem sphere_near {z : ℂ} (hz : dist z 10 = 4) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x ∈ Subtype.val '' buffer, z ∈ Metric.closedBall x δ := by
  let t : ℝ := min (δ / 4) (1 / 2)
  have ht : 0 < t := by positivity
  have ht2 : t ≤ 1 / 2 := min_le_right _ _
  have ht1 : 4 * t ≤ δ := by have := min_le_left (δ / 4) (1 / 2 : ℝ); change t ≤ _ at this; linarith
  have hz' : ‖z - 10‖ = 4 := by rw [← dist_eq_norm]; exact hz
  let x : ℂ := 10 + ((1 - t : ℝ) : ℂ) * (z - 10)
  have hx : dist x 10 = (1 - t) * 4 := by
    rw [dist_eq_norm, show x - 10 = ((1 - t : ℝ) : ℂ) * (z - 10) by simp only [x]; ring, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), hz']
  refine ⟨x, ?_, ?_⟩
  · rw [buffer_image]
    exact ⟨mem_chart (by rw [hx]; linarith), by rw [hx]; linarith, by rw [hx]; linarith⟩
  · rw [Metric.mem_closedBall, dist_eq_norm, show z - x = ((t : ℝ) : ℂ) * (z - 10) by simp only [x]; push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, hz']
    linarith

/-- An open side of a wall which contains the circle and is bounded contains the ball. -/
theorem hull_in_side {W : S10.Wall} (hW : W.Valid) (s : Side) (hp : pole ∉ closure (W.side s))
    (hc : ∀ z : ℂ, dist z 10 = 4 → pt z ∈ W.side s) : pt '' hull ⊆ W.side s := by
  have hconn : IsPreconnected (W.side s)ᶜ := by
    have h := P209.wall_sides hW
    obtain ⟨A, B, hAB, hA⟩ : ∃ A B, P209.TwoSides W.loop.trace A B ∧ W.side s = A := by
      cases s
      · exact ⟨_, _, h, rfl⟩
      · exact ⟨_, _, h.symm, rfl⟩
    rw [hA]
    have e : Aᶜ = B ∪ W.loop.trace := by
      have hu := hAB.union
      have hd := hAB.disj
      ext x
      have h1 : x ∈ A ∪ B ↔ x ∉ W.loop.trace := by rw [hu]; rfl
      have h2 : ¬ (x ∈ A ∧ x ∈ B) := fun h => disjoint_left.1 hd h.1 h.2
      simp only [mem_union, mem_compl_iff] at h1 ⊢
      tauto
    rw [e]
    exact hAB.connB.isPreconnected.subset_closure subset_union_left (union_subset subset_closure hAB.clB)
  rintro _ ⟨z, hz, rfl⟩
  by_contra hn
  have hz4 : dist z 10 < 4 := lt_of_le_of_ne hz fun h => hn (hc z h)
  have hU : IsOpen (pt '' Metric.ball (10 : ℂ) 4 : Set Sph) := OnePoint.isOpenMap_coe _ Metric.isOpen_ball
  have hV : IsOpen (pt '' Metric.closedBall (10 : ℂ) 4 : Set Sph)ᶜ :=
    ((isCompact_closedBall (10 : ℂ) 4).image OnePoint.continuous_coe).isClosed.isOpen_compl
  obtain ⟨y, -, hy1, hy2⟩ := hconn _ _ hU hV (by
    intro y hy
    by_cases h : y ∈ (pt '' Metric.closedBall (10 : ℂ) 4 : Set Sph)
    · obtain ⟨w, hw, rfl⟩ := h
      exact Or.inl ⟨w, lt_of_le_of_ne hw fun h => hy (hc w h), rfl⟩
    · exact Or.inr h) ⟨pt z, hn, z, hz4, rfl⟩ ⟨pole, fun h => hp (subset_closure h), by
      rintro ⟨w, -, hw⟩
      exact OnePoint.coe_ne_infty w hw⟩
  exact hy2 (image_mono Metric.ball_subset_closedBall hy1)

/-- The same wall goes around the buffer and around the ball. -/
theorem wall_iff {F : PlaneField × S10.AuxiliaryField} {U : Window} {W : S10.Wall} {side : Bool} :
    S16.WholeWallAround F (Subtype.val '' buffer) U W side ↔ S16.WholeWallAround F hull U W side := by
  constructor
  · rintro ⟨h1, h2, h3, h4, δ, hδ, h5⟩
    have hin := hull_in_side h2 _ h3 fun z hz => by
      obtain ⟨x, hx, hzx⟩ := sphere_near hz hδ
      exact h5 x hx ⟨z, hzx, rfl⟩
    obtain ⟨ε, hε, h6⟩ := hull_compact.exists_cthickening_subset_open
      ((P706.side_open_all W _).preimage OnePoint.continuous_coe) (image_subset_iff.1 hin)
    exact ⟨h1, h2, h3, h4, ε, hε, fun x hx =>
      image_subset_iff.2 ((Metric.closedBall_subset_cthickening hx ε).trans h6)⟩
  · rintro ⟨h1, h2, h3, h4, δ, hδ, h5⟩
    exact ⟨h1, h2, h3, h4, δ, hδ, fun x hx => h5 x (buffer_subset_hull hx)⟩

theorem determined_eq (R : ℝ) : determined R = {F | P705.Enclosed hull (ball R) F} := by
  ext F
  simp only [determined, P705.Enclosed, mem_ofPred_eq, wall_iff]

/-- The number of the ball among the protected balls. -/
def hullCode : ℕ := Encodable.encode ((10,0,4) : RationalBall)

theorem protected_hull : protectedBall hullCode = hull := by
  simp [protectedBall, protectedBallCode, hullCode, hull]

/-- Reading a test in the buffer is reading it in the ball. -/
theorem coordinate_hull (q : ℕ) : supportCoordinate hull (supportCoordinate (Subtype.val '' buffer) q) =
    supportCoordinate (Subtype.val '' buffer) q := by
  by_cases h : testSupport q ⊆ Subtype.val '' buffer
  · rw [supportCoordinate_exact _ q h, supportCoordinate_exact _ q (h.trans buffer_subset_hull)]
  · have e : supportCoordinate (Subtype.val '' buffer) q = emptyTestIndex := by simp [supportCoordinate, h]
    rw [e]
    simp [supportCoordinate]

end CriticalFK.P1466
