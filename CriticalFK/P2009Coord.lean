import CriticalFK.P2009Circle

/-! P2009: small round disks in the two coordinates of the sphere. -/
noncomputable section
open Set Filter Topology Metric
open scoped Real
namespace CriticalFK.P2009
open ST1 IGBlueprint

/-- The inverse of a coordinate. -/
def emb (b : Bool) (w : ℂ) : Sphere := if b then invert (pt w) else pt w

theorem emb_cont (b : Bool) : Continuous (emb b) := by
  cases b
  · exact OnePoint.continuous_coe
  · exact Lib.SphereTopology.continuous_invert.comp OnePoint.continuous_coe

theorem coord_emb (b : Bool) (w : ℂ) : sphereCoordinate b (emb b w) = w := by
  cases b
  · rfl
  · change sphereCoordinate true (invert (pt w)) = w
    rw [P266.coordinate_true', Lib.SphereTopology.invert_invert]; rfl

theorem emb_dom (b : Bool) (w : ℂ) : emb b w ∈ sphereChartDomain b := by
  cases b
  · exact OnePoint.coe_ne_infty w
  · intro h
    have h1 : invert (pt w) = pt 0 := h
    have h2 := congrArg invert h1
    rw [Lib.SphereTopology.invert_invert] at h2
    have h3 : invert (pt 0) = pole := by change (if (0:ℂ) = 0 then pole else _) = _; rw [ite_eq_left rfl]
    rw [h3] at h2
    exact OnePoint.coe_ne_infty w h2

theorem emb_coord {b : Bool} {y : Sphere} (h : y ∈ sphereChartDomain b) : emb b (sphereCoordinate b y) = y :=
  coord_inj (emb_dom b _) h (coord_emb b _)

theorem coord_pick (x : Sphere) : ∃ b, x ∈ sphereChartDomain b ∧ ‖sphereCoordinate b x‖ ≤ 1 := by
  induction x using OnePoint.rec with
  | infty => exact ⟨true, OnePoint.infty_ne_coe _, by change ‖(0:ℂ)‖ ≤ 1; simp⟩
  | coe w =>
    by_cases h : ‖w‖ ≤ 1
    · exact ⟨false, OnePoint.coe_ne_infty w, h⟩
    · refine ⟨true, fun h0 => h ?_, ?_⟩
      · have : w = 0 := OnePoint.coe_injective h0
        rw [this]; simp
      · change ‖w⁻¹‖ ≤ 1
        rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_le.1 h).le

/-- Points near a point of the unit disk of a coordinate are near in the coordinate. -/
theorem near_coord {η : ℝ} (hη : 0 < η) : ∃ ε > 0, ∀ b, ∀ x ∈ sphereChartDomain b, ‖sphereCoordinate b x‖ ≤ 1 → ∀ y, dist x y < ε →
    y ∈ sphereChartDomain b ∧ ‖sphereCoordinate b y - sphereCoordinate b x‖ < η := by
  have key : ∀ b, ∃ ε > 0, ∀ x ∈ sphereChartDomain b, ‖sphereCoordinate b x‖ ≤ 1 → ∀ y, dist x y < ε →
      y ∈ sphereChartDomain b ∧ ‖sphereCoordinate b y - sphereCoordinate b x‖ < η := by
    intro b
    have hK : IsCompact (emb b '' closedBall 0 1) := (isCompact_closedBall _ _).image (emb_cont b)
    obtain ⟨δ, hδ, h1⟩ := hK.exists_thickening_subset_open (isOpen_dom b) (by rintro _ ⟨w, -, rfl⟩; exact emb_dom b w)
    have h2 := hK.uniformContinuousAt_of_continuousAt (sphereCoordinate b) (by rintro _ ⟨w, -, rfl⟩; exact coord_cont (emb_dom b w))
      (Metric.dist_mem_uniformity hη)
    obtain ⟨δ', hδ', h3⟩ := Metric.mem_uniformity_dist.1 h2
    refine ⟨min δ δ', lt_min hδ hδ', fun x hx hx1 y hxy => ?_⟩
    have hxK : x ∈ emb b '' closedBall 0 1 := ⟨_, by simpa using hx1, emb_coord hx⟩
    refine ⟨h1 (mem_thickening_iff.2 ⟨x, hxK, by rw [dist_comm]; exact hxy.trans_le (min_le_left _ _)⟩), ?_⟩
    have h4 := h3 (hxy.trans_le (min_le_right _ _)) hxK
    rw [← dist_eq_norm, dist_comm]; exact h4
  obtain ⟨ε, hε, h1⟩ := key false
  obtain ⟨ε', hε', h2⟩ := key true
  refine ⟨min ε ε', lt_min hε hε', fun b x hx hx1 y hxy => ?_⟩
  cases b
  · exact h1 x hx hx1 y (hxy.trans_le (min_le_left _ _))
  · exact h2 x hx hx1 y (hxy.trans_le (min_le_right _ _))

/-- Small disks of the coordinates are small. -/
theorem far_coord {ε : ℝ} (hε : 0 < ε) : ∃ ρ > 0, ∀ (b : Bool) (ζ : ℂ), ‖ζ‖ ≤ 1 → ∀ x ∈ sphereChartDomain b, ∀ y ∈ sphereChartDomain b,
    ‖sphereCoordinate b x - ζ‖ ≤ ρ → ‖sphereCoordinate b y - ζ‖ ≤ ρ → dist x y < ε := by
  have key : ∀ b, ∃ ρ > 0, ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ∀ x ∈ sphereChartDomain b, ∀ y ∈ sphereChartDomain b,
      ‖sphereCoordinate b x - ζ‖ ≤ ρ → ‖sphereCoordinate b y - ζ‖ ≤ ρ → dist x y < ε := by
    intro b
    obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.1 ((isCompact_closedBall (0:ℂ) 2).uniformContinuousOn_of_continuous (emb_cont b).continuousOn) ε hε
    refine ⟨min 1 (δ/3), by positivity, fun ζ hζ x hx y hy h2 h3 => ?_⟩
    have big : ∀ w : ℂ, ‖w - ζ‖ ≤ min 1 (δ/3) → w ∈ closedBall (0:ℂ) 2 := fun w hw => by
      rw [mem_closedBall_zero_iff]
      have := norm_add_le (w - ζ) ζ
      rw [sub_add_cancel] at this
      linarith [min_le_left 1 (δ/3)]
    have h4 := h1 _ (big _ h2) _ (big _ h3) (by
      have := dist_triangle_right (sphereCoordinate b x) (sphereCoordinate b y) ζ
      rw [dist_eq_norm _ ζ, dist_eq_norm _ ζ] at this
      linarith [min_le_right 1 (δ/3)])
    rwa [emb_coord hx, emb_coord hy] at h4
  obtain ⟨ε, hε, h1⟩ := key false
  obtain ⟨ε', hε', h2⟩ := key true
  refine ⟨min ε ε', lt_min hε hε', fun b ζ hζ x hx y hy h3 h4 => ?_⟩
  cases b
  · exact h1 ζ hζ x hx y hy (h3.trans (min_le_left _ _)) (h4.trans (min_le_left _ _))
  · exact h2 ζ hζ x hx y hy (h3.trans (min_le_right _ _)) (h4.trans (min_le_right _ _))

/-- The closed disk, the circle. -/
theorem disk_closed (b : Bool) (ζ : ℂ) (r : ℝ) : IsClosed {y | y ∈ sphereChartDomain b ∧ ‖sphereCoordinate b y - ζ‖ ≤ r} := by
  have : {y | y ∈ sphereChartDomain b ∧ ‖sphereCoordinate b y - ζ‖ ≤ r} = emb b '' closedBall ζ r := by
    ext y
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨_, by rwa [mem_closedBall, dist_eq_norm], emb_coord h1⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨emb_dom b w, by rwa [coord_emb, ← dist_eq_norm]⟩
  rw [this]
  exact ((isCompact_closedBall _ _).image (emb_cont b)).isClosed

theorem disk_open (b : Bool) (ζ : ℂ) (r : ℝ) : IsOpen {y | y ∈ sphereChartDomain b ∧ ‖sphereCoordinate b y - ζ‖ < r} := by
  have h1 : ContinuousOn (sphereCoordinate b) (sphereChartDomain b) := fun y hy => (coord_cont hy).continuousWithinAt
  have := h1.isOpen_inter_preimage (isOpen_dom b) (isOpen_ball (x := ζ) (ε := r))
  convert this using 1
  ext y; simp only [mem_inter_iff, mem_preimage, mem_ball, dist_eq_norm]; rfl

theorem circle_closed (b : Bool) (ζ : ℂ) (r : ℝ) : IsClosed {y | y ∈ sphereChartDomain b ∧ ‖sphereCoordinate b y - ζ‖ = r} := by
  have := (disk_closed b ζ r).inter (disk_open b ζ r).isClosed_compl
  convert this using 1
  ext y
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.le⟩, fun h3 => h3.2.ne h2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, le_antisymm h2 (not_lt.1 fun h4 => h3 ⟨h1, h4⟩)⟩

/-- A connected set with points inside and outside meets the circle. -/
theorem crosses {X : Type*} [TopologicalSpace X] {P : Set X} (hP : IsPreconnected P) {a : X → Sphere} (ha : ContinuousOn a P) {b : Bool} {ζ : ℂ} {r : ℝ}
    {x y : X} (hx : x ∈ P) (hy : y ∈ P) (hx' : a x ∈ sphereChartDomain b ∧ ‖sphereCoordinate b (a x) - ζ‖ < r)
    (hy' : ¬ (a y ∈ sphereChartDomain b ∧ ‖sphereCoordinate b (a y) - ζ‖ ≤ r)) :
    ∃ z ∈ P, a z ∈ sphereChartDomain b ∧ ‖sphereCoordinate b (a z) - ζ‖ = r := by
  by_contra hcon
  push Not at hcon
  have h1 := (hP.image a ha).subset_left_of_subset_union (disk_open b ζ r) (disk_closed b ζ r).isOpen_compl
    (disjoint_left.2 fun z h1 h2 => h2 ⟨h1.1, h1.2.le⟩) (by
      rintro _ ⟨z, hz, rfl⟩
      by_cases h2 : a z ∈ sphereChartDomain b ∧ ‖sphereCoordinate b (a z) - ζ‖ ≤ r
      · exact .inl ⟨h2.1, lt_of_le_of_ne h2.2 (hcon z hz h2.1)⟩
      · exact .inr h2) ⟨a x, mem_image_of_mem a hx, hx'⟩
  have h2 := h1 (mem_image_of_mem a hy)
  exact hy' ⟨h2.1, h2.2.le⟩

end CriticalFK.P2009
#print axioms CriticalFK.P2009.near_coord
#print axioms CriticalFK.P2009.far_coord
#print axioms CriticalFK.P2009.crosses
