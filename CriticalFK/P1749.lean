import CriticalFK.P1746
import CriticalFK.P1750Lower
import CriticalFK.P546Plan
import CriticalFK.P546Winding
import CriticalFK.P502Final

/-! P1749: `P546.Gap7`, upper readings (pp. 157-158), without hypotheses. One winding test: no ports, a confinement
between the prototype band and the wider band, separation of the centre from a point outside. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1749
open I01 S17 P546 P1743 P1746 P1750

variable {Ω : Type} [MeasurableSpace Ω]

/-- The winding test of the upper readings. -/
structure UpperTest (C A B : RegionCode) (k₀ : ℕ) : Prop where
  band : pt '' {w : ℂ | 1 ≤ dist w 10 ∧ dist w 10 ≤ 2} ⊆ region C 0
  hole : pt 10 ∈ region A 0
  far : pt 13 ∈ region B 0
  band' : region C (1 / ((k₀ : ℝ) + 1)) ⊆ pt '' {w : ℂ | 95/100 ≤ dist w 10 ∧ dist w 10 ≤ 205/100}
  hole' : region A (1 / ((k₀ : ℝ) + 1)) ⊆ pt '' {w : ℂ | -1 ≤ dist w 10 ∧ dist w 10 ≤ 1/2}
  far' : region B (1 / ((k₀ : ℝ) + 1)) ⊆ pt '' {w : ℂ | 5/2 ≤ dist w 10 ∧ dist w 10 ≤ 4}

theorem dist_far : dist (13 : ℂ) 10 = 3 := by rw [dist_eq_norm]; norm_num

theorem exists_upperTest : ∃ C A B k₀, UpperTest C A B k₀ := by
  obtain ⟨C, k1, h1, h1'⟩ := P557.code_between (a := 1) (b := 2) (a' := 95/100) (b' := 205/100) (by norm_num) (by norm_num)
  obtain ⟨A, k2, h2, h2'⟩ := P557.code_between (a := 0) (b := 0) (a' := -1) (b' := 1/2) (by norm_num) (by norm_num)
  obtain ⟨B, k3, h3, h3'⟩ := P557.code_between (a := 3) (b := 3) (a' := 5/2) (b' := 4) (by norm_num) (by norm_num)
  refine ⟨C, A, B, max k1 (max k2 k3), h1, h2 ⟨10, by simp, rfl⟩, h3 ⟨13, by simp [dist_far], rfl⟩,
    (h1' _ (by omega)).trans ?_, (h2' _ (by omega)).trans ?_, (h3' _ (by omega)).trans ?_⟩ <;>
  exact image_mono fun w hw => ⟨hw.1.le, hw.2.le⟩

variable {C A B : RegionCode} {k₀ : ℕ}

theorem UpperTest.support (h : UpperTest C A B k₀) : testSupport (windingTest C A B) ⊆ trialBand := by
  refine (iInter_subset _ k₀).trans (closure_minimal (fun w hw => ?_) (P557.norm_ring_compact (3/5) (9/2)).isClosed)
  have h1 : pt w ∈ region C (1 / ((k₀ : ℝ) + 1)) := by
    have : pt w ∈ (tests (windingTest C A B) k₀).confinement := hw
    rwa [tests, windingTest_code] at this
  have h2 := P557.pt_mem_image.1 (h.band' h1)
  exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

/-- Every winding of the prototype band is read by the test, at every slack. -/
theorem UpperTest.val_le (h : UpperTest C A B k₀) {x : OrdinaryData Ω} {ξ : ℝ} {i : ℤ}
    (hpu : (x.passage ξ i).PositiveUnits) (ω : Ω) (j k : ℕ) :
    val x ξ i ω j (windingTest C A B) k ≤ normalizedWinding (x.passage ξ i) shellGeometry prototypeShell j ω := by
  have hk : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
  have hden := ENNReal.ofReal_pos.2 (hpu j)
  rw [normalizedWinding, ENNReal.le_div_iff_mul_le (Or.inl hden.ne') (Or.inl ENNReal.ofReal_ne_top)]
  refine le_iInf fun w => le_iInf fun hw => le_iInf fun hW => ?_
  rw [← ENNReal.le_div_iff_mul_le (Or.inl hden.ne') (Or.inl ENNReal.ofReal_ne_top)]
  have hav : walkAvailable (x.finite i j ω).2.1 w prototypeChart := hw
  have hp : ∀ t : unitInterval, walkPoint (x.finite i j ω).2.1 w t = pt ((x.passage ξ i).draw ω j w t) :=
    fun t => (draw_point hav t).symm
  have hread : w ∈ (x.observations ξ i ω).test j (windingTest C A B) k := by
    refine ⟨hav.1, (windingTest_reads C A B k _).2 ⟨?_, encloses_of_surrounds hp hW (a := 10) (b := 13) ?_ ?_
      (P571.region_mono A hk h.hole) (P571.region_mono B hk h.far)⟩⟩
    · rintro _ ⟨t, ht, rfl⟩
      have hb := hW.2.2.2.1 ⟨t, ht⟩
      simp only [shellGeometry, prototypeShell, mul_one] at hb
      exact P571.region_mono C hk (h.band ⟨_, ⟨hb.1.le, hb.2.le⟩, (hp ⟨t, ht⟩).symm⟩)
    · norm_num [shellGeometry, prototypeShell]
    · norm_num [shellGeometry, prototypeShell, dist_far]
  refine (iInf_le (fun w : (x.observations ξ i ω).test j (windingTest C A B) k =>
    (x.observations ξ i ω).cost j (windingTest C A B) w.val) ⟨w, hread⟩).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (hpu j)]
  exact le_rfl

/-- Prototype side: a profile above K₀ excludes cheap circuits, also at infinitely many scales only. -/
theorem UpperTest.excludes (h : UpperTest C A B k₀) {x : OrdinaryData Ω} {ξ : ℝ} {i : ℤ}
    (hpu : (x.passage ξ i).PositiveUnits) {ω : Ω} {K₀ : ℝ}
    (hK : ENNReal.ofReal K₀ < prof x ξ i ω (windingTest C A B)) :
    ω ∉ UpperPrototype (x.passage ξ) shellGeometry prototypeShell K₀ i := by
  intro hω
  have h1 : liminf (fun j => normalizedWinding (x.passage ξ i) shellGeometry prototypeShell j ω) atTop ≤
    ENNReal.ofReal K₀ := hω
  have h2 : prof x ξ i ω (windingTest C A B) ≤
      liminf (fun j => normalizedWinding (x.passage ξ i) shellGeometry prototypeShell j ω) atTop :=
    iSup_le fun k => liminf_le_liminf (Eventually.of_forall fun j => h.val_le hpu ω j k)
  exact absurd (h2.trans h1) (not_le.2 hK)

/-- A region which contains the image of a small region, inside an open set. -/
theorem moved_region {z r : ℂ} {c : RegionCode} {k : ℕ} {S U : Set ℂ} (hS : IsCompact S) (hU : IsOpen U)
    (h : region c (1 / ((k : ℝ) + 1)) ⊆ pt '' S) (hSU : ∀ w ∈ S, z + r * w ∈ U) :
    ∃ (c' : RegionCode) (l : ℕ), RegionInto z r c c' ∧ ∀ m : ℕ, l ≤ m → region c' (1 / ((m : ℝ) + 1)) ⊆ pt '' U := by
  have hφ : Continuous fun w : ℂ => (pt (z + r * w) : ST1.Sphere) := OnePoint.continuous_coe.comp (by fun_prop)
  obtain ⟨c', l, h1, h2⟩ := P571.exists_code (hS.image hφ) (OnePoint.isOpenEmbedding_coe.isOpenMap _ hU)
    (by rintro _ ⟨w, hw, rfl⟩; exact ⟨_, hSU w hw, rfl⟩)
  exact ⟨c', l, ⟨k, fun w hw => h1 ⟨w, P557.pt_mem_image.1 (h hw), rfl⟩⟩, h2⟩

theorem moved_dist (e : S15.GridCode) (w : ℂ) :
    dist ((actualShell e).center - (actualShell e).radius * 10 + (actualShell e).radius * w) (actualShell e).center =
      (actualShell e).radius * dist w 10 := by
  rw [show w = 10 + (w - 10) by ring, shell_chart, chart_center]
  simp [dist_eq_norm]

/-- Shell side: a small moved profile gives cheap simple circuits in the wide band, at all large scales. -/
theorem UpperTest.shell (h : UpperTest C A B k₀) {x : OrdinaryData Ω} {ξ : ℝ} (hE : Splicing (x.passage ξ 0))
    (hpu : (x.passage ξ 0).PositiveUnits) {ω : Ω} (hlim : Limits x ξ 0 ω) {K₀ : ℝ} (hK₀ : 0 < K₀) {e : S15.GridCode}
    (he : Clear prototypeChart.1 e)
    (hK : movedTest ((actualShell e).center - (actualShell e).radius * 10) (actualShell e).radius
      (prof x ξ 0 ω) (windingTest C A B) / ENNReal.ofReal (S18.weight ξ (actualShell e).label) ≤ ENNReal.ofReal K₀) :
    UpperShell (x.passage ξ 0) ω wideGeometry (actualShell e) K₀ ξ := by
  intro ε hε
  have hu := P1746.weight_pos ξ (actualShell e).label
  have hr := radius_pos e
  set s := actualShell e with hs
  set u := S18.weight ξ s.label
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hu).ne' ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul hK₀.le] at hK
  have hcont : Continuous fun v : ℂ => dist v s.center := continuous_id.dist continuous_const
  obtain ⟨C', l1, i1, j1⟩ := moved_region (z := s.center - s.radius * 10) (r := s.radius)
    (U := {v | 9/10 * s.radius < dist v s.center ∧ dist v s.center < 21/10 * s.radius})
    (P557.norm_ring_compact _ _) ((isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)) h.band'
    (fun w hw => by
      change _ < dist _ _ ∧ dist _ _ < _
      rw [moved_dist]; constructor <;> nlinarith [hw.1, hw.2])
  obtain ⟨A', l2, i2, j2⟩ := moved_region (z := s.center - s.radius * 10) (r := s.radius)
    (U := Metric.ball s.center (9/10 * s.radius)) (P557.norm_ring_compact _ _) Metric.isOpen_ball h.hole'
    (fun w hw => by
      rw [Metric.mem_ball, moved_dist]; nlinarith [hw.2])
  obtain ⟨B', l3, i3, j3⟩ := moved_region (z := s.center - s.radius * 10) (r := s.radius)
    (U := (Metric.closedBall s.center (21/10 * s.radius))ᶜ) (P557.norm_ring_compact _ _)
    Metric.isClosed_closedBall.isOpen_compl h.far'
    (fun w hw => by
      rw [mem_compl_iff, Metric.mem_closedBall, moved_dist, not_le]; nlinarith [hw.1])
  set l := max l1 (max l2 l3)
  have hinto : TestInto (s.center - s.radius * 10) s.radius (testCode (windingTest C A B))
      (testCode (windingTest C' A' B')) := by
    rw [windingTest_code, windingTest_code]
    exact ⟨.nil, i1, .cons ⟨rfl, rfl, i2⟩ (.cons ⟨rfl, rfl, i3⟩ .nil)⟩
  have hlt : liminf (fun j => val x ξ 0 ω j (windingTest C' A' B') l) atTop < ENNReal.ofReal (K₀ * u + ε) :=
    (((lim_le_prof x ξ 0 ω _ l).trans (le_iSup₂_of_le (windingTest C' A' B') hinto le_rfl)).trans hK).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  filter_upwards [(hlim (windingTest C' A' B') l).eventually (gt_mem_nhds hlt)] with j hj
  obtain ⟨⟨w, hwv, hwr⟩, hwc⟩ := iInf_lt_iff.1 hj
  obtain ⟨hC, hAB⟩ := (windingTest_reads C' A' B' l _).1 hwr
  have hring : ∀ t : unitInterval, walkPoint (x.finite 0 j ω).2.1 w t ∈
      pt '' {v | 9/10 * s.radius < dist v s.center ∧ dist v s.center < 21/10 * s.radius} :=
    fun t => j1 l (by omega) (hC ⟨t, t.2, rfl⟩)
  have hav : walkAvailable (x.finite 0 j ω).2.1 w prototypeChart := available_of hwv fun t => by
    obtain ⟨v, hv, hvt⟩ := hring t
    exact ⟨⟨v, he (Metric.mem_closedBall.2 (by nlinarith [hv.2]))⟩, hvt⟩
  have hp : ∀ t : unitInterval, walkPoint (x.finite 0 j ω).2.1 w t = pt ((x.passage ξ 0).draw ω j w t) :=
    fun t => (draw_point hav t).symm
  have hW : Winds wideGeometry s ((x.passage ξ 0).draw ω j w) := by
    refine surrounds_of_encloses hp (by change 0 < 9/10 * s.radius; positivity)
      (by change 9/10 * s.radius < 21/10 * s.radius; nlinarith) (fun t => ?_) (j2 l (by omega)) ?_ hAB
    · have := hring t
      rw [hp] at this
      exact P557.pt_mem_image.1 this
    · refine Set.disjoint_left.2 fun y hy hy' => ?_
      obtain ⟨v, hv, rfl⟩ := j3 l (by omega) hy
      exact hv (P557.pt_mem_image.1 hy')
  obtain ⟨v, v1, v2, v3, -, v5⟩ := hE.2.2.2 ω j w wideGeometry s hav hW
  refine ⟨v, v1, v2, v3, le_trans ?_ hwc.le⟩
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by exact_mod_cast v5) (hpu j).le)

/-- **`P546.Gap7`**, without hypotheses. -/
theorem Gap7_of : CriticalFK.P546.Gap7 := by
  intro ξ _ K₀ hK₀
  obtain ⟨C, A, B, k₀, hT⟩ := exists_upperTest
  have hs := supportCoordinate_exact trialBand _ hT.support
  refine ⟨{R | ENNReal.ofReal K₀ < R.2.1 (windingTest C A B)}, measurableSet_lt measurable_const
    ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)), fun Ω _ x hx => ⟨fun i => ?_, ?_⟩⟩
  · refine Eventually.of_forall fun ω hR => ?_
    have hR' : ENNReal.ofReal K₀ < prof x ξ i ω.1 (supportCoordinate trialBand (windingTest C A B)) := hR
    rw [hs] at hR'
    exact hT.excludes (P546.units hx ξ i) hR'
  · have hl : ∀ᵐ ω ∂x.law, Limits x ξ 0 ω := by
      filter_upwards [hx.2.2.2.2.2.2.2.2.2.2 ξ] with ω h using h 0
    filter_upwards [extension_ae hx hl] with ω hω c hc hR
    have hR' := not_lt.1 hR
    change movedTest _ _ (prof x ξ 0 ω.1) (supportCoordinate trialBand (windingTest C A B)) / _ ≤ _ at hR'
    rw [hs] at hR'
    exact hT.shell (P546.splicing P502.PrimalReaders_of x ξ 0) (P546.units hx ξ 0) hω hK₀ hc hR'

#print axioms Gap7_of
end CriticalFK.P1749
