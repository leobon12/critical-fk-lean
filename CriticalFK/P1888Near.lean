import CriticalFK.P1869Defs
import CriticalFK.P1867Central
import CriticalFK.P1830Near
import CriticalFK.P1480Limit

/-! P1888, one sample: a point of the central ring over the slot o is near to the point with the label o / outer of the limit loop. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1888
open I01 K13 P1869 P1867
open P560 (labelAt)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

/-- In the chart of the marks, by placement. -/
theorem ring_near (S : Seen x.primary ω) {φ : ℝ → Sph} (hφ : Continuous φ) {T : ℕ → Sph}
    (hT : ∀ n, φ (labelAt (x.primary.limit ω).tree [] n) = T n)
    (hG : ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ y ∈ spotAt x j ω n, dist y (T n) < ε) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ o < (centralPanel (x.primary.finite j ω)).outer, ∀ z ∈ (centralPanel (x.primary.finite j ω)).slice o (o + 1),
      dist (frame (x.sphere ω).1 (x.primary.placement ω j z)) (φ ((o : ℝ) / (centralPanel (x.primary.finite j ω)).outer)) < ε := by
  have H := S.central_run
  set ρ := (x.primary.limit ω).perimeter []
  have hρ := H.pos
  obtain ⟨δ, hδ, u1⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous
    (hφ.continuousOn (s := Icc (0 : ℝ) 1))) (ε / 3) (by positivity)
  obtain ⟨δ', hδ', u2⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous
    (frame (x.sphere ω).1).continuous) (ε / 3) (by positivity)
  obtain ⟨s, hs, hm⟩ := H.mesh δ' hδ'
  set h := min δ (s / (8 * ρ)) with hh
  have hp : 0 < h := lt_min hδ (by positivity)
  obtain ⟨F, hF1, hF2⟩ := P1480.finite_net (one_pos : (0 : ℝ) < 1) (half_pos hp) (fun n => labelAt (x.primary.limit ω).tree [] n)
    fun c d h1 h2 h3 => H.dense c d h1 h2 h3
  filter_upwards [(Finset.eventually_all F).2 fun n hn => H.entry n (hF1 n hn) (h / 2) (half_pos hp),
    (Finset.eventually_all F).2 fun n _ => hG n (ε / 3) (by positivity), hm, H.outer_top.eventually_gt_atTop 0,
    H.outer.eventually_lt_const (show ρ < 2 * ρ by linarith), H.scale.eventually_gt_atTop (4 / s), H.scale.eventually_gt_atTop 0]
    with j g1 g2 g3 g4 g5 g6 g7 o ho z hz
  set O := ((centralPanel (x.primary.finite j ω)).outer : ℝ) with hO
  have o0 : 0 ≤ (o : ℝ) / O := by positivity
  have o1 : (o : ℝ) / O ≤ 1 := by rw [div_le_one g4, hO]; exact_mod_cast ho.le
  obtain ⟨n, hn, hn'⟩ := hF2 _ ⟨o0, o1⟩
  obtain ⟨o', p1, p2, p3, y, hy⟩ := g1 n hn
  simp only [P1480.turnTo, Bool.false_eq_true, ite_false] at p2
  have d1 : |(o : ℝ) - o'| < h * O := by
    have d0 : |((o : ℝ) - o') / O| < h := by
      rw [sub_div, abs_lt]
      rw [abs_lt] at hn' p2
      constructor <;> linarith [hn'.1, hn'.2, p2.1, p2.2]
    rwa [abs_div, abs_of_pos g4, div_lt_iff₀ g4] at d0
  have d2 : h * O ≤ s * x.primary.scale j / 2 := by
    rw [div_lt_iff₀ g7] at g5
    calc h * O ≤ s / (8 * ρ) * (2 * ρ * x.primary.scale j) := by gcongr; exact min_le_right _ _
      _ = s * x.primary.scale j / 4 := by field_simp; ring
      _ ≤ _ := by have : 0 < s * x.primary.scale j := by positivity
                  linarith
  have d3 : 2 < s * x.primary.scale j / 2 := by rw [div_lt_iff₀ hs] at g6; linarith
  have a1 : dist (x.primary.placement ω j z) (x.primary.placement ω j y) < δ' := by
    refine g3 (min o o') (max o o' + 1) ?_ _ (mem_image_of_mem _ (P1480.slice_mono (min_le_left _ _) (by omega) hz)) _
      (mem_image_of_mem _ (P1480.slice_mono (min_le_right _ _) (by omega) (p3 hy)))
    push_cast
    rcases le_total (o : ℝ) o' with k | k
    · rw [min_eq_left k, max_eq_right k]; rw [abs_of_nonpos (by linarith)] at d1; linarith
    · rw [min_eq_right k, max_eq_left k]; rw [abs_of_nonneg (by linarith)] at d1; linarith
  have a2 := g2 n hn _ (mem_image_of_mem _ (mem_image_of_mem _ hy))
  have hnF := hF1 n hn
  have a3 := u1 _ ⟨hnF.1.le, hnF.2.le⟩ _ ⟨o0, o1⟩ (by
    rw [Real.dist_eq, abs_sub_comm]; exact hn'.trans_le ((half_le_self hp.le).trans (min_le_left _ _)))
  rw [hT] at a3
  linarith [u2 a1, dist_triangle (frame (x.sphere ω).1 (x.primary.placement ω j z)) (frame (x.sphere ω).1 (x.primary.placement ω j y)) (T n),
    dist_triangle (frame (x.sphere ω).1 (x.primary.placement ω j z)) (T n) (φ ((o : ℝ) / O))]

/-- The chart of the marks moves uniformized points to placed ones. -/
theorem surface_point (x : RawSurfaceData Ω) (ω : Ω) (j : ℕ) (q) : surfaceMap .marks x ω j
    (ST4.uniformization (ST1.representative (x.primary.finite j ω).2.1.1.1).1 (x.primary.finite j ω).2.1.1.2 q) =
      frame (x.sphere ω).1 (x.primary.placement ω j q) := by
  have h := P1830.coordinate_eq x ω j (x.primary.placement ω j q)
  rw [Homeomorph.symm_apply_apply] at h
  rw [← h]
  simp [surfaceMap, stageMap, gaugeMap, frame]

/-- The number of letters over the slots below hi. -/
theorem slots_count (S : Seen x.primary ω) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ hi ≤ (centralPanel (x.primary.finite j ω)).outer,
    |((Finset.univ.filter fun i => (centralPanel (x.primary.finite j ω)).baseIndex i < hi).card : ℝ) - 2 * hi| < ε * x.primary.scale j := by
  have hroot : ∀ᶠ j in atTop, ∃ pair, embeddedCut (markedLoop (x.primary.finite j ω)) = some pair := by
    filter_upwards [S.typ.conv.caller []] with j ⟨c, hc, _⟩
    unfold finiteCaller at hc
    obtain ⟨pair, h1, -⟩ := Option.bind_eq_some_iff.mp hc
    exact ⟨pair, h1⟩
  filter_upwards [(S.slice ε hε).1, hroot] with j h ⟨pair, hp⟩ hi hhi
  rw [outer_blue hp] at hhi
  have h1 := h 0 hi (Nat.zero_le _) hhi
  rw [Nat.cast_zero, sub_zero] at h1
  convert h1 using 4
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1
  ext i; simp

end CriticalFK.P1888
#print axioms CriticalFK.P1888.ring_near
#print axioms CriticalFK.P1888.surface_point
#print axioms CriticalFK.P1888.slots_count
