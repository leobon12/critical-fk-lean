import CriticalFK.P2185Land
import CriticalFK.P2137Users
import CriticalFK.P1888Near

/-! P2185, finite maps, part 1: an edge over the outer base o of a ring with O outer bases is near the point o/O of `ringPath`, uniformly in o (`run_near`). As `P1888.ring_near`, for every ring. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2185
open I01 S03 K13 P1867 P2067 P2137
open P560 (labelAt)
open P1480 (turnTo)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {D : Data} {V : S12.Address → Visit}

/-- All edges with the number v are near q. -/
def Close (x : RawSurfaceData Ω) (ω : Ω) (j v : ℕ) (q : ST1.Sphere) (ε : ℝ) : Prop :=
  ∀ a : TutteSide (ST1.representative (x.primary.finite j ω).2.1.1.1), sideNumber a = v → ∀ y ∈ tutteSideTrace _ a, dist (gaugePlacement .marks x ω j y) q < ε

theorem turn_turn (l : Bool) (X : ℝ) : turnTo l (turnTo l X) = X := by cases l <;> simp [turnTo]

theorem turn_mem {l : Bool} {X : ℝ} (h : X ∈ Ioo (0:ℝ) 1) : turnTo l X ∈ Ioo (0:ℝ) 1 := by
  cases l <;> simp only [turnTo, Bool.false_eq_true, ite_false, ite_true] <;> constructor <;> linarith [h.1, h.2]

theorem turn_dense {l : Bool} {f : ℕ → ℝ} (h : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ n, f n ∈ Ioo u v) (u v : ℝ) (h0 : 0 ≤ u) (h1 : u < v) (h2 : v ≤ 1) : ∃ n, turnTo l (f n) ∈ Ioo u v := by
  cases l
  · simpa [turnTo] using h u v h0 h1 h2
  · obtain ⟨n, hn⟩ := h (1 - v) (1 - u) (by linarith) (by linarith) (by linarith)
    exact ⟨n, by simp only [turnTo, ite_true]; constructor <;> linarith [hn.1, hn.2]⟩

theorem run_near (S : P1860.Fit x ω) (T : Toured (surfaceInput x ω) D V) {b : S12.Address} {ρ : ℝ} {R : ∀ j, RingPanel (ST1.representative (x.primary.finite j ω).2.1.1.1)}
    (H : RingRun x.primary ω b (turned (surfaceInput x ω) b) ρ R) (hφ : Continuous (ringPath (surfaceInput x ω) D V b)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ o < (R j).outer, ∀ z ∈ (R j).slice o (o + 1), dist (gaugePlacement .marks x ω j z) (ringPath (surfaceInput x ω) D V b ((o : ℝ) / (R j).outer)) < ε := by
  have hρ := H.pos
  set left := turned (surfaceInput x ω) b with hleft
  obtain ⟨δ, hδ, u1⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous
    (hφ.continuousOn (s := Icc (0 : ℝ) 1))) (ε / 3) (by positivity)
  obtain ⟨δ', hδ', u2⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous
    (frame (x.sphere ω).1).continuous) (ε / 3) (by positivity)
  obtain ⟨s, hs, hm⟩ := H.mesh δ' hδ'
  set h := min δ (s / (8 * ρ)) with hh
  have hp : 0 < h := lt_min hδ (by positivity)
  obtain ⟨F, hF1, hF2⟩ := P1480.finite_net (one_pos : (0 : ℝ) < 1) (half_pos hp) (fun n => turnTo left (labelAt (x.primary.limit ω).tree b n))
    fun c d h1 h2 h3 => turn_dense H.dense c d h1 h2 h3
  have hF1' : ∀ n ∈ F, labelAt (x.primary.limit ω).tree b n ∈ Ioo (0:ℝ) 1 := fun n hn => by
    have := turn_mem (l := left) (hF1 n hn); rwa [turn_turn] at this
  filter_upwards [(Finset.eventually_all F).2 fun n hn => H.entry n (hF1' n hn) (h / 2) (half_pos hp),
    (Finset.eventually_all F).2 fun n _ => edge_near S T H.sign n (ε := ε / 3) (by positivity), hm, H.outer_top.eventually_gt_atTop 0,
    H.outer.eventually_lt_const (show ρ < 2 * ρ by linarith), H.scale.eventually_gt_atTop (4 / s), H.scale.eventually_gt_atTop 0]
    with j g1 g2 g3 g4 g5 g6 g7 o ho z hz
  set O := ((R j).outer : ℝ) with hO
  have o0 : 0 ≤ (o : ℝ) / O := by positivity
  have o1 : (o : ℝ) / O ≤ 1 := by rw [div_le_one g4, hO]; exact_mod_cast ho.le
  obtain ⟨n, hn, hn'⟩ := hF2 _ ⟨o0, o1⟩
  obtain ⟨o', p1, p2, p3, y, hy⟩ := g1 n hn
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
  have a2 := g2 n hn _ hy
  have hnF := hF1 n hn
  have a3 := u1 _ ⟨hnF.1.le, hnF.2.le⟩ _ ⟨o0, o1⟩ (by
    rw [Real.dist_eq, abs_sub_comm]; exact hn'.trans_le ((half_le_self hp.le).trans (min_le_left _ _)))
  have a4 : ringPath (surfaceInput x ω) D V b (turnTo left (labelAt (x.primary.limit ω).tree b n)) = rimAt D V b (labelAt (x.primary.limit ω).tree b n) := by
    change rimAt D V b (turnTo left (turnTo left _)) = _; rw [turn_turn]
  rw [a4] at a3
  have a5 : dist (gaugePlacement .marks x ω j z) (gaugePlacement .marks x ω j y) < ε / 3 := u2 a1
  linarith [dist_triangle4 (gaugePlacement .marks x ω j z) (gaugePlacement .marks x ω j y) (rimAt D V b (labelAt (x.primary.limit ω).tree b n)) (ringPath (surfaceInput x ω) D V b ((o : ℝ) / O))]

/-- **Edges over outer bases near the fraction c are near the point c of the ring.** -/
theorem run_close (S : P1860.Fit x ω) (T : Toured (surfaceInput x ω) D V) {b : S12.Address} {ρ : ℝ} {R : ∀ j, RingPanel (ST1.representative (x.primary.finite j ω).2.1.1.1)}
    (H : RingRun x.primary ω b (turned (surfaceInput x ω) b) ρ R) (hφ : Continuous (ringPath (surfaceInput x ω) D V b)) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ o < (R j).outer, |(o : ℝ) / (R j).outer - c| < δ → ∀ v, P1312.Lies _ ((R j).slice o (o + 1)) v → Close x ω j v (ringPath (surfaceInput x ω) D V b c) ε := by
  obtain ⟨δ, hδ, h1⟩ := Metric.continuous_iff.1 hφ c (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [run_near S T H hφ (half_pos hε)] with j h2 o ho h3 v hv a ha y hy
  have h4 := h2 o ho y (hv a ha hy)
  have h5 := h1 _ (show dist ((o : ℝ) / (R j).outer) c < δ from h3)
  linarith [dist_triangle (gaugePlacement .marks x ω j y) (ringPath (surfaceInput x ω) D V b ((o : ℝ) / (R j).outer)) (ringPath (surfaceInput x ω) D V b c)]

end CriticalFK.P2185
