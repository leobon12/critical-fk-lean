import CriticalFK.P2049Count
import CriticalFK.P2110Arcs
import CriticalFK.P2137Near
import CriticalFK.P1888Links
import CriticalFK.P1856Repair

/-! P2049: far slices of the rings of one address stay apart (`run_apart`). The limit of a ring is the rim of its child, run through by length (`P2067.ringPath`); the rim is run through once (`once`), so by compactness two points
of it whose distance along the rim is at least η have a distance κ > 0 (`rim_far`); and the triangles over the base o of the ring are near the point o/O of the rim, uniformly in o (`run_near`; the proof is that of `P2185.run_near`,
repeated here because the files of P2185 are not finished). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2049
open I01 S03
open K13 (Data Visit frame)
open P1867 (RingRun)
open P2067 (Toured ringPath turned)
open P2137 (Own edge_near rimAt)
open P560 (labelAt)
open P1480 (turnTo)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {D : Data} {V : S12.Address → Visit}

/-- The rim of a caller with its own list is run through once. (`P2110.rim_once`, for both roots too.) -/
theorem once (T : Toured (surfaceInput x ω) D V) {b : S12.Address} (hb : Own (x.primary.limit ω).tree b) : P2110.Once (ringPath (surfaceInput x ω) D V b) := by
  have T' := P2137.tour_of T
  have hw := P2137.newborn T' hb
  have hm := T'.met b
  obtain ⟨s, hs, H⟩ := (T.nice _ hm).disk
  have hf := P231.fits_slot (T.shown.charts _ hm)
  have in' : ∀ t, S04.boundaryLabel (K13.rim D.1 (V b).caller) (V b).touch t ∈ P223.cB := fun t => by
    rw [show P223.cB = closure IGBlueprint.D from rfl, show closure IGBlueprint.D = Metric.closedBall (0 : ℂ) 1 from closure_ball _ one_ne_zero]
    exact P1863.circle_closed (P91.label_mem _ hw.circle t)
  intro c hc c' hc' e
  obtain ⟨n, hn⟩ := P114.label_eq_int hs H hw.circle (hf.2 (in' _) (in' _) e)
  have hn' : |(n : ℝ)| < 1 := by
    rw [← hn, abs_lt]
    unfold P1480.turnTo
    split_ifs <;> constructor <;> linarith [hc.1, hc.2, hc'.1, hc'.2]
  have h0 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hn')
  rw [h0] at hn
  unfold P1480.turnTo at hn
  split_ifs at hn <;> simp at hn <;> linarith

theorem path_cont (T : Toured (surfaceInput x ω) D V) {b : S12.Address} (hb : Own (x.primary.limit ω).tree b) : Continuous (ringPath (surfaceInput x ω) D V b) := by
  have h : Continuous (turnTo (turned (surfaceInput x ω) b)) := by
    unfold P1480.turnTo; split_ifs <;> fun_prop
  exact (P2137.rim_continuous (P2137.tour_of T) hb).comp h

/-- Places which are apart along a simple loop are apart. -/
theorem rim_far {φ : ℝ → ST1.Sphere} (hφ : Continuous φ) (h : P2110.Once φ) {η : ℝ} (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ c ∈ Icc (0 : ℝ) 1, ∀ c' ∈ Icc (0 : ℝ) 1, η ≤ |c - c'| → |c - c'| ≤ 1 - η → κ ≤ dist (φ c) (φ c') := by
  set K : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {p | η ≤ |p.1 - p.2| ∧ |p.1 - p.2| ≤ 1 - η} with hK
  have hd : Continuous fun p : ℝ × ℝ => |p.1 - p.2| := by fun_prop
  have hc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right ((isClosed_le continuous_const hd).inter (isClosed_le hd continuous_const))
  rcases K.eq_empty_or_nonempty with h0 | h0
  · exact ⟨1, one_pos, fun c h1 c' h2 h3 h4 => absurd (show (c, c') ∈ K from ⟨⟨h1, h2⟩, h3, h4⟩) (h0 ▸ notMem_empty _)⟩
  obtain ⟨p, hp, hm⟩ := hc.exists_isMinOn h0 (f := fun p : ℝ × ℝ => dist (φ p.1) (φ p.2)) (by fun_prop)
  refine ⟨_, dist_pos.2 fun e => ?_, fun c h1 c' h2 h3 h4 => hm (show (c, c') ∈ K from ⟨⟨h1, h2⟩, h3, h4⟩)⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  have key : ∀ c ∈ Icc (0 : ℝ) 1, ∀ c' ∈ Icc (0 : ℝ) 1, η ≤ |c - c'| → |c - c'| ≤ 1 - η → c ∉ Ioo (0 : ℝ) 1 → c' ∈ Ioo (0 : ℝ) 1 := by
    intro c h1 c' h2 h3 h4 h5
    have : c = 0 ∨ c = 1 := by
      by_contra hc
      push Not at hc
      exact h5 ⟨lt_of_le_of_ne h1.1 hc.1.symm, lt_of_le_of_ne h1.2 hc.2⟩
    rcases this with rfl | rfl
    · rw [abs_of_nonpos (by linarith [h2.1])] at h3 h4
      constructor <;> linarith
    · rw [abs_of_nonneg (by linarith [h2.2])] at h3 h4
      constructor <;> linarith
  have hne : p.1 ≠ p.2 := fun h => by rw [h, sub_self, abs_zero] at h3; linarith
  by_cases h5 : p.1 ∈ Ioo (0 : ℝ) 1
  · exact hne (h _ h5 _ h2 e)
  · exact hne (h _ (key _ h1 _ h2 h3 h4 h5) _ h1 e.symm).symm

theorem turn_turn (l : Bool) (X : ℝ) : turnTo l (turnTo l X) = X := by cases l <;> simp [turnTo]

theorem turn_mem {l : Bool} {X : ℝ} (h : X ∈ Ioo (0:ℝ) 1) : turnTo l X ∈ Ioo (0:ℝ) 1 := by
  cases l <;> simp only [turnTo, Bool.false_eq_true, ite_false, ite_true] <;> constructor <;> linarith [h.1, h.2]

theorem turn_dense {l : Bool} {f : ℕ → ℝ} (h : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ n, f n ∈ Ioo u v) (u v : ℝ) (h0 : 0 ≤ u) (h1 : u < v) (h2 : v ≤ 1) :
    ∃ n, turnTo l (f n) ∈ Ioo u v := by
  cases l
  · simpa [turnTo] using h u v h0 h1 h2
  · obtain ⟨n, hn⟩ := h (1 - v) (1 - u) (by linarith) (by linarith) (by linarith)
    exact ⟨n, by simp only [turnTo, ite_true]; constructor <;> linarith [hn.1, hn.2]⟩

/-- **The triangles over the base o of a ring with O bases are near the point o/O of the rim**, uniformly in o. -/
theorem run_near (S : P1860.Fit x ω) (T : Toured (surfaceInput x ω) D V) {b : S12.Address} {ρ : ℝ} {R : ∀ j, RingPanel (ST1.representative (x.primary.finite j ω).2.1.1.1)}
    (H : RingRun x.primary ω b (turned (surfaceInput x ω) b) ρ R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ o < (R j).outer, ∀ z ∈ (R j).slice o (o + 1), dist (gaugePlacement .marks x ω j z) (ringPath (surfaceInput x ω) D V b ((o : ℝ) / (R j).outer)) < ε := by
  have hφ := path_cont T H.sign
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

/-- **Far triangles of the rings of one sequence stay apart.** -/
theorem run_apart (S : P1860.Fit x ω) (T : Toured (surfaceInput x ω) D V) {b : S12.Address} {ρ : ℝ} {R : ∀ j, RingPanel (ST1.representative (x.primary.finite j ω).2.1.1.1)}
    (H : RingRun x.primary ω b (turned (surfaceInput x ω) b) ρ R) (hE : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, Paced (R j) (ε * x.primary.scale j)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ j in atTop, P1856.PanelApart (x.primary.placement ω j) (R j) (δ * x.primary.scale j) κ := by
  have hρ := H.pos
  set η := δ / (8 * ρ) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨κ, hκ, hfar⟩ := rim_far (path_cont T H.sign) (once T H.sign) hη0
  obtain ⟨κ', hκ', hu⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous
    (frame (x.sphere ω).1).continuous) (κ / 3) (by positivity)
  refine ⟨κ', hκ', ?_⟩
  filter_upwards [run_near S T H (ε := κ / 3) (by positivity), hE (δ / 8) (by positivity), H.base, H.outer_top.eventually_gt_atTop 0,
    H.outer.eventually_lt_const (show ρ < 2 * ρ by linarith), H.scale.eventually_gt_atTop (8 / δ), H.scale.eventually_gt_atTop 0]
    with j g1 g2 g3 g4 g5 g6 g7 i i' h1 h2 t t' ht ht' p p'
  by_contra hc
  have hδP : 0 < δ * x.primary.scale j := by positivity
  have hle : i.val ≤ i'.val := by
    have : (i : ℝ) ≤ i' := by linarith
    exact_mod_cast this
  obtain ⟨s1, s2⟩ := g2.spread g3 hle
  rw [div_lt_iff₀ hδ] at g6
  rw [div_lt_iff₀ g7] at g5
  set O := ((R j).outer : ℝ) with hO
  set o := (R j).baseIndex i
  set o' := (R j).baseIndex i'
  have hηO : η * O ≤ δ * x.primary.scale j / 4 := by
    calc η * O ≤ δ / (8 * ρ) * (2 * ρ * x.primary.scale j) := by gcongr
      _ = _ := by field_simp; ring
  have e1 : |(o : ℝ) / O - o' / O| = |(o : ℝ) - o'| / O := by rw [← sub_div, abs_div, abs_of_pos g4]
  have unit : ∀ k : Fin (R j).length, ((R j).baseIndex k : ℝ) / O ∈ Icc (0 : ℝ) 1 := fun k =>
    ⟨by positivity, by rw [div_le_one g4, hO]; exact_mod_cast (g3 k).le⟩
  have far := hfar _ (unit i) _ (unit i') (by rw [e1, le_div_iff₀ g4]; linarith) (by rw [e1, div_le_iff₀ g4]; linarith)
  have sees : ∀ (k : Fin (R j).length) u q, (R j).flag k = some u → ST1.flagInclusion (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val u q ∈
      (R j).slice ((R j).baseIndex k) ((R j).baseIndex k + 1) := fun k u q hk =>
    mem_iUnion₂.2 ⟨u, ⟨k, le_rfl, Nat.lt_succ_self _, u, hk, rfl⟩, mem_range_self q⟩
  have n1 := g1 o (g3 i) _ (sees i t p ht)
  have n2 := g1 o' (g3 i') _ (sees i' t' p' ht')
  have n3 : dist (gaugePlacement .marks x ω j (ST1.flagInclusion (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val t p))
      (gaugePlacement .marks x ω j (ST1.flagInclusion (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val t' p')) < κ / 3 := hu (not_le.1 hc)
  rw [dist_comm] at n1
  linarith [dist_triangle4 (ringPath (surfaceInput x ω) D V b ((o : ℝ) / O)) (gaugePlacement .marks x ω j (ST1.flagInclusion (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val t p))
    (gaugePlacement .marks x ω j (ST1.flagInclusion (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val t' p')) (ringPath (surfaceInput x ω) D V b ((o' : ℝ) / O))]

end CriticalFK.P2049
#print axioms CriticalFK.P2049.run_apart
