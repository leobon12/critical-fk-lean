import CriticalFK.P2137Near

/-! P2137, part 3: **limits of slices of rings, for any sequence of finite sets, without requests and without marks.** `arc_set`: sets which follow the labels between α and β converge to the arc of the rim between them.
`ring_set`: the same between two fractions u < w of the ring, in the direction of the slices. `run_set`: slices of a ring with converging ends. `part_set`: parts of a piece (`P1867.partShape`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2137
open I01 K13 P1153 P1374 P1848 P1860 P1823
open P560 (labelAt)
open P1867 (ends RingRun partShape cutAt Seen)
open P1480 (turnTo)
open P2067 (Toured ringPath turned)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {D : Data} {V : S12.Address → Visit}

/-- The labels of a fresh caller are dense. -/
theorem labels_dense (S : P1860.Fit x ω) (S' : Seen x.primary ω) {b : S12.Address} (hO : Own (x.primary.limit ω).tree b) :
    ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ n, labelAt (x.primary.limit ω).tree b n ∈ Ioo u v :=
  S'.dense ((rooted_fresh S.sam.typ S.sam.fine.full hO).mono fun j ⟨c, b, h1, h2, h3, _⟩ => ⟨b, h2, h3⟩)

/-- **Sets which follow the labels between α and β converge to the arc of the rim between them**, for every nice exploration D which the input shows, and its visits V. -/
theorem arc_set (S : P1860.Fit x ω) (S' : Seen x.primary ω) (T : Toured (surfaceInput x ω) D V) {A : Parts x.primary ω} {b : S12.Address} {α β : ℝ}
    (hF : FollowsArc x.primary ω A b α β) (h0 : 0 ≤ α) (hαβ : α < β) (h1 : β ≤ 1) :
    spatialUpperLimit (fun j => gaugePlacement .marks x ω j '' A j) = rimAt D V b '' Icc α β := by
  obtain ⟨hO, f1, f2⟩ := hF
  have hc := rim_continuous (tour_of T) hO
  have hK : IsClosed (rimAt D V b '' Icc α β) := (isCompact_Icc.image hc).isClosed
  refine Subset.antisymm ((of_upper fun ε hε => ?_).trans hK.closure_subset) ?_
  · obtain ⟨δ, hδ, hg⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous (gaugeMap .marks (x.sphere ω).1).continuous) (ε / 2) (half_pos hε)
    obtain ⟨F, g1, g2⟩ := f2 δ hδ
    filter_upwards [g2, (eventually_all_finset F).2 fun n _ => edge_near S T hO n (half_pos hε)] with j j1 j2
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨n, hn, y', hy', hd⟩ := j1 y hy
    have h4 : dist (gaugePlacement .marks x ω j y) (gaugePlacement .marks x ω j y') < ε / 2 := hg hd
    refine ⟨_, mem_image_of_mem _ ⟨(g1 n hn).1.le, (g1 n hn).2.le⟩, ?_⟩
    linarith [dist_triangle (gaugePlacement .marks x ω j y) (gaugePlacement .marks x ω j y') (rimAt D V b (labelAt (x.primary.limit ω).tree b n)), j2 n hn y' hy']
  · set L : Set ℝ := {t | t ∈ Ioo α β ∧ ∃ n, labelAt (x.primary.limit ω).tree b n = t}
    have hd : Icc α β ⊆ closure L := by
      rw [← closure_Ioo hαβ.ne]
      refine closure_minimal (fun t ht => ?_) isClosed_closure
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨n, n1, n2⟩ := labels_dense S S' hO t (min β (t + ε)) (h0.trans ht.1.le) (lt_min ht.2 (by linarith)) ((min_le_left _ _).trans h1)
      refine ⟨_, ⟨⟨ht.1.trans n1, n2.trans_le (min_le_left _ _)⟩, n, rfl⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_right β (t + ε)]
    refine (image_mono hd).trans ((image_closure_subset_closure_image hc).trans (closure_minimal ?_ (P591.upperLimit_closed _)))
    rintro _ ⟨_, ⟨ht, n, rfl⟩, rfl⟩
    refine mem_upper fun ε hε => ?_
    filter_upwards [f1 n ht.1 ht.2, edge_near S T hO n hε] with j ⟨y, y1, y2⟩ h3
    exact ⟨_, mem_image_of_mem _ y2, h3 y y1⟩

/-- An interval of fractions of the ring is an interval of labels. -/
theorem path_image (v : SurfaceInput) (D : Data) (V : S12.Address → Visit) (b : S12.Address) (u w : ℝ) :
    ringPath v D V b '' Icc u w = rimAt D V b '' Icc (ends (turned v b) u w).1 (ends (turned v b) u w).2 := by
  have e : ringPath v D V b = rimAt D V b ∘ turnTo (turned v b) := rfl
  rw [e, image_comp]
  congr 1
  cases turned v b
  · have : turnTo false = id := by funext X; simp [turnTo]
    simp [this, ends]
  · have : turnTo true = fun X => 1 - X := by funext X; simp [turnTo]
    simp [this, ends]

/-- The arc between two fractions u < w of the ring, in the direction of the slices. -/
theorem ring_set (S : P1860.Fit x ω) (S' : Seen x.primary ω) (T : Toured (surfaceInput x ω) D V) {A : Parts x.primary ω} {b : S12.Address} {u w : ℝ}
    (hF : FollowsArc x.primary ω A b (ends (turned (surfaceInput x ω) b) u w).1 (ends (turned (surfaceInput x ω) b) u w).2) (h0 : 0 ≤ u) (huw : u < w) (h1 : w ≤ 1) :
    spatialUpperLimit (fun j => gaugePlacement .marks x ω j '' A j) = ringPath (surfaceInput x ω) D V b '' Icc u w := by
  rw [path_image]
  refine arc_set S S' T hF ?_ ?_ ?_ <;> cases turned (surfaceInput x ω) b <;> simp only [ends, Bool.false_eq_true, ite_false, ite_true] <;> linarith

/-- **Slices of a ring with converging ends** u < v (v may be larger than 1). -/
theorem run_set (S : P1860.Fit x ω) (S' : Seen x.primary ω) (T : Toured (surfaceInput x ω) D V) {b : S12.Address} {ρ : ℝ} {R : ∀ j, RingPanel (ST1.representative (x.primary.finite j ω).2.1.1.1)}
    (H : RingRun x.primary ω b (turned (surfaceInput x ω) b) ρ R) {lo hi : ℕ → ℕ} {u v : ℝ}
    (hlo : Tendsto (fun j => (lo j : ℝ) / (R j).outer) atTop (𝓝 u)) (hhi : Tendsto (fun j => (hi j : ℝ) / (R j).outer) atTop (𝓝 v))
    (hu : 0 ≤ u) (hu1 : u < 1) (huv : u < v) {A : Parts x.primary ω} (hA : ∀ᶠ j in atTop, A j = (R j).slice (lo j) (hi j)) :
    spatialUpperLimit (fun j => gaugePlacement .marks x ω j '' A j) = ringPath (surfaceInput x ω) D V b '' Icc u (min v 1) :=
  ring_set S S' T (H.arc hlo hhi hu hu1 huv hA) hu (lt_min huv hu1) (min_le_right _ _)

/-- **Parts of pieces**: what follows a `partShape` (`P1867.one_piece`, `P1867.one_sample`) converges to an arc of the ring, or is empty. -/
theorem part_set (S : P1860.Fit x ω) (S' : Seen x.primary ω) (T : Toured (surfaceInput x ω) D V) {A : Parts x.primary ω} {b : S12.Address} {U W : ℝ} {s t : ℚ} (hU : 0 ≤ U) (hUW : U ≤ W)
    (hF : Follows x.primary ω A (partShape b (turned (surfaceInput x ω) b) U W s t)) :
    spatialUpperLimit (fun j => gaugePlacement .marks x ω j '' A j) =
      if cutAt U W s < cutAt U W t ∧ cutAt U W s < 1 then ringPath (surfaceInput x ω) D V b '' Icc (cutAt U W s) (min (cutAt U W t) 1) else ∅ := by
  unfold partShape at hF
  split_ifs at hF ⊢ with h
  · refine ring_set S S' T (by simpa [Follows] using hF) ?_ (lt_min h.1 h.2) (min_le_right _ _)
    unfold cutAt
    exact add_nonneg hU (mul_nonneg (le_max_right _ _) (sub_nonneg.2 hUW))
  · have key : ∀ᶠ j in atTop, A j = ∅ := by simpa [Follows] using hF
    refine subset_empty_iff.1 ((of_upper (U := ∅) fun ε _ => ?_).trans closure_empty.subset)
    filter_upwards [key] with j hj
    rw [hj, image_empty]
    exact fun y hy => hy.elim

end CriticalFK.P2137
#print axioms CriticalFK.P2137.run_set
#print axioms CriticalFK.P2137.part_set
