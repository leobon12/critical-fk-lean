import CriticalFK.S48DefsSphere
import CriticalFK.P192Intrinsic
import CriticalFK.P71Disks
import CriticalFK.P70Permutations

/-! P494: nearness off a small set and near total areas give nearness everywhere. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P494
open S48 S03

variable {D : S08.Filling}

/-! ### Total area of a frame -/

theorem card_diskDart {p : ℕ} (E : Disk p) : Nat.card (DiskDart E) = 3 * diskVolume E + p := by
  cases E with
  | inl u =>
    have : Nat.card (DiskDart (.inl u : Disk p)) = 0 := Nat.card_fin 0
    rw [this]; have := u.2; simp only [diskVolume]; omega
  | inr T =>
    have h := P71.disk_incidence T.2.property
    have h1 : Nat.card (ST1.Dart T.1) = 2 * (T.1 : ℕ) := by rw [Nat.card_eq_fintype_card]; simp [ST1.Dart, mul_comm]
    change Nat.card (ST1.Dart T.1) = _
    rw [h1, h]; simp only [diskVolume]; omega

theorem finite_diskDart {p : ℕ} (E : Disk p) : Finite (DiskDart E) := by
  cases E with
  | inl u => exact inferInstanceAs (Finite (Fin 0))
  | inr T => exact inferInstanceAs (Finite (ST1.Dart T.1))

/-- The capped sphere has the triangles of the disk and those of the ring. -/
theorem cap_size (J : I01.JoinedDisk D.1 D.2) : 2 * ((capSample J).1 : ℕ) = diskVolume D.2 + D.1 := by
  have h1 := Nat.card_congr J.darts
  have := finite_diskDart D.2
  have := finite_diskDart pointDisk
  have h2 : Nat.card (TutteSide (ST1.representative J.sample.1)) = 6 * (ST4.size J.index : ℕ) := by
    rw [Nat.card_eq_fintype_card]; exact P70.tutteSide_card _
  rw [h2, Nat.card_sum, Nat.card_sum, card_diskDart, card_diskDart, Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool] at h1
  have h3 : diskVolume pointDisk = 0 := rfl
  rw [h3] at h1
  change 2 * (ST4.size J.index : ℕ) = _
  omega

theorem frame_total (F : Frame D) : F.area univ ≤ ENNReal.ofReal ((diskVolume D.2 + D.1 : ℕ) * areaUnit D.1) := by
  have := P192.placedArea_prob (capSample F.cap) F.place
  rw [Frame.area, Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul, ← cap_size F.cap]
  refine (mul_le_of_le_one_right zero_le prob_le_one).trans (le_of_eq ?_)
  push_cast; rfl

/-! ### Small sets of the disc -/

/-- A small set of the disc is small on the sphere. -/
theorem small_sphere {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ u ∈ Metric.closedBall (0 : ℂ) 1, ∀ v ∈ Metric.closedBall (0 : ℂ) 1, dist u v < δ →
    dist (OnePoint.some u : ST3.Sphere) (OnePoint.some v) < ε := by
  have hc : ContinuousOn (fun z : ℂ => (OnePoint.some z : ST3.Sphere)) (Metric.closedBall (0 : ℂ) 1) := OnePoint.continuous_coe.continuousOn
  have hu := (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hc
  exact Metric.uniformContinuousOn_iff.1 hu ε hε

/-- Every two points near to one small set are near. -/
theorem inside_small {R : Set ℂ} {ε₁ δ ε : ℝ} (hδ : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, ∀ v ∈ Metric.closedBall (0 : ℂ) 1, dist u v < δ →
    dist (OnePoint.some u : ST3.Sphere) (OnePoint.some v) < ε / 4) (hR : R ⊆ Metric.closedBall 0 1) (hd : Metric.diam R < δ) (h1 : ε₁ ≤ ε / 4)
    {z z' : ST3.Sphere} (hz : ∃ u ∈ R, dist z (OnePoint.some u) < ε₁) (hz' : ∃ u ∈ R, dist z' (OnePoint.some u) < ε₁) :
    dist z z' < 3 * ε / 4 := by
  obtain ⟨u, hu, h2⟩ := hz
  obtain ⟨v, hv, h3⟩ := hz'
  have hb : Bornology.IsBounded R := Metric.isBounded_closedBall.subset hR
  have h4 := hδ u (hR hu) v (hR hv) ((Metric.dist_le_diam_of_mem hb hu hv).trans_lt hd)
  have h5 := dist_triangle4 z (OnePoint.some u) (OnePoint.some v) z'
  rw [dist_comm z'] at h3
  linarith

theorem boundaryNear_mono {F : Frame D} {y : LoopDisk} {ε₁ ε : ℝ} (h : ε₁ ≤ ε) (H : BoundaryNear ε₁ F y) : BoundaryNear ε F y :=
  fun i s t ht p hp => (H i s t ht p hp).trans_le h

theorem spatial_full {F : Frame D} {y : LoopDisk} {R : Set ℂ} {ε₁ δ ε : ℝ} (hε : 0 < ε)
    (hδ : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, ∀ v ∈ Metric.closedBall (0 : ℂ) 1, dist u v < δ →
      dist (OnePoint.some u : ST3.Sphere) (OnePoint.some v) < ε / 4) (hR : R ⊆ Metric.closedBall 0 1) (hd : Metric.diam R < δ) (h1 : ε₁ ≤ ε / 4)
    (H : SpatialNear ε₁ {R} F y) : SpatialNear ε ∅ F y := by
  have h2 : ε₁ ≤ ε := by linarith
  have key : ∀ S : Set ST3.Sphere, InsideOne ε₁ {R} S → ∀ z ∈ S, ∀ z' ∈ S, dist z z' < 3 * ε / 4 := by
    rintro S ⟨K, rfl, hS⟩ z hz z' hz'
    exact inside_small hδ hR hd h1 (hS z hz) (hS z' hz')
  have kd : ∀ S : Set ST3.Sphere, InsideOne ε₁ {R} S → Metric.diam S < ε := fun S hS =>
    (Metric.diam_le_of_forall_dist_le (by positivity) fun z hz z' hz' => (key S hS z hz z' hz').le).trans_lt (by linarith)
  obtain ⟨b, f, A, B, e, l1, l2, l3, l4⟩ := H
  refine ⟨boundaryNear_mono h2 b, fun t => Or.inl ?_, A, B, e, l1, fun i => ?_, fun i hi hi' => Or.inl ?_, fun j hj => Or.inl ?_⟩
  · rcases f t with h | h
    · exact fun p q hp hq => (h p q hp hq).trans_le h2
    · exact fun p q hp hq => (key _ h _ ⟨⟨p, rfl⟩, hp⟩ _ ⟨⟨q, rfl⟩, hq⟩).trans (by linarith)
  · obtain ⟨m1, m2, m3⟩ := l2 i
    exact ⟨m1.trans_le h2, m2.trans_le h2, m3.trans_le h2⟩
  · rcases l3 i hi hi' with h | h
    · exact h.trans_le h2
    · have := kd _ h
      rwa [ST3.Loop.diameter, ST3.trace_loopOf]
  · rcases l4 j hj with h | h
    · exact h.trans_le h2
    · exact kd _ h

theorem area_full {F : Frame D} {y : LoopDisk} {R : Set ℂ} {ε₁ δ ε : ℝ} (hε1 : 0 < ε₁)
    (hδ : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, ∀ v ∈ Metric.closedBall (0 : ℂ) 1, dist u v < δ →
      dist (OnePoint.some u : ST3.Sphere) (OnePoint.some v) < ε / 4) (hR : R ⊆ Metric.closedBall 0 1) (hd : Metric.diam R < δ) (h1 : ε₁ ≤ ε / 4)
    (hA : AreaNear ε₁ R F y) (hB : AreaBack ε₁ R F y) (hT : F.area univ ≤ y.area univ + ENNReal.ofReal ε₁) (hf : y.area univ ≠ ⊤) :
    AreaNear ε ∅ F y := by
  intro S hS
  have hsome : Measurable (OnePoint.some : ℂ → ST3.Sphere) := OnePoint.continuous_coe.measurable
  set ν := y.area.map OnePoint.some with hν
  have hν1 : ν univ = y.area univ := by rw [hν, Measure.map_apply hsome .univ, preimage_univ]
  have hFf : F.area univ ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hf, ENNReal.ofReal_ne_top⟩) hT
  have h2 : ε₁ ≤ ε := by linarith
  have e0 : S \ Metric.thickening ε (OnePoint.some '' (∅ : Set ℂ)) = S := by simp
  rw [e0]
  by_cases hm : (S ∩ Metric.thickening ε₁ (OnePoint.some '' R)).Nonempty
  · obtain ⟨z, hzS, hz⟩ := hm
    have hz' : ∃ u ∈ R, dist z (OnePoint.some u) < ε₁ := by
      obtain ⟨_, ⟨u, hu, rfl⟩, h⟩ := Metric.mem_thickening_iff.1 hz
      exact ⟨u, hu, h⟩
    set T := (Metric.thickening ε S)ᶜ with hTdef
    have hTc : IsClosed T := Metric.isOpen_thickening.isClosed_compl
    have t1 : T \ Metric.thickening ε₁ (OnePoint.some '' R) = T := by
      refine sdiff_eq_left.2 (Set.disjoint_left.2 fun w hw hw' => hw ?_)
      obtain ⟨_, ⟨u, hu, rfl⟩, h⟩ := Metric.mem_thickening_iff.1 hw'
      exact Metric.mem_thickening_iff.2 ⟨z, hzS, (inside_small hδ hR hd h1 ⟨u, hu, h⟩ hz').trans (by linarith)⟩
    have t2 := hB T hTc
    rw [t1] at t2
    have t3 : Disjoint S (Metric.thickening ε₁ T) := by
      refine Set.disjoint_left.2 fun w hw hw' => ?_
      obtain ⟨x, hx, h⟩ := Metric.mem_thickening_iff.1 hw'
      exact hx (Metric.mem_thickening_iff.2 ⟨w, hw, by rw [dist_comm]; exact h.trans_le h2⟩)
    have t4 : F.area S + F.area (Metric.thickening ε₁ T) ≤ F.area univ := by
      rw [← measure_union t3 Metric.isOpen_thickening.measurableSet]; exact measure_mono (subset_univ _)
    have t5 : ν univ ≤ ν (Metric.thickening ε S) + ν T := by
      rw [hTdef, measure_add_measure_compl Metric.isOpen_thickening.measurableSet]
    have t6 : F.area (Metric.thickening ε₁ T) ≠ ⊤ := ne_top_of_le_ne_top hFf (measure_mono (subset_univ _))
    have t7 : F.area S + F.area (Metric.thickening ε₁ T) ≤ (ν (Metric.thickening ε S) + ENNReal.ofReal ε) + F.area (Metric.thickening ε₁ T) := by
      calc _ ≤ F.area univ := t4
        _ ≤ ν univ + ENNReal.ofReal ε₁ := by rw [hν1]; exact hT
        _ ≤ (ν (Metric.thickening ε S) + (F.area (Metric.thickening ε₁ T) + ENNReal.ofReal ε₁)) + ENNReal.ofReal ε₁ := by
            gcongr; exact t5.trans (by gcongr)
        _ = (ν (Metric.thickening ε S) + (ENNReal.ofReal ε₁ + ENNReal.ofReal ε₁)) + F.area (Metric.thickening ε₁ T) := by ring
        _ ≤ _ := by
            gcongr
            rw [← ENNReal.ofReal_add hε1.le hε1.le]
            exact ENNReal.ofReal_le_ofReal (by linarith)
    exact (ENNReal.add_le_add_iff_right t6).1 t7
  · have t1 : S \ Metric.thickening ε₁ (OnePoint.some '' R) = S :=
      sdiff_eq_left.2 (Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 hm))
    have t2 := hA S hS
    rw [t1] at t2
    refine t2.trans (add_le_add (measure_mono (Metric.thickening_mono h2 _)) (ENNReal.ofReal_le_ofReal h2))

/-- **The hole is small.** Nearness off a set of small diameter, with a total area which is not too large, is nearness everywhere. -/
theorem resolved_of_off {ε : ℝ} (hε : 0 < ε) : ∃ ε₀ > 0, ∀ ε₁, 0 < ε₁ → ε₁ ≤ ε₀ → ∀ (D : S08.Filling) (y : LoopDisk) (R : Set ℂ),
    R ⊆ Metric.closedBall 0 1 → Metric.diam R < ε₁ → NearOff ε₁ R D y →
    ENNReal.ofReal ((diskVolume D.2 + D.1 : ℕ) * areaUnit D.1) ≤ y.area univ + ENNReal.ofReal ε₁ → y.area univ ≠ ⊤ → ResolvedNear ε D y := by
  obtain ⟨δ, hδ, h⟩ := small_sphere (show 0 < ε / 4 by positivity)
  refine ⟨min δ (ε / 4), by positivity, fun ε₁ h0 h1 D y R hR hd ⟨F, f1, f2, f3⟩ hT hf => ?_⟩
  have h2 : ε₁ ≤ ε / 4 := h1.trans (min_le_right _ _)
  have h3 : Metric.diam R < δ := hd.trans_le (h1.trans (min_le_left _ _))
  exact ⟨F, spatial_full hε h hR h3 h2 f1, area_full h0 h hR h3 h2 f2 f3 ((frame_total F).trans hT) hf⟩

/-- The nearness everywhere is monotone. -/
theorem resolved_mono {ε₁ ε : ℝ} (h : ε₁ ≤ ε) {D : S08.Filling} {y : LoopDisk} (H : ∃ F : Frame D, SpatialNear ε₁ ∅ F y ∧ AreaNear ε₁ ∅ F y) :
    ResolvedNear ε D y := by
  obtain ⟨F, ⟨b, f, A, B, e, l1, l2, l3, l4⟩, a⟩ := H
  refine ⟨F, ⟨boundaryNear_mono h b, fun t => Or.inl ?_, A, B, e, l1, fun i => ?_, fun i hi hi' => Or.inl ?_, fun j hj => Or.inl ?_⟩, fun S hS => ?_⟩
  · rcases f t with h1 | h1
    · exact fun p q hp hq => (h1 p q hp hq).trans_le h
    · exact (InsideOne.empty h1).elim
  · obtain ⟨m1, m2, m3⟩ := l2 i
    exact ⟨m1.trans_le h, m2.trans_le h, m3.trans_le h⟩
  · exact ((l3 i hi hi').resolve_right InsideOne.empty).trans_le h
  · exact ((l4 j hj).resolve_right InsideOne.empty).trans_le h
  · have := a S hS
    simp only [image_empty, Metric.thickening_empty, sdiff_empty] at this ⊢
    exact this.trans (add_le_add (measure_mono (Metric.thickening_mono h _)) (ENNReal.ofReal_le_ofReal h))

end CriticalFK.P494
