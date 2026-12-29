import CriticalFK.P1211Frozen

/-! P1211, 8: the containment for one constant base wall. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Metric IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1211
open S10 P801 P1065 P1081 P1183 P209 IGBlueprint.Lib IGBlueprint.Lib.SphereTopology
open LQGMetric (AEDeterminedSigma CondIndepEv)

/-- **The contained other side lies in the free part of the first layer.** -/
theorem frozen_le (hJ : FullRecordUnion) {Ω : Type} (𝒢 𝒦 : Unit → MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : S10.Wall}
    (hW : W.Valid) {s t : Side} {K gA gB : Ω → PlaneField} (m : PlaneField)
    {S : Ω → WallSystem} {κ : Ω → ℕ → ℝ} {V : Ω → S10.Wall} {B : Set Ω} {e : Ω → ℝ}
    {A : Ω → Window} {c : ℝ} (hK : Measurable K)
    (hc : ∀ φ : PlaneTest, ∫ ω, cis (K ω φ) ∂P =
      charGaussian (m φ) (greenCov (points (sideWindow W s)) φ φ))
    (hmc : ∀ φ : PlaneTest, tsupport φ ⊆ points (sideWindow W s) → m φ = c * mass φ)
    (hA : FullRecord (𝒢 ()) P ⊤ K gA A)
    (hS : ∀ᵐ ω ∂P, ValidSystem false (S ω) ∧ Occurs (S ω) W)
    (hAw : ∀ᵐ ω ∂P, A ω = childWindow (S ω) W s ∧
      volume (points (sideWindow W s) \ points (A ω)) = 0 ∧
      ∀ n X, S ω n = some X → DirectChild (S ω) W s X →
        κ ω n = c + 2 * heightGap ∨ κ ω n = c - 2 * heightGap)
    (hAm : ∀ᵐ ω ∂P, ∀ φ : PlaneTest, tsupport φ ⊆ points (sideWindow W s) →
      gA ω φ = ∫ z, childValue (S ω) W s (κ ω) c z * φ z)
    (hB : FullRecord (𝒦 ()) P ⊤ K gB (fun ω => if ω ∈ B then sideWindow (V ω) t else ⊥))
    (hBm : MeasurableSet[𝒦 ()] B) (hV : Measurable[𝒦 ()] V) (he : Measurable[𝒦 ()] e)
    (hBw : ∀ᵐ ω ∂P, ω ∈ B → (V ω).Valid ∧ sideWindow (V ω) t ≤ sideWindow W s ∧
      2 * heightGap ≤ |e ω - c| ∧ ∀ φ : PlaneTest, tsupport φ ⊆ points (sideWindow (V ω) t) →
        gB ω φ = ∫ z, e ω * φ z)
    (hi : CondIndepEv (MeasurableSpace.comap K inferInstance) (𝒢 ()) (𝒦 ()) P) :
    ∀ᵐ ω ∂P, ω ∈ B → sideWindow (V ω) t ≤ A ω := by
  obtain ⟨a, ha⟩ := exists_pole hW s
  let D : SphereSample := sample (P := P) hW s hK c fun φ hφ => by rw [hc, hmc φ hφ]
  have haD : pt a ∉ closure (D.wall.side D.side) := ha
  have hp : 0 < 2 * heightGap := mul_pos (by norm_num) P201.gap_pos
  set U : Window := sideWindow W s with hUd
  set U' : Window := bU D a with hU'd
  have hbU : S43.BoundedDisk U' := mv_bounded hW ha
  have hUm : ∀ w : ℂ, w ≠ 0 → (w ∈ points U' ↔ bk a w ∈ points U) := fun w hw => mv_points a hW s hw
  have coe : ∀ φ : Test U, ⇑(asTest ⊤ φ : PlaneTest) = ⇑φ := fun φ =>
    N2_3.coe_asTest φ fun _ _ => trivial
  -- the first layer in the bounded chart
  let A' : Ω → Window := fun ω => fil (pre a (A ω)) ⊓ U'
  have hAsub : ∀ᵐ ω ∂P, A ω ≤ U := by
    filter_upwards [hS, hAw] with ω h1 h2 z hz
    rw [h2.1] at hz
    have hz' : z ∈ points (childWindow (S ω) W s) := hz
    rw [points_child h1.1] at hz'
    show z ∈ points U
    rw [hUd, P206.points_side]
    exact region_sub hz'
  have hA'eq : ∀ᵐ ω ∂P, A' ω = fil (pre a (A ω)) := by
    filter_upwards [hS, hAw] with ω h1 h2
    refine inf_eq_left.2 fun w hw => ?_
    have hw' : w ∈ points (fil (pre a (childWindow (S ω) W s))) := h2.1 ▸ hw
    rw [points_fil h1.1 h1.2] at hw'
    show w ∈ points (sideWindow (mv a W) s)
    rw [P206.points_side, mv_side a hW]
    exact image_mono region_sub hw'
  have hA'off : ∀ᵐ ω ∂P, ∀ w, w ≠ 0 → (w ∈ points (A' ω) ↔ bk a w ∈ points (A ω)) := by
    filter_upwards [hA'eq] with ω h w hw
    rw [h, mem_fil hw]
    exact and_iff_right hw
  have hA'm : Measurable[𝒢 ()] A' :=
    P201.meas_inf.comp ((measurable_fil.comp ((measurable_pre a).comp hA.om)).prodMk
      measurable_const)
  obtain ⟨gA', hRA, hMA⟩ := push D haD (𝒢 := 𝒢) (O' := A') (restrict_record hA hAsub) hA'm
    (fun ω => inf_le_right) hA'off
  have hvA : ∀ᵐ ω ∂P, Harmonic (points (A ω)) (childValue (S ω) W s (κ ω) c) ∧
      (∀ z, |childValue (S ω) W s (κ ω) c z - c| ≤ 2 * heightGap) := by
    filter_upwards [hS, hAw] with ω h1 h2
    rw [h2.1]
    exact ⟨value_harmonic h1.1 h1.2, value_bound h2.2.2⟩
  have habs : ∀ {x : ℝ}, |x - c| ≤ 2 * heightGap → |x| ≤ |c| + 2 * heightGap := fun {x} h => by
    have := abs_add_le c (x - c)
    rw [add_sub_cancel] at this
    linarith
  have hmA0 : ∀ᵐ ω ∂P, (∀ w, w ≠ 0 → (w ∈ points (A' ω) ↔ bk a w ∈ points (A ω))) ∧
      Harmonic (points (A ω)) (childValue (S ω) W s (κ ω) c) ∧
      (∃ M : ℝ, ∀ z ∈ points (A ω), |childValue (S ω) W s (κ ω) c z| ≤ M) ∧
      ∀ φ : Test U, tsupport φ ⊆ points (A ω) →
        restrictField U (gA ω) φ = ∫ z, childValue (S ω) W s (κ ω) c z * φ z := by
    filter_upwards [hA'off, hvA, hAm] with ω h1 h2 h3
    refine ⟨h1, h2.1, ⟨_, fun z _ => habs (h2.2 z)⟩, fun φ hφ => ?_⟩
    rw [N4_7.restrictField_apply le_top, h3 _ (by rw [coe]; exact φ.tsupport_subset), coe]
  have hmA := Moved.mean (D := D) (a := a) (ha := haD) hMA (P := P) (O := A) (O' := A') (fun ω => inf_le_right)
    (v := fun ω => childValue (S ω) W s (κ ω) c) hmA0
  have hbA0 : ∀ᵐ ω ∂P, ∀ φ : Test U, (∀ z, 0 ≤ φ z) →
      |restrictField U (gA ω) φ - c * ∫ z, φ z| ≤ 2 * heightGap * ∫ z, φ z := by
    filter_upwards [hS, hAw, hAm] with ω h1 h2 h3 φ hφ
    rw [N4_7.restrictField_apply le_top, h3 _ (by rw [coe]; exact φ.tsupport_subset), coe]
    exact value_mean h1.1 h1.2 h2.2.2 φ hφ
  have hbA := Moved.bound (D := D) (a := a) (ha := haD) hMA (P := P) (c := c)
    (m := 2 * heightGap) hbA0
  -- the other side in the bounded chart
  let E : Ω → Window := fun ω => if ω ∈ B then sideWindow (V ω) t else ⊥
  let E' : Ω → Window := fun ω => if ω ∈ B then sideWindow (mv a (V ω)) t ⊓ U' else ⊥
  have hEsub : ∀ᵐ ω ∂P, E ω ≤ U := by
    filter_upwards [hBw] with ω h
    show (if ω ∈ B then sideWindow (V ω) t else ⊥) ≤ U
    split_ifs with hω
    · exact (h hω).2.1
    · exact bot_le
  have hE'le : ∀ ω, E' ω ≤ U' := fun ω => by
    show (if ω ∈ B then sideWindow (mv a (V ω)) t ⊓ U' else ⊥) ≤ U'
    split_ifs
    · exact inf_le_right
    · exact bot_le
  have hE'off : ∀ᵐ ω ∂P, ∀ w, w ≠ 0 → (w ∈ points (E' ω) ↔ bk a w ∈ points (E ω)) := by
    filter_upwards [hBw] with ω h w hw
    by_cases hω : ω ∈ B
    · have e1 : E' ω = sideWindow (mv a (V ω)) t ⊓ U' := ite_eq_left hω
      have e2 : E ω = sideWindow (V ω) t := ite_eq_left hω
      rw [e1, e2]
      have h1 := mv_points a (h hω).1 t hw
      exact ⟨fun h2 => h1.1 h2.1, fun h2 => ⟨h1.2 h2, (hUm w hw).2 ((h hω).2.1 h2)⟩⟩
    · have e1 : E' ω = ⊥ := ite_eq_right hω
      have e2 : E ω = ⊥ := ite_eq_right hω
      rw [e1, e2]
      exact ⟨fun h => h.elim, fun h => h.elim⟩
  have hE'm : Measurable[𝒦 ()] E' :=
    Measurable.ite hBm (P201.meas_inf.comp (((P206.measurable_sideWindow t).comp
      ((P1063.measurable_mapWall (toPole a)).comp hV)).prodMk measurable_const)) measurable_const
  obtain ⟨gB', hRB, hMB⟩ := push D haD (𝒢 := 𝒦) (O' := E') (restrict_record hB hEsub) hE'm
    hE'le hE'off
  have hmB0 : ∀ᵐ ω ∂P, (∀ w, w ≠ 0 → (w ∈ points (E' ω) ↔ bk a w ∈ points (E ω))) ∧
      Harmonic (points (E ω)) (fun _ => e ω) ∧ (∃ M : ℝ, ∀ z ∈ points (E ω), |e ω| ≤ M) ∧
      ∀ φ : Test U, tsupport φ ⊆ points (E ω) →
        restrictField U (gB ω) φ = ∫ z, e ω * φ z := by
      filter_upwards [hE'off, hBw] with ω h1 h2
      refine ⟨h1, fun z _ => InnerProductSpace.harmonicAt_const _, ⟨|e ω|, fun _ _ => le_rfl⟩,
        fun φ hφ => ?_⟩
      by_cases hω : ω ∈ B
      · have e2 : E ω = sideWindow (V ω) t := ite_eq_left hω
        rw [e2] at hφ
        rw [N4_7.restrictField_apply le_top, (h2 hω).2.2.2 _ (by rw [coe]; exact hφ), coe]
      · have e2 : E ω = ⊥ := ite_eq_right hω
        rw [e2] at hφ
        have h0 : tsupport φ = ∅ := subset_empty_iff.1 hφ
        have h3 : φ = 0 := by
          ext z
          exact image_eq_zero_of_notMem_tsupport (by rw [h0]; exact notMem_empty z)
        rw [h3, map_zero]
        simp
  have hmB := Moved.mean (D := D) (a := a) (ha := haD) hMB (P := P) (O := E) (O' := E') hE'le
    (v := fun ω _ => e ω) hmB0
  have hgood : ∀ᵐ ω ∂P, (points (E' ω)).Nonempty →
      2 * heightGap ≤ |e ω - c| ∧ IsConnected (points (E' ω)) ∧ IsSimplyConnected (points (E' ω)) := by
    filter_upwards [hBw] with ω h hne
    by_cases hω : ω ∈ B
    · obtain ⟨h1, h2, h3, -⟩ := h hω
      have hsub := side_le h1 hW h2
      have hb := mv_bounded h1 (s := t) fun h => ha (closure_mono hsub h)
      have e1 : E' ω = sideWindow (mv a (V ω)) t := by
        refine (ite_eq_left hω).trans (inf_eq_left.2 fun w hw => ?_)
        have hw' : w ∈ points (sideWindow (mv a (V ω)) t) := hw
        rw [P206.points_side, mv_side a h1] at hw'
        show w ∈ points (sideWindow (mv a W) s)
        rw [P206.points_side, mv_side a hW]
        exact image_mono hsub hw'
      rw [e1]
      exact ⟨h3, P724.connected_of_disk hb, P1132.simply hb.1⟩
    · have e1 : E' ω = ⊥ := ite_eq_right hω
      rw [e1] at hne
      exact (not_nonempty_empty hne).elim
  -- the two records given the field in the bounded chart
  have hadm := P206.side_admissible hW s
  have hUne : (U : Set ℂ).Nonempty := by
    obtain ⟨y, hy, hyp⟩ := ne_of_open (sides hW s).openA (sides hW s).connA.nonempty pole
    cases y using OnePoint.rec with
    | infty => exact (hyp rfl).elim
    | coe w => exact ⟨w, by show w ∈ points U; rw [hUd, P206.points_side]; exact hy⟩
  have hdet : AEDeterminedSigma (MeasurableSpace.comap K inferInstance)
      (MeasurableSpace.comap (smp D haD).h inferInstance) P :=
    det_trans (determined (N22_1Fin.anch_of_adm hadm hUne) hUne hK m hc) (chart_det D haD)
  have hle : MeasurableSpace.comap (smp D haD).h inferInstance ≤
      MeasurableSpace.comap K inferInstance := by
    refine (chart_le D haD).trans ?_
    let _ : MeasurableSpace Ω := MeasurableSpace.comap K inferInstance
    exact measurable_iff_comap_le.1
      ((N25_2.measurable_restrictField le_top).comp (comap_measurable K))
  have hi' : CondIndepEv (MeasurableSpace.comap (smp D haD).h inferInstance) (𝒢 ()) (𝒦 ()) P :=
    condIndep_change (Ω := Ω) (mΩ := mΩ) hK.comap_le (hle.trans hK.comap_le) hA.le hB.le hdet
      (InteractingSLE.Sec7.Aux125Kernel.aeDeterminedSigma_of_le hle) hi
  have key := two_records (Ω := Ω) (mΩ := mΩ) hJ (𝒢 ()) (𝒦 ()) P hbU c (smp D haD).law_h hRA hRB
    (fun ω => inf_le_right) hE'le hi' (hmA.mono fun ω h => h.1) (by
      filter_upwards [hA'off, hvA] with ω h1 h2
      have := vx_mem h1 h2.1 (fun z _ => habs (h2.2 z)) (C := closedBall c (2 * heightGap))
        isClosed_closedBall fun z _ => by rw [mem_closedBall, Real.dist_eq]; exact h2.2 z
      intro z hz
      have h3 := this z hz
      rwa [mem_closedBall, Real.dist_eq] at h3)
    (hmA.mono fun ω h => h.2) hbA (by
      filter_upwards [hA'off, hAw] with ω h1 h2
      refine chart_null a h2.2.1 fun w hw hw0 => ⟨(hUm w hw0).1 hw.1, fun h => hw.2 ((h1 w hw0).2 h)⟩)
    (by
      filter_upwards [hS, hAw, hA'eq] with ω h1 h2 h3
      rw [h3, h2.1]
      exact fil_cells h1.1 h1.2 ha)
    he (hgood.mono fun ω h hne => (h hne).1) (hgood.mono fun ω h hne => (h hne).2)
    (hmB.mono fun ω h θ hθ => by
      have := h.2 θ hθ
      rw [vx_const] at this
      exact this)
  filter_upwards [key, hBw, hA'off, hE'off] with ω h1 h2 h3 h4 hω z hz
  have hzU : z ∈ points U := (h2 hω).2.1 hz
  have hza : z - a ≠ 0 := fun h => ha (subset_closure (by
    rw [hUd, P206.points_side, sub_eq_zero.1 h] at hzU; exact hzU))
  have hw0 := inv_ne_zero hza
  have e2 : E ω = sideWindow (V ω) t := ite_eq_left hω
  have h5 : (z - a)⁻¹ ∈ points (E' ω) := (h4 _ hw0).2 (by rw [bk_inv, e2]; exact hz)
  have h6 := (h3 _ hw0).1 (h1 h5)
  rwa [bk_inv] at h6

end CriticalFK.P1211
