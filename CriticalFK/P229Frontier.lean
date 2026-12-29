import CriticalFK.P229Link
import CriticalFK.P229Tip
import CriticalFK.P231Lengths

/-! P229: two remaining disks with one domain on the sphere, one field, one target, and with
common domains just afterwards, have the same two side lengths. Deterministic. -/
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P229
open S05
open S04 (DiskAut autMap uncayley)
open P106 (Gen drv dom)
open P100 (hc pc state)
open QuantumZipper (fwdMapInv)

variable {d d' : MarkedD} {g g' : Geometry}

/-- The recorded target is the only point of the circle which the chart takes to the target;
the two marks of a state are different points of the circle. -/
theorem state_marks (hd : P112.Marks d) (hg : Gen g) (s : ℝ≥0) :
    ‖(state 2 d g s).2‖ = 1 ∧
      componentChart (targetComponent d g s) (state 2 d g s).2 = d.2 ∧
      (∀ v : ℂ, ‖v‖ = 1 → componentChart (targetComponent d g s) v = d.2 → v = (state 2 d g s).2) ∧
      ‖(state 2 d g s).1.2‖ = 1 ∧ (state 2 d g s).1.2 ≠ (state 2 d g s).2 := by
  obtain ⟨θ, hθ⟩ := P100.chart_theta hd hg s
  have et := P100.state_target (γ := 2) hd hg s hθ
  have es := P100.state_source (γ := 2) hd hg s hθ
  have h := P100.target_chart hd hg s
  rw [et, es]
  set f := componentChart (targetComponent d g s) with hf
  have hcont : ContinuousOn (fun z => f (autMap θ z)) (Metric.closedBall 0 1) :=
    h.cont.comp (P100.aut_cont θ) fun z hz =>
      mem_closedBall_zero_iff.2 (P100.aut_le θ (mem_closedBall_zero_iff.1 hz))
  have one : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have hH : ∀ n : ℕ, (((n : ℝ) + 1 : ℝ) * Complex.I : ℂ) ∈ QuantumZipper.H := fun n =>
    show 0 < Complex.im _ by simp; positivity
  have e1 : f (autMap θ 1) = d.2 := by
    have h2 : Tendsto (fun n : ℕ => S04.cayley (((n : ℝ) + 1 : ℝ) * Complex.I)) atTop
        (𝓝[Metric.closedBall 0 1] 1) :=
      tendsto_nhdsWithin_iff.2 ⟨P100.cayley_far, Eventually.of_forall fun n =>
        mem_closedBall_zero_iff.2 (P100.cayley_inside (hH n)).le⟩
    exact tendsto_nhds_unique (((hcont 1 one).tendsto.comp h2).congr fun n => hθ _ (hH n))
      (P100.hc_far hd hg s)
  refine ⟨P88.autMap_circle θ (by simp), e1, ?_, P88.autMap_circle θ (by simp), fun e => ?_⟩
  · intro v hv hfv
    set z := autMap (P88.autI θ) v with hz
    have hz1 : ‖z‖ = 1 := P88.autMap_circle _ hv
    have hzv : autMap θ z = v := P100.aut_right θ hv.le
    by_contra hne
    have hz2 : z ≠ 1 := fun e => hne (by rw [← hzv, e])
    obtain ⟨C, hC⟩ := QuantumZipper.R18.exists_norm_fwdMapInv_sub_le hg.drv_cont hg.drv_zero s.coe_nonneg
    have hm := P101.mid_im hd.1 hd.2.1 hd.2.2
    have hcl : z ∈ closure (Metric.ball (0 : ℂ) 1) := by rw [closure_ball _ one_ne_zero]; simp [hz1]
    obtain ⟨w, hw, hwz⟩ := mem_closure_iff_seq_limit.1 hcl
    have hwu : ∀ n, uncayley (w n) ∈ QuantumZipper.H := fun n =>
      P88.conf_uncayley.maps (P88.mem_disk.2 (mem_ball_zero_iff.1 (hw n)))
    have huc : ContinuousAt uncayley z := by
      unfold uncayley
      exact (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
        (continuousAt_const.sub continuousAt_id) (sub_ne_zero.2 (Ne.symm hz2))
    have hlim : Tendsto (fun n => hc d g s (uncayley (w n))) atTop (𝓝 d.2) := by
      have h2 : Tendsto w atTop (𝓝[Metric.closedBall 0 1] z) :=
        tendsto_nhdsWithin_iff.2 ⟨hwz, Eventually.of_forall fun n => Metric.ball_subset_closedBall (hw n)⟩
      have h3 := (hcont z (mem_closedBall_zero_iff.2 hz1.le)).tendsto.comp h2
      rw [hzv, hfv] at h3
      refine h3.congr fun n => ?_
      show f (autMap θ (w n)) = _
      rw [← hθ _ (hwu n), P88.cayley_uncayley (P88.ne_one_of (mem_ball_zero_iff.1 (hw n)))]
    set R := ‖uncayley z‖ + 1 + C
    have hb : ∀ᶠ n in atTop, fwdMapInv (drv g) s (uncayley (w n)) ∈
        Metric.closedBall 0 R ∩ {p : ℂ | 0 ≤ p.im} := by
      have h4 : ∀ᶠ n in atTop, ‖uncayley (w n)‖ < ‖uncayley z‖ + 1 :=
        ((huc.tendsto.comp hwz).norm).eventually (gt_mem_nhds (lt_add_one _))
      filter_upwards [h4] with n hn
      refine ⟨mem_closedBall_zero_iff.2 ?_, le_of_lt
        (show 0 < Complex.im _ from (P106.inv_mem hg s (hwu n)).1)⟩
      have h5 := hC _ (hwu n)
      have h6 := norm_le_norm_add_norm_sub' (fwdMapInv (drv g) s (uncayley (w n))) (uncayley (w n))
      simp only [R]; linarith
    have hK : IsCompact (Metric.closedBall (0 : ℂ) R ∩ {p : ℂ | 0 ≤ p.im}) :=
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
    have hKc : IsClosed (pc d '' (Metric.closedBall (0 : ℂ) R ∩ {p : ℂ | 0 ≤ p.im})) :=
      (hK.image_of_continuousOn fun p hp =>
        (P110.mo_cont hm hp.2).continuousAt.continuousWithinAt).isClosed
    obtain ⟨p, hp, hpe⟩ := hKc.mem_of_tendsto hlim (hb.mono fun n hn => mem_image_of_mem _ hn)
    exact P110.mo_ne hd.1 (P101.mid_norm _ _) hm hp.2 (hpe.trans (P100.pc_tgt hd).symm)
  · have := P100.aut_inj θ (by simp) (by simp) e
    norm_num at this

/-- **Equal side lengths of two equal remaining disks.** -/
theorem splits_eq {f f' : ℂ → Sph} (A : Able d g) (A' : Able d' g') (E : Emb f) (E' : Emb f')
    {x y : ℝ≥0} (ht : f d.2 = f' d'.2) {θ : DiskAut}
    (hθ : ∀ z, ‖z‖ ≤ 1 → f (componentChart (targetComponent d g x) (autMap θ z)) =
      f' (componentChart (targetComponent d' g' y) z))
    (hu : unitField 2 (state 2 d' g' y).1.1 =
      chg 2 dWin (autMap θ) (unitField 2 (state 2 d g x).1.1))
    (hl : ∀ δ > (0 : ℝ≥0), ∃ u v, x ≤ u ∧ u < x + δ ∧ y < v ∧ v < y + δ ∧ Pr f f' d d' g g' u v)
    (h1 : P231.Intr (state 2 d g x).1.1) (h2 : P231.Intr (state 2 d' g' y).1.1) :
    splitAt 2 d g x = splitAt 2 d' g' y := by
  obtain ⟨-, a2, a3, a4, a5⟩ := state_marks A.marks A.fin.gen x
  obtain ⟨b1, b2, -, b4, b5⟩ := state_marks A'.marks A'.fin.gen y
  have hc := P100.target_chart A.marks A.fin.gen x
  have hc' := P100.target_chart A'.marks A'.fin.gen y
  have hball : ∀ z, ‖z‖ ≤ 1 → componentChart (targetComponent d g x) z ∈ Metric.closedBall 0 1 := by
    intro z hz
    have h : componentChart (targetComponent d g x) z ∈ closure (targetComponent d g x) :=
      hc.img ▸ mem_image_of_mem _ (mem_closedBall_zero_iff.2 hz)
    exact closure_minimal (sub_ball A x) Metric.isClosed_closedBall h
  -- the target
  have et : autMap θ (state 2 d' g' y).2 = (state 2 d g x).2 := by
    refine a3 _ (P88.autMap_circle θ b1) ?_
    refine E.inj (hball _ (P100.aut_le θ b1.le))
      (mem_closedBall_zero_iff.2 (show ‖d.2‖ = 1 from A.marks.2.1).le) ?_
    rw [hθ _ b1.le, b2, ht]
  -- the source
  have es : autMap θ (state 2 d' g' y).1.2 = (state 2 d g x).1.2 := by
    have key : ∀ ε > 0, ∃ z ∈ IGBlueprint.D, ‖z - (state 2 d' g' y).1.2‖ < ε ∧
        ‖autMap θ z - (state 2 d g x).1.2‖ < ε := by
      intro ε hε
      obtain ⟨δ, hδ, k⟩ := source_limit A.marks A.fin.gen x hε
      obtain ⟨δ', hδ', k'⟩ := source_limit A'.marks A'.fin.gen y hε
      obtain ⟨u, v, h3, h4, h5, h6, h7⟩ := hl (min δ δ') (lt_min hδ hδ')
      have hss : ¬ targetComponent d' g' y ⊆ targetComponent d' g' v := fun hs =>
        h5.ne (target_inj A'.marks A'.fin.gen
          (hs.antisymm (target_anti A'.marks A'.fin.gen h5.le)))
      obtain ⟨p, hp, hpn⟩ := not_subset.1 hss
      obtain ⟨z, hz, rfl⟩ := hc'.bij.surjOn hp
      rw [← P104.ball_eq] at hz
      have hz1 : ‖z‖ ≤ 1 := (P100.mem_D.1 hz).le
      refine ⟨z, hz, k' v h5.le (h6.trans_le (by gcongr; exact min_le_right _ _)) z hz hpn, ?_⟩
      refine k u h3 (h4.trans_le (by gcongr; exact min_le_left _ _)) _ (P100.aut_ball θ hz) fun hin => ?_
      have h8 : f' (componentChart (targetComponent d' g' y) z) ∈ f' '' targetComponent d' g' v := by
        rw [← hθ z hz1, ← h7]; exact mem_image_of_mem _ hin
      obtain ⟨p, hp', e⟩ := h8
      refine hpn ?_
      have : p = componentChart (targetComponent d' g' y) z :=
        E'.inj (sub_ball A' v hp') (sub_ball A' y hp) e
      rwa [← this]
    choose z hz h3 h4 using fun n : ℕ => key (1 / ((n : ℝ) + 1)) (by positivity)
    have t0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have t1 : Tendsto z atTop (𝓝 (state 2 d' g' y).1.2) :=
      tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => (h3 n).le) t0)
    have t2 : Tendsto (fun n => autMap θ (z n)) atTop (𝓝 (state 2 d g x).1.2) :=
      tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => (h4 n).le) t0)
    have t3 := (P100.aut_cont θ _ (mem_closedBall_zero_iff.2 b4.le)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨t1, Eventually.of_forall fun n =>
        mem_closedBall_zero_iff.2 (P100.mem_D.1 (hz n)).le⟩)
    exact tendsto_nhds_unique t3 t2
  have hb := h1.boundary h2 hu
  have hm := h1.mass h2 hu
  have ha := P104.arc_mass θ h2.circle b4 b1 b5
  rw [← hb, es, et] at ha
  have ex : (S04.arcMeasure ((state 2 d g x).1.1.2.2 : Measure ℂ) (state 2 d g x).1.2
      (state 2 d g x).2 univ) = S04.arcMeasure ((state 2 d' g' y).1.1.2.2 : Measure ℂ)
        (state 2 d' g' y).1.2 (state 2 d' g' y).2 univ := by
    unfold S04.arcMeasure
    rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]; exact ha
  have e1 : ∀ (d : MarkedD) (g : Geometry) (s : ℝ≥0), splitAt 2 d g s =
      ((S04.arcMeasure ((state 2 d g s).1.1.2.2 : Measure ℂ) (state 2 d g s).1.2
        (state 2 d g s).2 univ).toReal, (((state 2 d g s).1.1.2.2 : Measure ℂ) univ).toReal -
        (S04.arcMeasure ((state 2 d g s).1.1.2.2 : Measure ℂ) (state 2 d g s).1.2
          (state 2 d g s).2 univ).toReal) := fun _ _ _ => rfl
  rw [e1, e1, ex, hm]

end CriticalFK.P229
