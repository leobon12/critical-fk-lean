import CriticalFK.P472Strict
import CriticalFK.P212Stay
import MoT.S31T

/-! P472, part 36: **the children shrink**: only finitely many children of one good sample have a diameter larger than `ε`. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P472
open S05 S44 S04 IGBlueprint
open P112 (Marks)
open P106 (Gen)

variable {h : IGBlueprint.HField} {d : S05.MarkedD} {g : Geometry}

/-- The trace tends to the target. -/
theorem Crit.trace_far (C : Crit h g) (hd : Marks d) : Tendsto (parentTrace d g) atTop (𝓝 d.2) := by
  have h1 : Tendsto g.full atTop (Bornology.cobounded ℂ) := by
    rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
    exact tendsto_comap_iff.2 C.tour.far
  exact ((P114.ma_infty hd).comp h1).congr fun s => (P114.ma_trace hd C.gen.tame s).symm

/-- The whole trace with its end, run in unit time. -/
def longRun (d : S05.MarkedD) (g : Geometry) (u : ℝ) : ℂ := if u < 1 then parentTrace d g (u / (1 - u)).toNNReal else d.2

theorem Crit.long_cont (C : Crit h g) (hd : Marks d) : Continuous (longRun d g) := by
  have hc := trace_cont hd C.gen
  rw [continuous_iff_continuousAt]
  intro u
  rcases lt_trichotomy u 1 with h1 | rfl | h1
  · have : ContinuousAt (fun u : ℝ => parentTrace d g (u / (1 - u)).toNNReal) u := by
      refine hc.continuousAt.comp (continuous_real_toNNReal.continuousAt.comp ?_)
      exact continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by simp; linarith)
    exact this.congr (by filter_upwards [Iio_mem_nhds h1] with v hv; exact (ite_eq_left (show v < 1 from hv)).symm)
  · have e : longRun d g 1 = d.2 := ite_eq_right (lt_irrefl _)
    rw [ContinuousAt, e, ← nhdsLT_sup_nhdsGE]
    refine Tendsto.sup ?_ ?_
    · have h2 : Tendsto (fun u : ℝ => (u / (1 - u)).toNNReal) (𝓝[<] 1) atTop := by
        refine Real.tendsto_toNNReal_atTop.comp ?_
        have h3 : Tendsto (fun u : ℝ => (1 - u)⁻¹) (𝓝[<] 1) atTop := by
          refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
          · have : Tendsto (fun u : ℝ => 1 - u) (𝓝 1) (𝓝 (1 - 1)) := (continuous_const.sub continuous_id).tendsto 1
            rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with u hu; exact sub_pos.2 (show u < 1 from hu)
        exact (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (1 : ℝ)))).pos_mul_atTop one_pos h3
      refine ((C.trace_far hd).comp h2).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (ite_eq_left (show u < 1 from hu)).symm
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (ite_eq_right (not_lt.2 (show 1 ≤ u from hu))).symm
  · refine (continuousAt_const (y := d.2)).congr ?_
    filter_upwards [Ioi_mem_nhds h1] with v hv
    exact (ite_eq_right (not_lt.2 (le_of_lt (show 1 < v from hv)))).symm

/-- The run as a path. -/
def Crit.path (C : Crit h g) (hd : Marks d) : C(unitInterval, ℂ) := ⟨fun u => longRun d g u, (C.long_cont hd).comp continuous_subtype_val⟩

theorem Crit.path_range (C : Crit h g) (hd : Marks d) : range (C.path hd) = range (parentTrace d g) ∪ {d.2} := by
  ext z; constructor
  · rintro ⟨u, rfl⟩
    show longRun d g u ∈ _
    unfold longRun
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨s, rfl⟩ | rfl)
    · have hs : (0 : ℝ) ≤ s := s.coe_nonneg
      refine ⟨⟨s / (1 + s), by positivity, by rw [div_le_one (by positivity)]; linarith⟩, ?_⟩
      show longRun d g (s / (1 + s)) = _
      have h1 : (s : ℝ) / (1 + s) < 1 := by rw [div_lt_one (by positivity)]; linarith
      unfold longRun
      rw [ite_eq_left h1]
      congr 1
      have h2 : (s : ℝ) / (1 + s) / (1 - s / (1 + s)) = s := by field_simp; ring
      rw [h2, Real.toNNReal_coe]
    · exact ⟨1, ite_eq_right (lt_irrefl _)⟩

/-- **A child region is a component off the whole trace.** -/
theorem Crit.region_whole (C : Crit h g) (hd : Marks d) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) :
    IsComp (IGBlueprint.D \ range (C.path hd)) (bornRegion d g (rationalPoint n)) := by
  have hg := C.gen
  obtain ⟨-, hn, -, hT, -⟩ := P149.rawCut_component_data hx
  set U := bornRegion d g (rationalPoint n) with hU
  set v := (birthTime d g (rationalPoint n)).toNNReal with hv
  have hUc := P149.bornRegion_component hn
  have hsub := P112.comp_sub hUc
  have hopen : IsOpen U := P112.comp_open (P114.trk hg.tame v).isClosed hUc
  have hoff := P149.bornRegion_off_target hn hT
  have hoff' : Disjoint U (closure (targetComponent d g v)) := hoff.closure_right hopen
  have hav : ∀ t, parentTrace d g t ∉ U := fun t ht => by
    rcases le_total t v with k | k
    · exact (hsub ht).2 ⟨t, ⟨zero_le, k⟩, rfl⟩
    · exact disjoint_left.1 hoff' ht (P212.trace_stay hd hg k)
  have h1 : U ⊆ IGBlueprint.D \ range (C.path hd) := fun z hz => ⟨(hsub hz).1, by
    rw [C.path_range hd]
    rintro (⟨t, rfl⟩ | rfl)
    · exact hav t hz
    · have h2 := mem_ball_zero_iff.1 (hsub hz).1
      have h3 : ‖d.2‖ = 1 := hd.2.1
      rw [h3] at h2; exact lt_irrefl _ h2⟩
  refine ⟨rationalPoint n, h1 hn, Subset.antisymm ((P112.comp_conn hUc).subset_connectedComponentIn hn h1) ?_⟩
  refine connectedComponentIn_mono _ (sdiff_subset_sdiff_right ?_)
  rw [C.path_range hd]
  rintro _ ⟨t, -, rfl⟩
  exact Or.inl ⟨t, rfl⟩

/-- **The children shrink.** -/
theorem Crit.regions_small (C : Crit h g) (hd : Marks d) {ε : ℝ} (hε : 0 < ε) :
    {n | (∃ x, rawCut 2 d g n = some x) ∧ ∃ z ∈ bornRegion d g (rationalPoint n), ∃ w ∈ bornRegion d g (rationalPoint n), ε < dist z w}.Finite := by
  have hloc := P103.wall_loc (C.path hd)
  have hK : IsCompact (pt '' P103.wall (C.path hd)) := (P103.wall_compact _).image P103.pt_emb.continuous
  have hδ0 : 0 < ε / 2 := by positivity
  have hf := MoT.S31T.finite_large_comps hK hδ0
  refine Set.Finite.of_finite_image (f := fun n => pt '' bornRegion d g (rationalPoint n)) (hf.subset ?_) ?_
  · rintro _ ⟨n, ⟨⟨x, hx⟩, z, hz, w, hw, hzw⟩, rfl⟩
    refine ⟨P103.comp_sphere _ (C.region_whole hd hx), ?_⟩
    refine lt_of_lt_of_le ?_ (Lib.N51_2Fin.le_diam (mem_image_of_mem pt hz) (mem_image_of_mem pt hw))
    refine lt_of_lt_of_le ?_ (Lib.CurveBorel.two_sarg_le_sdist _ _)
    have he : Lib.CurveBorel.sarg (pt z) (pt w) = ‖z - w‖ / (√(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2)) := rfl
    have hball : ∀ v ∈ bornRegion d g (rationalPoint n), ‖v‖ < 1 := fun v hv => mem_ball_zero_iff.1 ((P103.comp_facts (isCompact_range (C.path hd).continuous) (C.region_whole hd hx)).2.2 hv).1
    have hs : ∀ v ∈ bornRegion d g (rationalPoint n), √(1 + ‖v‖ ^ 2) ≤ √2 := fun v hv =>
      Real.sqrt_le_sqrt (by have := hball v hv; have := norm_nonneg v; nlinarith)
    have h1 : √(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2) ≤ 2 := by
      calc _ ≤ √2 * √2 := mul_le_mul (hs z hz) (hs w hw) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = _ := Real.mul_self_sqrt (by positivity)
    have h2 : ‖z - w‖ / 2 ≤ Lib.CurveBorel.sarg (pt z) (pt w) := by
      rw [he]; exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) h1
    rw [dist_eq_norm] at hzw
    have := Lib.CurveBorel.sarg_nonneg (pt z) (pt w)
    linarith
  · rintro i ⟨⟨x, hx⟩, -⟩ j ⟨⟨y, hy⟩, -⟩ e
    exact P100.raw_index hx hy (OnePoint.coe_injective.image_injective e)

/-- **The children are near their roots.** -/
theorem Crit.images_small (C : Crit h g) (hd : Marks d) {ε : ℝ} (hε : 0 < ε) :
    {n | ∃ x, rawCut 2 d g n = some x ∧ ∃ q, ε ≤ dist ((pinchChild 2 d g x).image q) (parentTrace d g x.time)}.Finite := by
  refine (C.regions_small hd (half_pos hε)).subset ?_
  rintro n ⟨x, hx, q, hq⟩
  refine ⟨⟨x, hx⟩, ?_⟩
  by_contra! k
  obtain ⟨-, hn, -, -, hch⟩ := P149.rawCut_component_data hx
  obtain ⟨-, -, i3, i4⟩ := P112.pinch_run hd C.gen.tame C.gen.full0 hx
  have hCh := P114.comp_cht hd C.gen.tame C.gen.full0 (P149.bornRegion_component hn)
  have hcl : ∀ z ∈ closure (bornRegion d g (rationalPoint n)), ∀ w ∈ closure (bornRegion d g (rationalPoint n)), dist z w ≤ ε / 2 := by
    intro z hz w hw
    have h0 : (z, w) ∈ closure (bornRegion d g (rationalPoint n) ×ˢ bornRegion d g (rationalPoint n)) := by rw [closure_prod_eq]; exact ⟨hz, hw⟩
    exact closure_minimal (t := {p : ℂ × ℂ | dist p.1 p.2 ≤ ε / 2}) (fun p hp => k p.1 hp.1 p.2 hp.2)
      (isClosed_le continuous_dist continuous_const) h0
  have h1 : (pinchChild 2 d g x).image q ∈ closure (bornRegion d g (rationalPoint n)) := by
    rw [← hCh.img, ← hch]
    exact ⟨_, mem_closedBall_zero_iff.2 (P91.label_mem _ i3 _).le, rfl⟩
  have h2 : parentTrace d g x.time ∈ closure (bornRegion d g (rationalPoint n)) := by
    have e : x.root = parentTrace d g x.time := by rw [(P100.raw_iff.1 hx).2.2]; rfl
    rw [← hCh.img, ← hch, ← e, ← i4]
    exact ⟨_, mem_closedBall_zero_iff.2 (le_of_eq i3), rfl⟩
  linarith [hcl _ h1 _ h2]

end CriticalFK.P472
