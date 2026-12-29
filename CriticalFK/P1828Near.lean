import CriticalFK.P704Near
import CriticalFK.P1386Transfer
import CriticalFK.P1386Main
import CriticalFK.P556Quarter
import CriticalFK.P1631Final
import CriticalFK.P1620

/-! P1828: the uniformized finite maps, moved to the chart of the marks, are near the identity in probability (`marksNear_of`).
Along every subsequence a further one is coupled again so that all lengths converge with unit one; there P8.5 gives convergence of
the charts, and this passes back, because the distance is read from the chart of one stage alone (`P1386.gapTo`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1828
open I01 P704

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Distance of one stage of x in the chart of the marks to the identity. -/
def stray (x : RawSurfaceData Ω) (j : ℕ) (ω : Ω) : ℝ≥0∞ := P703.gap (rawStage x j ω)

theorem stray_measurable {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) (j : ℕ) : Measurable (stray x j) :=
  P703.measurable_gap.comp (P1382.stage_measurable hx j)

theorem dist_le_stray (x : RawSurfaceData Ω) (j : ℕ) (ω : Ω) (z : ST1.Sphere) :
    ENNReal.ofReal (dist (surfaceMap .marks x ω j z) z) ≤ stray x j ω := by
  have e : surfaceMap .marks x ω j z = S16.prescribedNormalization (x.sphere ω).1.2
      ((primaryCoordinate x.primary ω j).symm z) := by simp [surfaceMap, stageMap, gaugeMap]
  rw [e]
  exact P703.off_le_gap (rawStage x j ω) z

/-- Transfer of the distance to the identity along a recoupling which keeps the charts. -/
theorem transfer_gap {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {r : ℕ → ℕ} (hr : StrictMono r)
    [IsProbabilityMeasure x.primary.law] [IsProbabilityMeasure y.primary.law] (hs : P1384.SameCharts x y r)
    (h : ∀ᵐ ω ∂y.primary.law, Tendsto (fun j => P1386.gapTo (Homeomorph.refl _) (P1386.inv (primaryCoordinate y.primary ω) j))
      atTop (𝓝 0)) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂x.primary.law,
        Tendsto (fun j => P1386.gapTo (Homeomorph.refl _) (P1386.inv (primaryCoordinate x.primary ω) (φ j))) atTop (𝓝 0) := by
  let _ : MeasurableSpace SphereContinuous := borel _
  let G : SphereContinuous → ℝ≥0∞ := P1386.gapTo (Homeomorph.refl _)
  have hg : Measurable fun g => (G g).toReal := (P1386.measurable_gapTo _).ennreal_toReal
  have h1 : TendstoInMeasure y.primary.law (fun j ω => (G (rawStage y j ω).2.1.2).toReal) atTop fun _ => (0 : ℝ) := by
    refine tendstoInMeasure_of_tendsto_ae
      (fun j => (hg.comp (hs j).2.1).aestronglyMeasurable) (h.mono fun ω hω => ?_)
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hω
  have h2 : TendstoInMeasure x.primary.law (fun j ω => (G (rawStage x (r j) ω).2.1.2).toReal) atTop fun _ => (0 : ℝ) := by
    intro ε hε
    refine (h1 ε hε).congr fun j => ?_
    have hm : MeasurableSet {g : SphereContinuous | ε ≤ edist (G g).toReal 0} :=
      measurableSet_le measurable_const (hg.edist measurable_const)
    have e := congrArg (fun μ => μ {g : SphereContinuous | ε ≤ edist (G g).toReal 0}) (hs j).2.2
    rw [Measure.map_apply (hs j).2.1 hm, Measure.map_apply (hs j).1 hm] at e
    exact e
  obtain ⟨ns, hns, h3⟩ := h2.exists_seq_tendsto_ae
  refine ⟨fun j => r (ns j), hr.comp hns, h3.mono fun ω hω => ?_⟩
  exact (ENNReal.tendsto_toReal_iff (fun j => P1386.gapTo_ne_top _ _) ENNReal.zero_ne_top).1 hω

/-- A recoupling of any surface in which all readings converge, with length unit one. -/
theorem recoupling (t : S48.TreeExists) (f : S48.FanTheorem) {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x)
    (hsh : κ.Shared x) : ∃ (κ' : SurfaceKind) (Ω' : Type) (_ : MeasurableSpace Ω') (y : RawSurfaceData Ω') (r : ℕ → ℕ)
      (T : CostUnits), StrictMono r ∧ IsSurface κ' y ∧ κ'.Shared y ∧ P1384.SameCharts x y r ∧ T.Positive ∧
        (∀ j, T.length 0 j = 1) ∧ HasSurfaceLimits y T := by
  cases κ with
  | free =>
    let T : CostUnits := ⟨fun _ _ => 1, fun _ _ => 1⟩
    have hT : T.Positive := fun _ _ => ⟨one_pos, one_pos⟩
    obtain ⟨Ω', m, y, r, hr, hy, he, hs, hl⟩ := P556.free_recoupling t f hx hT
    exact ⟨.free, Ω', m, y, r, T.restrict r, hr, hy, SurfaceKind.Shared.congr (κ := .free) hsh he, hs,
      fun _ _ => ⟨one_pos, one_pos⟩, fun _ => rfl, hl⟩
  | unit n =>
    obtain ⟨Ω', m, y, r, hr, hy, hs, hl⟩ := P1631.Gap1_of t f n Ω x hx
    exact ⟨.unit (n ∘ r), Ω', m, y, r, _, hr, hy, trivial, hs, fun _ j => ⟨b_pos _, one_pos⟩, fun _ => rfl, hl⟩

/-- Along some subsequence the charts converge at almost every sample. -/
theorem exists_near (t : S48.TreeExists) (f : S48.FanTheorem) (hP : P8_5_surface) {κ : SurfaceKind} {x : RawSurfaceData Ω}
    (hx : IsSurface κ x) (hsh : κ.Shared x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂x.primary.law, Tendsto (fun j => stray x (φ j) ω) atTop (𝓝 0) := by
  obtain ⟨κ', Ω', m, y, r, T, hr, hy, hys, hs, hT, h1, hl⟩ := recoupling t f hx hsh
  have := (P703.surface_basic hx).1
  have := (P703.surface_basic hy).1
  have hy1 : ∀ᵐ ω ∂y.primary.law,
      Tendsto (fun j => P1386.gapTo (Homeomorph.refl _) (P1386.inv (primaryCoordinate y.primary ω) j)) atTop (𝓝 0) := by
    filter_upwards [(hP κ' Ω' y T hy hys hT hl).2 ⟨0, h1⟩, P703.surface_marks hy, P1386.places_tendsto hy] with ω a b c
    refine P1386.gapTo_tendsto b c (P1386.places_spec y ω) (Homeomorph.refl _) (s := id) tendsto_id ?_
    have hu := (CompactSpace.uniformContinuous_of_continuous
      (S16.prescribedNormalization (y.sphere ω).1.2).continuous).comp_tendstoUniformly a.2
    intro u hv
    filter_upwards [hu u hv] with j hj z
    have := hj z
    rwa [Function.comp_apply, Homeomorph.apply_symm_apply] at this
  obtain ⟨φ, hφ, h2⟩ := transfer_gap hr hs hy1
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [h2, P703.surface_marks hx, P1386.places_tendsto hx] with ω h3 h4 h5
  have h6 := P1386.limit_of_gapTo h4 h5 (P1386.places_spec x ω) (c := Homeomorph.refl _) hφ.tendsto_atTop h3
  have h7 := P703.inverses_converge h6
  exact P703.gap_tendsto (y := x.restrict φ) h7

theorem stage_restrict (x : RawSurfaceData Ω) (r : ℕ → ℕ) (j : ℕ) (ω : Ω) : rawStage (x.restrict r) j ω = rawStage x (r j) ω := rfl

/-- The distances go to zero in probability. -/
theorem stray_tendsto (t : S48.TreeExists) (f : S48.FanTheorem) (hP : P8_5_surface) {κ : SurfaceKind} {x : RawSurfaceData Ω}
    (hx : IsSurface κ x) (hsh : κ.Shared x) {r : ℕ → ℕ} (hr : StrictMono r) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂x.primary.law, Tendsto (fun j => stray x (r (φ j)) ω) atTop (𝓝 0) := by
  have h1 : IsSurface (κ.restrict r) (x.restrict r) := P542.surface_restrict hx (P1620.settled t f hx) hr
  obtain ⟨φ, hφ, h⟩ := exists_near t f hP h1 (hsh.restrict r)
  refine ⟨φ, hφ, ?_⟩
  have h2 : ∀ᵐ ω ∂x.primary.law, Tendsto (fun j => stray (x.restrict r) (φ j) ω) atTop (𝓝 0) := h
  filter_upwards [h2] with ω hω
  refine hω.congr fun j => ?_
  unfold stray
  exact congrArg P703.gap (stage_restrict x r (φ j) ω)

theorem marksNear_of (t : S48.TreeExists) (f : S48.FanTheorem) (hP : P8_5_surface) {κ : SurfaceKind} {x : RawSurfaceData Ω}
    (hx : IsSurface κ x) (hsh : κ.Shared x) : MarksNear x := by
  have := (P703.surface_basic hx).1
  intro ε hε
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨c, hc, hnc⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨φ, hφ, h⟩ := stray_tendsto t f hP hx hsh hnc
  refine ⟨c ∘ φ, ?_⟩
  have h0 : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.2 hε
  have h1 := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := x.primary.law) (A := (∅ : Set Ω)) atTop .empty
    (As := fun j => {ω | ENNReal.ofReal ε < stray x (ns (c (φ j))) ω})
    (fun j => measurableSet_lt measurable_const (stray_measurable hx _)) (h.mono fun ω hω => by
      filter_upwards [hω.eventually (gt_mem_nhds h0)] with j hj
      simpa using hj.le)
  rw [measure_empty] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun j => measure_mono ?_
  rintro ω ⟨z, hz⟩
  exact ((ENNReal.ofReal_lt_ofReal_iff (hε.trans hz)).2 hz).trans_le (dist_le_stray x _ ω z)

end CriticalFK.P1828
#print axioms CriticalFK.P1828.marksNear_of
