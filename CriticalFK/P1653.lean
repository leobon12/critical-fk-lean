import CriticalFK.P1382Plan
import CriticalFK.P1653Fast
import CriticalFK.P1653Read

/-! P1653: `P1382.Gap5`. The Cauchy property of the placed pieces, for almost every m, passes to every recoupling which
follows suitable events. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1653
open I01 P1382

/-- Request, position in the request, test. -/
abbrev Index := ℕ × ℕ × ℕ

instance : SFinite mosaicMarkLaw := by
  have : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
  have : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance
  unfold mosaicMarkLaw; infer_instance

/-- A finite measure on marks and indices with the null sets of the marks. -/
def markIndexLaw : Measure (MosaicMarks × Index) := (mosaicMarkLaw.prod Measure.count).toFinite

instance : IsFiniteMeasure markIndexLaw := by unfold markIndexLaw; infer_instance

theorem ae_index (Q : MosaicMarks → Index → Prop) :
    (∀ᵐ z ∂markIndexLaw, Q z.1 z.2) ↔ ∀ᵐ m ∂mosaicMarkLaw, ∀ k, Q m k := by
  unfold markIndexLaw
  rw [ae_toFinite]
  constructor
  · intro h
    filter_upwards [Measure.ae_ae_of_ae_prod h] with m hm
    exact Measure.ae_count_iff.1 hm
  · intro h
    exact (Measure.quasiMeasurePreserving_fst.ae h).mono fun z hz => hz z.2

/-- One test of one piece: validity, not empty, distances to a dense sequence. -/
def test (P : ℝ) (s : RawStage) (m : MosaicMarks) (k : Index) : ℝ :=
  if AllValid P k.1 s.1 m then
    match k.2.2 with
    | 0 => 1
    | 1 => if (stageCell P k.1 k.2.1 s m).Nonempty then 1 else 0
    | n+2 => cut (TopologicalSpace.denseSeq ST1.Sphere n) (stageCell P k.1 k.2.1 s m)
  else 0

theorem test_measurable (P : ℝ) : Measurable (Function.uncurry fun s (z : MosaicMarks × Index) => test P s z.1 z.2) := by
  have h : Measurable fun p : (RawStage × MosaicMarks) × Index => test P p.1.1 p.1.2 p.2 := by
    refine measurable_from_prod_countable_left fun k => ?_
    obtain ⟨h, i, n⟩ := k
    refine Measurable.ite (measurableSet_setOfPred.2 ((allValid_measurable P h).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))) ?_ measurable_const
    rcases n with _ | _ | n
    · exact measurable_const
    · exact Measurable.ite (measurableSet_setOfPred.2 (nonempty_measurable P h i)) measurable_const measurable_const
    · exact cut_measurable P h i _
  exact h.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd))

theorem test_bound (P : ℝ) (s : RawStage) (m : MosaicMarks) (k : Index) : |test P s m k| ≤ 1 := by
  obtain ⟨h, i, n⟩ := k
  unfold test
  split
  · rcases n with _ | _ | n
    · simp
    · dsimp only; split <;> simp
    · exact abs_le.2 ⟨by linarith [cut_nonneg (TopologicalSpace.denseSeq ST1.Sphere n) (stageCell P h i s m)],
        min_le_left _ _⟩
  · simp

theorem test_part (P : ℝ) (s s' : RawStage) (h : partOf s = partOf s') : test P s = test P s' := by
  obtain ⟨x, c, l⟩ := s
  obtain ⟨x', c', l'⟩ := s'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  rfl

variable {Ω : Type} [MeasurableSpace Ω]

/-- The placed piece in the text of `PrimaryObservationCauchy`. -/
theorem stageCell_raw (x : RawSurfaceData Ω) (ω : Ω) (j h i : ℕ) (m : MosaicMarks) :
    stageCell (x.primary.scale j) h i (rawStage x j ω) m =
      (((finiteMosaicPieces (x.primary.finite j ω) (x.primary.scale j) h m)[i]?).map
        (fun q => x.primary.placement ω j '' q.cell)).getD ∅ := by
  refine congrArg (fun f => (((finiteMosaicPieces (x.primary.finite j ω) (x.primary.scale j) h m)[i]?).map
    f).getD ∅) (funext fun q => ?_)
  refine (image_image _ _ q.cell).trans (image_congr fun p _ => ?_)
  refine (Homeomorph.symm_apply_eq _).2 ((P703.primary_spec x.primary ω j _).trans ?_).symm
  exact congrArg _ ((x.primary.placement ω j).symm_apply_apply p)

/-- The clause for one mark: where validity settles, the tests converge exactly if the clause holds. -/
theorem tests_converge {x : RawSurfaceData Ω} {ω : Ω} {m : MosaicMarks} {h : ℕ}
    (hs : (∃ᶠ j in atTop, P542.PiecesValid x.primary ω h m j) → ∀ᶠ j in atTop, P542.PiecesValid x.primary ω h m j)
    (hc : (∀ᶠ j in atTop, P542.PiecesValid x.primary ω h m j) → ∀ i < (mosaicRequests h).length,
      SetCauchy fun j => stageCell (x.primary.scale j) h i (rawStage x j ω) m) (i n : ℕ) :
    ∃ l, Tendsto (fun j => test (x.primary.scale j) (rawStage x j ω) m (h,i,n)) atTop (𝓝 l) := by
  by_cases hf : ∃ᶠ j in atTop, P542.PiecesValid x.primary ω h m j
  swap
  · refine ⟨0, tendsto_const_nhds.congr' ((not_frequently.1 hf).mono fun j hj => ?_)⟩
    exact (ite_eq_right hj).symm
  have hv := hs hf
  have hC : SetCauchy fun j => stageCell (x.primary.scale j) h i (rawStage x j ω) m := by
    by_cases hi : i < (mosaicRequests h).length
    · exact hc hv i hi
    · have : ∀ j, stageCell (x.primary.scale j) h i (rawStage x j ω) m = ∅ := fun j => by
        have : (finiteMosaicPieces (rawStage x j ω).1 (x.primary.scale j) h m)[i]? = none :=
          List.getElem?_eq_none (by simpa [finiteMosaicPieces] using hi)
        rw [stageCell, this]; rfl
      exact fun ε _ => ⟨0, fun j _ k _ => by simp [this]⟩
  have key : ∀ (f : ℕ → ℝ) (l : ℝ), Tendsto f atTop (𝓝 l) →
      (∀ᶠ j in atTop, AllValid (x.primary.scale j) h (rawStage x j ω).1 m →
        test (x.primary.scale j) (rawStage x j ω) m (h,i,n) = f j) →
      ∃ l, Tendsto (fun j => test (x.primary.scale j) (rawStage x j ω) m (h,i,n)) atTop (𝓝 l) := fun f l hl he =>
    ⟨l, hl.congr' ((hv.and he).mono fun j hj => (hj.2 hj.1).symm)⟩
  rcases n with _ | _ | n
  · exact key (fun _ => 1) 1 tendsto_const_nhds (Eventually.of_forall fun j hj => ite_eq_left hj)
  · rcases flag_settles hC with h1 | h1
    · exact key (fun _ => 1) 1 tendsto_const_nhds (h1.mono fun j h2 hj => (ite_eq_left hj).trans (ite_eq_left h2))
    · exact key (fun _ => 0) 0 tendsto_const_nhds (h1.mono fun j h2 hj =>
        (ite_eq_left hj).trans (ite_eq_right (not_nonempty_iff_eq_empty.2 h2)))
  · obtain ⟨l, hl⟩ := cut_converges hC (TopologicalSpace.denseSeq ST1.Sphere n)
    exact key _ l hl (Eventually.of_forall fun j hj => ite_eq_left hj)

theorem cauchy_of_tests {x : RawSurfaceData Ω} {ω : Ω} {m : MosaicMarks} {h i : ℕ}
    (hv : ∀ᶠ j in atTop, P542.PiecesValid x.primary ω h m j)
    (ht : ∀ n, ∃ l, Tendsto (fun j => test (x.primary.scale j) (rawStage x j ω) m (h,i,n)) atTop (𝓝 l)) :
    SetCauchy fun j => stageCell (x.primary.scale j) h i (rawStage x j ω) m := by
  refine setCauchy_of_cuts (TopologicalSpace.denseRange_denseSeq ST1.Sphere) ?_ fun n => ?_
  · obtain ⟨l, hl⟩ := ht 1
    have h1 : ∀ᶠ j in atTop, test (x.primary.scale j) (rawStage x j ω) m (h,i,1) =
        if (stageCell (x.primary.scale j) h i (rawStage x j ω) m).Nonempty then 1 else 0 :=
      hv.mono fun j hj => ite_eq_left hj
    have h2 := hl.congr' h1
    rcases lt_or_ge (1/2 : ℝ) l with h3 | h3
    · refine .inl ((h2.eventually_const_lt h3).mono fun j hj => ?_)
      by_contra h4
      rw [ite_eq_right h4] at hj; norm_num at hj
    · refine .inr ((h2.eventually_lt_const (show l < 1 by linarith)).mono fun j hj => ?_)
      by_contra h4
      rw [ite_eq_left (nonempty_iff_ne_empty.2 h4)] at hj; exact lt_irrefl _ hj
  · obtain ⟨l, hl⟩ := ht (n+2)
    exact ⟨l, hl.congr' (hv.mono fun j hj => ite_eq_left hj)⟩

/-- For surfaces with a Cauchy property only: the clause passes. -/
theorem transfer {x : RawSurfaceData Ω} [IsProbabilityMeasure x.primary.law]
    (hx : ∀ j, Measurable (rawStage x j)) (hs : P542.Settled x.primary) (hc : PrimaryObservationCauchy x.primary) :
    ∃ e : Events Ω, e.Valid x ∧ ∀ (Ω' : Type) [MeasurableSpace Ω'] (y : RawSurfaceData Ω') (r : ℕ → ℕ),
      Follows x e y r → PrimaryObservationCauchy y.primary := by
  obtain ⟨e, he, h⟩ := fast markIndexLaw x hx (fun i s z => test (x.primary.scale i) s z.1 z.2)
    (fun i => test_measurable _) (fun i s s' h => funext fun z => congrFun (congrFun (test_part _ s s' h) z.1) z.2)
    (fun i s z => test_bound _ _ _ _) (by
      filter_upwards [ae_all_iff.2 hs, ae_all_iff.2 hc] with ω h1 h2
      refine (ae_index fun m k => ∃ l, Tendsto (fun j => test (x.primary.scale j) (rawStage x j ω) m k) atTop (𝓝 l)).2 ?_
      filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2] with m h3 h4
      rintro ⟨h, i, n⟩
      refine tests_converge (h3 h).1 (fun hv i hi => ?_) i n
      simp only [stageCell_raw]
      exact h4 h hv i hi)
  refine ⟨e, he, fun Ω' _ y r hf k => ?_⟩
  obtain ⟨π, -, -, -, h1⟩ := h Ω' y r hf
  have hsc : ∀ j, x.primary.scale (r j) = y.primary.scale j := fun j => (congrFun hf.2.2.1 j).symm
  filter_upwards [h1] with ω h2
  filter_upwards [(ae_index fun m k => ∃ l,
      Tendsto (fun j => test (x.primary.scale j) (rawStage x j (π ω)) m k) atTop (𝓝 l) ∧
      Tendsto (fun j => test (x.primary.scale (r j)) (rawStage y j ω) m k) atTop (𝓝 l)).1 h2] with m h3 hv i hi
  have h4 : SetCauchy fun j => stageCell (y.primary.scale j) k i (rawStage y j ω) m :=
    cauchy_of_tests hv fun n => by
      obtain ⟨l, -, hl⟩ := h3 (k,i,n)
      simp only [hsc] at hl
      exact ⟨l, hl⟩
  simp only [stageCell_raw] at h4
  exact h4

theorem surface_cauchy {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    PrimaryObservationCauchy x.primary := by
  cases κ with
  | free => obtain ⟨⟨⟨⟨-, -, -, -, -, -, -, -, -, -, -, h⟩, -⟩, -⟩, -⟩ := hx; exact h
  | unit n => obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, h⟩, -⟩ := hx; exact h

/-- **Gap 5 of the plan of P1382.** -/
theorem Gap5_of : CriticalFK.P1382.Gap5 := by
  intro κ Ω _ x hx hs
  have := (P589.surface_core κ x hx).1
  exact transfer (stage_measurable hx) hs (surface_cauchy hx)

#print axioms Gap5_of
end CriticalFK.P1653
