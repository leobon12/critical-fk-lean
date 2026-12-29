import CriticalFK.P2175Clauses
import CriticalFK.P534Mosaic
import CriticalFK.P1654Read

/-! P2175: the mosaic limits of the copy. Cells and stars converge by the Cauchy clause and the flag mesh of the copy (as in `P534.unit_mosaics`);
areas and perimeters are Borel readings of (finite map, marks) (`P1654Read`), so their convergence passes from x to the copy. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2175
open I01 P557 P1641

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

theorem tendsto_measurable {X V : Type*} [MeasurableSpace X] [TopologicalSpace V] [TopologicalSpace.MetrizableSpace V]
    [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V] {f : ℕ → X → V} {g : X → V} (hf : ∀ j, Measurable (f j))
    (hg : Measurable g) : Measurable fun e => Tendsto (fun j => f j e) atTop (𝓝 (g e)) := by
  let _ : MetricSpace V := TopologicalSpace.metrizableSpaceMetric _
  simp only [tendsto_iff_dist_tendsto_zero (α := V)]
  exact measurableSet_setOfPred.1 (measurableSet_tendsto (𝓝 (0 : ℝ)) fun j => (hf j).dist hg)

/-- Areas and perimeters of the pieces converge, for one mark. -/
def Sizes (P : ℕ → ℝ) (h : ℕ) (z : ℕ → PalmSample) (m : MosaicMarks) : Prop :=
  (∀ᶠ j in atTop, finiteMosaicAdmissible (z j) (P j) h m) → ∀ i, i < (mosaicRequests h).length →
    Tendsto (fun j => P1654.areaAt (P j) h i (z j) m) atTop (𝓝 (liminf (fun j => P1654.areaAt (P j) h i (z j) m) atTop)) ∧
    Tendsto (fun j => P1654.rimAt (P j) h i (z j) m) atTop (𝓝 (liminf (fun j => P1654.rimAt (P j) h i (z j) m) atTop))

theorem sizes_measurable (P : ℕ → ℝ) (h : ℕ) :
    Measurable fun z : Rec × MosaicMarks => Sizes P h (fun j => (z.1.1 j).1) z.2 := by
  have hz (j : ℕ) : Measurable fun z : Rec × MosaicMarks => ((z.1.1 j).1,z.2) :=
    ((finite_measurable j).comp measurable_fst).prodMk measurable_snd
  have ha (i j : ℕ) := (P1654.areaAt_measurable (P j) h i).comp (hz j)
  have hr (i j : ℕ) := (P1654.rimAt_measurable (P j) h i).comp (hz j)
  refine (eventually_measurable fun j => (P1115.admissible_measurable (P j) h).comp (hz j)).imp
    (Measurable.forall fun i => measurable_const.imp (Measurable.and ?_ ?_))
  · exact tendsto_measurable (ha i) (Measurable.liminf (ha i))
  · exact tendsto_measurable (hr i) (Measurable.liminf (hr i))

theorem rebuilt_mosaics (h9 : CriticalFK.S08.P5_9) (hC : CriticalFK.S02.CLE4SphereLaw) (hx : Core x) :
    HasMosaicLimits (rebuilt x).primary := by
  have hf : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  intro h
  have hs : ∀ᵐ e ∂lawOf x, ∀ᵐ m ∂mosaicMarkLaw, Sizes x.primary.scale h (fun j => (e.1 j).1) m := by
    refine ae_rebuilt' hx ?_ ?_
    · have hS : MeasurableSet {z : Rec × MosaicMarks | ¬ Sizes x.primary.scale h (fun j => (z.1.1 j).1) z.2} :=
        (measurableSet_setOfPred.2 (sizes_measurable x.primary.scale h)).compl
      exact measurableSet_setOfPred.1 (measurable_measure_prodMk_left (ν := mosaicMarkLaw) hS (measurableSet_singleton 0))
    · filter_upwards [hx.mos h] with ω hω
      filter_upwards [hω] with m hm hadm i hi
      exact (hm hadm i hi).2.2
  change ∀ᵐ e ∂lawOf x, _
  filter_upwards [hs, rebuilt_cauchy hx h, rebuilt_spatial h9 hC hx] with e a b c
  filter_upwards [a, b] with m a b hadm i hi
  have hl : P1311.Legal (rebuilt x).primary e m h := hadm.mono fun j hj => hj.2.1
  have c1 := P538.spatialSetLimit_of_cauchy (b hl i hi)
  refine ⟨c1,?_,a hadm i hi⟩
  refine P538.spatialSetLimit_of_enlargement c1 (fun j => P538.retainedCell_subset_star (rebuilt x).primary j e h m i) fun ε hε => ?_
  filter_upwards [P538.star_near_cell c.2.1 hε] with j hj
  exact hj h m i

end CriticalFK.P2175
