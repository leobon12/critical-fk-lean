import CriticalFK.P1333Cluster

/-! `P1297.Gap4`: bridge lifting. Tightness of the whole record and convergence of its scalar part
give convergence of the whole record. The only input is the named step `I01.BlockReadoutBorel`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped BoundedContinuousFunction
namespace CriticalFK.P1333
open I01

theorem lift_cauchy (hB : I01.BlockReadoutBorel) (c : FiniteChartCode) (hc : c.Separable)
    {P : ℕ → ℝ} (hP1 : ∀ j, 1 < P j) (hP : Tendsto P atTop atTop)
    (r : ℕ → (b : Fin c.blocks) → LocalReading c b) (hr : ∀ j b, Measurable (r j b))
    (ht : IsTightMeasureSet (range fun j => completedRecordLaw c (P j) (r j)))
    (hs : ∀ f : P1297.ScalarRecord c →ᵇ ℝ,
      CauchySeq fun j => ∫ e, f e ∂P1297.scalarRecordLaw c (P j) (r j))
    (f : ChartRecord c →ᵇ ℝ) :
    CauchySeq fun j => ∫ e, f e ∂completedRecordLaw c (P j) (r j) := by
  have hm := (splitRecord_continuous c).measurable
  have hp := fun j => P1297.completedRecord_probability hB c (P j) (r j) (hr j)
  have hts : IsTightMeasureSet (range fun j => P1297.scalarRecordLaw c (P j) (r j)) := by
    have := ht.map (P1297.scalarRecord_continuous c)
    rwa [← range_comp] at this
  have htx : IsTightMeasureSet (range fun j => (completedRecordLaw c (P j) (r j)).map
      (splitRecord c)) := by
    have := ht.map (splitRecord_continuous c)
    rwa [← range_comp] at this
  obtain ⟨S, hSp, hS⟩ := P1297.weakLimit_of_tight_cauchy _
    (fun j => P1297.scalarRecordLaw_probability hB c (P j) (r j) (hr j)) hts hs
  have h := cauchy_of_unique (fun j => (completedRecordLaw c (P j) (r j)).map (splitRecord c))
    (fun j => (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 (hp j)) htx
    (cluster_unique hB c hP1 hP r hr S hSp hS)
    (f.compContinuous ⟨_, glueRecord_continuous c⟩)
  convert h using 2 with j
  symm
  have hrec := P562.recordOf_measurable hB c (P j) (r j) (hr j)
  have hg : Measurable fun x => f (glueRecord c x) :=
    f.continuous.measurable.comp (glueRecord_continuous c).measurable
  change ∫ x, f (glueRecord c x) ∂(completedRecordLaw c (P j) (r j)).map (splitRecord c) = _
  rw [integral_map hm.aemeasurable hg.aestronglyMeasurable]
  unfold completedRecordLaw
  rw [integral_map (f := fun e => f (glueRecord c (splitRecord c e))) hrec.aemeasurable
      (hg.comp hm).aestronglyMeasurable,
    integral_map hrec.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  simp only [glue_split c hc]

theorem Gap4_of (hB : I01.BlockReadoutBorel) : CriticalFK.P1297.Gap4 := by
  intro Ω _ p F L hex c hc ht hs f
  have hP : Tendsto p.scale atTop atTop := hex.1.1.1
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hP.eventually (eventually_gt_atTop 1))
  have hshift : Tendsto (fun j : ℕ => j + J) atTop atTop := tendsto_add_atTop_nat J
  have h := lift_cauchy hB c hc (P := fun j => p.scale (j + J)) (fun j => hJ _ (by omega))
    (hP.comp hshift) (fun j => F (j + J) c) (fun j => hex.2.1.1 (j + J) c)
    (ht.subset (by rintro _ ⟨j, rfl⟩; exact mem_range_self (j + J)))
    (fun f => (hs f).comp_tendsto hshift) f
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete h
  exact ((tendsto_add_atTop_iff_nat (f := fun j => ∫ e, f e ∂completedRecordLaw c (p.scale j)
    (F j c)) J).1 hx).cauchySeq

end CriticalFK.P1333
