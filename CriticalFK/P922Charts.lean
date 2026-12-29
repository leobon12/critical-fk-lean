import CriticalFK.P922Exhaustion

/-! P922: the local chart readers are jointly measurable, including their
explicit values outside the safe-chart set. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P922

theorem measurableSet_chartSafe (x : ℂ) (n : ℕ) :
    MeasurableSet {g | chartSafe x n g} :=
  (measurableSet_eq_fun measurable_fst measurable_const).compl.inter
    (measurableSet_lt measurable_const (measurable_const.dist measurable_snd))

abbrev SafeGauge (x : ℂ) (n : ℕ) := {g : I01.AffineGauge // chartSafe x n g}

theorem chart_conf (x : ℂ) (n : ℕ) (g : SafeGauge x n) :
    MoT.Conf (fun z => (z - g.val.2) / g.val.1) (S15.germWindow x n) deletedPlane := by
  refine ⟨by fun_prop, ?_, ?_⟩
  · intro z _ w _ he
    exact sub_left_inj.mp ((div_left_inj' g.property.1).mp he)
  · intro z hz
    apply (P50.mem_deleted _).mpr
    apply div_ne_zero _ g.property.1
    apply sub_ne_zero.mpr
    intro he
    have hz' : dist z x < radius n := hz
    rw [he, dist_comm] at hz'
    exact (lt_asymm g.property.2 hz')

theorem measurable_chartComp (x : ℂ) (n : ℕ) :
    Measurable (fun p : S01.CylinderField × SafeGauge x n =>
      MoT.S03F1.comp (S15.germWindow x n)
        (fun z => (z - p.2.val.2) / p.2.val.1) p.1) := by
  exact Lib.N29_2.measurable_pullAdd_chartFamily
    (fun g : SafeGauge x n => fun z : ℂ => (z - g.val.2) / g.val.1) (fun _ _ => 0)
    (fun g => (chart_conf x n g).diff) (fun g => (chart_conf x n g).inj)
    (fun g => (chart_conf x n g).maps)
    (fun _ _ => (measurable_const.sub measurable_subtype_coe.snd).div
      measurable_subtype_coe.fst)
    (fun _ => continuousOn_const) (fun _ _ => measurable_const)

theorem measurable_chartCharge (x : ℂ) (n : ℕ) :
    Measurable (fun p : ChartSample => regular (S15.germWindow x n)
      (fun z => 2 * Real.log ‖z - p.1.2.2‖)) := by
  apply QLE.Gb.measurable_regular
  exact measurable_const.mul (Real.measurable_log.comp
    (measurable_snd.sub measurable_fst.fst.snd.snd).norm)

theorem measurable_chartRead (x : ℂ) (n : ℕ) : Measurable (chartRead x n) := by
  let A : Set ChartSample := {p | chartSafe x n p.1.2}
  have hA : MeasurableSet A :=
    (measurableSet_chartSafe x n).preimage measurable_fst.snd
  apply measurable_of_restrict_of_restrict_compl hA
  · change Measurable (fun p : A => chartRead x n p.val)
    let g : A → SafeGauge x n := fun p => ⟨p.val.1.2, p.property⟩
    have hg : Measurable g := measurable_subtype_coe.fst.snd.subtype_mk
    have hh : Measurable (fun p : A => shift p.val.1.1.1 p.val.2) :=
      Lib.N25_2.measurable_shiftMap.comp
        (measurable_subtype_coe.fst.fst.fst.prodMk measurable_subtype_coe.snd)
    have hc := (measurable_chartComp x n).comp (hh.prodMk hg)
    have hr := P342.meas_sub hc ((measurable_chartCharge x n).comp measurable_subtype_coe)
    have hj : Measurable (fun p : A => S10.localField (S15.germWindow x n) p.val.1.1.2) :=
      (P200.Aux.measurable_part (S15.germWindow x n)).comp measurable_subtype_coe.fst.fst.snd
    have he (p : A) : chartRead x n p.val =
        (MoT.S03F1.comp (S15.germWindow x n)
          (fun z => (z - p.val.1.2.2) / p.val.1.2.1) (shift p.val.1.1.1 p.val.2) -
            regular (S15.germWindow x n) (fun z => 2 * Real.log ‖z - p.val.1.2.2‖),
         S10.localField (S15.germWindow x n) p.val.1.1.2) := by
      simp only [chartRead, ite_eq_left (show chartSafe x n p.val.1.2 from p.property)]
    simp_rw [he]
    exact hr.prodMk hj
  · change Measurable (fun p : (Aᶜ : Set _) => chartRead x n p.val)
    have he (p : (Aᶜ : Set _)) : chartRead x n p.val =
        (0, S10.localField (S15.germWindow x n) p.val.1.1.2) := by
      simp only [chartRead, ite_eq_right (show ¬chartSafe x n p.val.1.2 from p.property)]
    simp_rw [he]
    exact measurable_const.prodMk
      ((P200.Aux.measurable_part (S15.germWindow x n)).comp
        measurable_subtype_coe.fst.fst.snd)

theorem measurable_markedRead (x : ℂ) (n : ℕ) : Measurable (markedRead x n) := by
  apply (measurable_chartRead x n).comp
  exact ((((P54.measurable_normalizedSampleField.comp measurable_fst.fst.fst).prodMk
    measurable_fst.fst.snd).prodMk measurable_fst.snd).prodMk measurable_snd)

end CriticalFK.P922

#print axioms CriticalFK.P922.measurable_chartRead
#print axioms CriticalFK.P922.measurable_markedRead
