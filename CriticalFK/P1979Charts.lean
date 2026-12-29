import CriticalFK.P1979Law
import CriticalFK.P1945

/-! P1979: **the scalar clauses of `P1854.ChartLaws` for the scene with the new length**: charts, numbers, root caller, closing points. The numbers do not change, the charts
are multiplied by a random variable. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1979
open P1854
open S11 (QuantumChart)
open P1945 (Two twoLaw descend)

theorem regrow_meas : Measurable fun x : ℝ × QuantumChart => regrow x.1 x.2 := by
  have h1 : Measurable fun x : ℝ × QuantumChart => x.2.disk := P231.measurable_disk.comp measurable_snd
  have h2 : Measurable fun x : ℝ × QuantumChart => x.2.chart := (measurable_snd.comp (comap_measurable fun q : QuantumChart => (q.disk,q.chart))).comp measurable_snd
  have h3 : MeasurableSet {x : ℝ × QuantumChart | (x.2.disk.2.2 : Measure ℂ) univ = 0} :=
    ((Measure.measurable_coe MeasurableSet.univ).comp (measurable_subtype_coe.comp h1.snd.snd)) (measurableSet_singleton 0)
  refine Measurable.ite h3 measurable_snd ?_
  exact chart_meas (P494.measurable_scaleDisk.comp ((measurable_fst.pow_const 2).prodMk h1)) h2

variable {Λ Λ' : Measure Scene} (hΛ : IsScene Λ) (hs : IsSeen Λ Λ') (hN : ∀ᵐ p ∂Λ.prod tapesLaw, NodesAt p.1 p.2)
include hΛ hs hN

/-- The chart of the new scene, on the sample space of the old one. -/
theorem pick_seen : ∀ᵐ p ∂Λ'.prod tapesLaw, ∀ n, pick (unit p.1) p.2 n = regrow (unitLen p.1 / p.1.len) (pick p.1 p.2 n) := by
  filter_upwards [old_ae hΛ hs hN] with p a n
  exact pick_eq a.1 a.2.1 a.2.2 n

theorem picks_seen (hC : ChartLaws Λ) (n : ℕ) : AEMeasurable (fun p : Scene × Tapes => pick (unit p.1) p.2 n) (Λ'.prod tapesLaw) := by
  have l : Measurable Scene.len := by unfold Scene.len; fun_prop
  have m : Measurable fun p : Scene × Tapes => unitLen p.1 / p.1.len := (unitLen_meas.comp measurable_fst).div (l.comp measurable_fst)
  refine (regrow_meas.comp_aemeasurable (m.aemeasurable.prodMk ((hC.picks n).mono_ac hs.two))).congr ?_
  exact (pick_seen hΛ hs hN).mono fun p hp => (hp n).symm

omit hΛ hN in
/-- Measurability goes over to the new law. -/
theorem down {X : Type} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X] [Nonempty X] {f : Scene × Tapes → X}
    (h : AEMeasurable (fun p => f (unitT p)) (Λ'.prod tapesLaw)) : AEMeasurable f ((Λ'.map unit).prod tapesLaw) := by
  have := hs.prob
  have := sample_borel
  rw [← (unitT_pres (Λ' := Λ')).map_eq]
  exact descend unitT_meas.aemeasurable h

theorem picks_unit (hC : ChartLaws Λ) (n : ℕ) : AEMeasurable (fun p : Scene × Tapes => pick p.1 p.2 n) ((Λ'.map unit).prod tapesLaw) := by
  have := P227.quantum_standard
  have : Nonempty QuantumChart := ⟨⟨(0,0,0),ContinuousMap.const _ pole⟩⟩
  exact down hs (picks_seen hΛ hs hN hC n)

theorem numbers_unit (hC : ChartLaws Λ) (A : Adr) : AEMeasurable (fun p : Scene × Tapes => number p.1 p.2 A) ((Λ'.map unit).prod tapesLaw) := by
  refine down hs (((hC.numbers A).mono_ac hs.two).congr ?_)
  filter_upwards [old_ae hΛ hs hN] with p a
  exact (number_eq a.1 a.2.1 a.2.2 A).symm

theorem base_unit (hC : ChartLaws Λ) : AEMeasurable (fun p : Scene × Tapes => baseOf p.1 p.2) ((Λ'.map unit).prod tapesLaw) :=
  (P1945.field_meas.comp measurable_fst).aemeasurable.prodMk ((P1854.real_meas.comp measurable_fst).aemeasurable.prodMk
    ((P1945.wall_meas.comp measurable_fst).aemeasurable.prodMk (aemeasurable_pi_iff.2 (picks_unit hΛ hs hN hC))))

theorem root_unit (hC : ChartLaws Λ) :
    AEMeasurable (fun d : K13.Base => K13.rootCaller (K13.withBase d) true) (((Λ'.map unit).prod tapesLaw).map fun p => baseOf p.1 p.2) := by
  have := hs.prob
  have := P1945.scene_borel
  have := sample_borel
  have : IsProbabilityMeasure (Λ'.map unit) := (Measure.isProbabilityMeasure_map_iff unit_meas.aemeasurable).2 inferInstance
  have b1 : StandardBorelSpace S10.AuxiliaryField := P206.auxiliary_standardBorel
  have b2 := P227.quantum_standard
  have b3 : StandardBorelSpace K13.Base := inferInstance
  refine descend (base_unit hΛ hs hN hC) ?_
  refine down hs ?_
  have h1 : AEMeasurable (fun p : Scene × Tapes => K13.rootCaller (K13.withBase (baseOf p.1 p.2)) true) (Λ.prod tapesLaw) :=
    hC.root.comp_aemeasurable (base_meas hC)
  exact h1.mono_ac hs.two

/-- **The closing points.** -/
theorem touch_unit (hC : ChartLaws Λ) (A : Adr) :
    AEMeasurable (fun q : Two => touchLabel q.1.1.1 q.1.1.2 (q.1.1.1.turn q.1.2) q.2 A) (((((Λ'.map unit).prod tapesLaw).prod unif).prod tapesLaw)) := by
  have p0 := hs.prob
  have p1 := hΛ.prob
  have := sample_borel
  have b : StandardBorelSpace Two := inferInstance
  let V : Two → Two := fun q => ((unitT q.1.1,q.1.2),q.2)
  have hV : MeasurePreserving V (((Λ'.prod tapesLaw).prod unif).prod tapesLaw) (((((Λ'.map unit).prod tapesLaw).prod unif).prod tapesLaw)) :=
    ((unitT_pres (Λ' := Λ')).prod (MeasurePreserving.id unif)).prod (MeasurePreserving.id tapesLaw)
  have small : ((Λ'.prod tapesLaw).prod unif).prod tapesLaw ≪ ((Λ.prod tapesLaw).prod unif).prod tapesLaw :=
    (hs.two.prod Measure.AbsolutelyContinuous.rfl).prod Measure.AbsolutelyContinuous.rfl
  rw [← hV.map_eq]
  refine descend hV.measurable.aemeasurable (((hC.touch A).mono_ac small).congr ?_)
  -- the two samples of nodes
  have t : MeasurePreserving (fun p : Scene × ℝ => p.1.turn p.2) (Λ.prod unif) Λ := by
    refine ⟨turn_meas.fst, ?_⟩
    have e := congrArg (Measure.map Prod.fst) hΛ.turned
    rw [Measure.map_map measurable_fst turn_meas, Measure.map_fst_prod, measure_univ, one_smul] at e
    exact e
  have r : MeasurePreserving (fun p : (Scene × Tapes) × ℝ => (p.1.1,p.2)) ((Λ.prod tapesLaw).prod unif) (Λ.prod unif) :=
    (measurePreserving_fst (μ := Λ) (ν := tapesLaw)).prod (MeasurePreserving.id unif)
  have t2 : MeasurePreserving (fun q : Two => (q.1.1.1.turn q.1.2,q.2)) (((Λ.prod tapesLaw).prod unif).prod tapesLaw) (Λ.prod tapesLaw) :=
    (t.comp r).prod (MeasurePreserving.id tapesLaw)
  have f2 : Measure.QuasiMeasurePreserving (fun q : Two => q.1.1) (((Λ'.prod tapesLaw).prod unif).prod tapesLaw) (Λ'.prod tapesLaw) :=
    Measure.QuasiMeasurePreserving.comp (g := Prod.fst) (f := Prod.fst) Measure.quasiMeasurePreserving_fst Measure.quasiMeasurePreserving_fst
  filter_upwards [f2.ae (old_ae hΛ hs hN), small.ae_le (t2.quasiMeasurePreserving.ae hN)] with q a c
  exact (touch_eq (S := q.1.1.1) (S' := q.1.1.1.turn q.1.2) a.1 a.2.1 a.2.2 (s' := unitLen q.1.1.1) a.1 a.2.1 c A).symm

end CriticalFK.P1979
