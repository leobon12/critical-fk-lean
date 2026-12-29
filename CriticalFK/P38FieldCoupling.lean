import CriticalFK.P38LocalField
import IGBlueprint.Lib.N21_2FinModA
import MoT.S06P6A

/-! Actual couplings of the disk and whole-plane fields, with equality in
a fixed window modulo 2λ. The bound is total variation of the local laws. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P38

theorem standardBorel_of_retraction {X Y : Type} [MeasurableSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] {c : X → Y} {d : Y → X}
    (hc : Measurable c) (hd : Measurable d) (h : Function.LeftInverse d c) :
    StandardBorelSpace X := by
  have he : range c = {y | c (d y) = y} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      change c (d (c x)) = c x
      rw [h x]
    · exact fun hy => ⟨d y, hy⟩
  have hm : MeasurableSet (range c) := by
    rw [he]
    exact measurableSet_eq_fun (hc.comp hd) measurable_id
  have hc' := MeasurableEmbedding.of_measurable_inverse hc hm hd h
  let e := hc'.equivRange
  letI : StandardBorelSpace (range c) := hm.standardBorel
  letI := upgradeStandardBorel (range c)
  letI : TopologicalSpace X := TopologicalSpace.induced e inferInstance
  letI : PolishSpace X := e.toEquiv.polishSpace_induced
  letI : BorelSpace X := ⟨by
    rw [borel_comap, ← BorelSpace.measurable_eq]
    exact e.measurableEmbedding.comap_eq.symm⟩
  infer_instance

theorem standardBorel_modField {V : Window} (hV : (points V).Nonempty)
    {p : ℝ} (hp : 0 < p) : StandardBorelSpace (ModField V p) := by
  letI : Fact (points V).Nonempty := ⟨hV⟩
  letI := LQGMetric.standardBorelSpace_distOn V
  exact standardBorel_of_retraction (Lib.N21_2Fin.measurable_rep hp)
    (Lib.N21_2Fin.measurable_reduce p) (Lib.N21_2Fin.reduce_rep hp)

theorem exists_coupling_local_eq {X Y Z : Type} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] [StandardBorelSpace X]
    [StandardBorelSpace Y] [StandardBorelSpace Z]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X → Z} {g : Y → Z} (hf : Measurable f) (hg : Measurable g) :
    ∃ Q : ProbabilityMeasure (X × Y),
      (Q : Measure (X × Y)).map Prod.fst = μ ∧
      (Q : Measure (X × Y)).map Prod.snd = ν ∧
      (Q : Measure (X × Y)) {x | f x.1 ≠ g x.2} ≤
        ENNReal.ofReal (tv (μ.map f) (ν.map g)) := by
  haveI : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure (ν.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  obtain ⟨κ, hκ, h₁, h₂, h₃⟩ := MoT.S06P6.exists_max_coupling
    (Kernel.const Unit (μ.map f)) (Kernel.const Unit (ν.map g))
  letI := hκ
  obtain ⟨Q, hQ, hQ₁, hQ₂, hQ₃⟩ :=
    MoT.S06P6.exists_glue hf hg (h₁ ()) (h₂ ())
  refine ⟨⟨Q, hQ⟩, hQ₁, hQ₂, ?_⟩
  have he := h₃ () (ENNReal.ofReal (tv (μ.map f) (ν.map g)))
  have hb : ∀ B, MeasurableSet B →
      (μ.map f) B ≤ (ν.map g) B + ENNReal.ofReal (tv (μ.map f) (ν.map g)) := by
    intro B hB
    have hle := (le_abs_self _).trans
      (Lib.N25_2.le_tv (μ := μ.map f) (ν := ν.map g) hB)
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μ.map f) B),
      ← ENNReal.ofReal_toReal (measure_ne_top (ν.map g) B),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg Lib.N25_2.tv_nonneg]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hn : MeasurableSet {p : Z × Z | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hmap := congrArg (fun M : Measure (Z × Z) => M {p | p.1 ≠ p.2}) hQ₃
  rw [Measure.map_apply (hf.prodMap hg) hn] at hmap
  exact hmap.trans_le (he hb)

theorem exists_unsigned_field_coupling {U V : Window} (hVU : V ≤ U)
    (hV : (points V).Nonempty) (m : ℂ → ℝ)
    [IsProbabilityMeasure (gffLaw U m)] :
    ∃ Q : ProbabilityMeasure (Fld U × WPField unsignedPeriod),
      (Q : Measure (Fld U × WPField unsignedPeriod)).map Prod.fst = gffLaw U m ∧
      (Q : Measure (Fld U × WPField unsignedPeriod)).map Prod.snd = wpField unsignedPeriod ∧
      (Q : Measure (Fld U × WPField unsignedPeriod))
        {x | reduceField unsignedPeriod (restrictField V x.1) ≠ localUnsignedField V x.2} ≤
        ENNReal.ofReal (tv
          ((gffLaw U m).map (fun k => reduceField unsignedPeriod (restrictField V k)))
          ((wpField unsignedPeriod).map (localUnsignedField V))) := by
  letI := LQGMetric.standardBorelSpace_distOn U
  letI := standardBorel_modField hV unsignedPeriod_pos
  letI := standardBorel_modField (V := ⊤) ⟨0, trivial⟩ unsignedPeriod_pos
  letI : IsProbabilityMeasure (wpField unsignedPeriod) :=
    (Classical.epsilon_spec (Lib.N21_2.exists_isWPField unsignedPeriod_pos)).1
  exact exists_coupling_local_eq _ _
    ((Lib.N21_2Fin.measurable_reduce _).comp (Lib.N25_2.measurable_restrictField hVU))
    (measurable_localUnsignedField V)

theorem eventually_unsigned_field_coupling (z : ℂ) (r : ℝ) (hr : 0 < r)
    (U : ℕ → Window) (m : ℕ → ℂ → ℝ) (R : ℕ → ℝ)
    (hU : ∀ n, Greenian (U n) ∧ Harmonic (points (U n)) (m n) ∧
      Metric.ball z (R n) ⊆ points (U n))
    (hR : Tendsto R atTop atTop)
    (hC : ∃ C, ∀ n, ∀ w ∈ points (U n), |m n w| ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ Q : ProbabilityMeasure (Fld (U n) × WPField unsignedPeriod),
      (Q : Measure (Fld (U n) × WPField unsignedPeriod)).map Prod.fst = gffLaw (U n) (m n) ∧
      (Q : Measure (Fld (U n) × WPField unsignedPeriod)).map Prod.snd = wpField unsignedPeriod ∧
      (Q : Measure (Fld (U n) × WPField unsignedPeriod)) {x | reduceField unsignedPeriod
        (restrictField (win (Metric.ball z r)) x.1) ≠
          localUnsignedField (win (Metric.ball z r)) x.2} ≤ ENNReal.ofReal ε := by
  have ht := dirichlet_unsigned_local_tendsto z r hr U m R hU hR hC
  filter_upwards [hR.eventually_ge_atTop r, ht.eventually_lt_const hε] with n hn hne
  let V := win (Metric.ball z r)
  have hp : points V = Metric.ball z r := Lib.N25_2.points_ballWin z r
  have hV : (points V).Nonempty := ⟨z, hp.symm ▸ Metric.mem_ball_self hr⟩
  have hVU : V ≤ U n := fun _ hw =>
    (hU n).2.2 ((Metric.ball_subset_ball hn) (hp ▸ hw))
  letI : IsProbabilityMeasure (gffLaw (U n) (m n)) :=
    Lib.N25_2.isProbabilityMeasure_gffLaw (hU n).1.2
      ((Lib.N25_2.continuousOn_of_harmonic (hU n).2.1).locallyIntegrableOn
        (U n).isOpen.measurableSet)
  obtain ⟨Q, h₁, h₂, h₃⟩ := exists_unsigned_field_coupling hVU hV (m n)
  exact ⟨Q, h₁, h₂, h₃.trans (ENNReal.ofReal_le_ofReal hne.le)⟩

#print axioms exists_unsigned_field_coupling
#print axioms eventually_unsigned_field_coupling

end CriticalFK.P38
