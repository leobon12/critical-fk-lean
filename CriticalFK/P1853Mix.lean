import CriticalFK.K13Sample
import CriticalFK.K13Scale

/-! P1853: **two surfaces with the clause are parts of one**. The sum of two laws with explorations has an exploration, and its joint law is the
sum of the joint laws. So a statement about pairs of explorations of ONE surface (`P1832.Generic`) speaks about pairs from two surfaces. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1853
open K13

section General
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

theorem bind_add_left {μ ν : Measure A} {f : A → Measure B} (h : AEMeasurable f μ) (h' : AEMeasurable f ν) :
    (μ + ν).bind f = μ.bind f + ν.bind f := by
  ext s hs
  rw [Measure.add_apply, Measure.bind_apply hs (h.add_measure h'), Measure.bind_apply hs h, Measure.bind_apply hs h', lintegral_add_measure]

theorem bind_ac_left {μ ν : Measure A} {f : A → Measure B} (h : AEMeasurable f ν) (hμ : μ ≪ ν) : μ.bind f ≪ ν.bind f := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  have hm : AEMeasurable (fun a => f a s) ν := (Measure.measurable_coe hs).comp_aemeasurable h
  rw [Measure.bind_apply hs h, lintegral_eq_zero_iff' hm] at h0
  rw [Measure.bind_apply hs (h.mono_ac hμ), lintegral_eq_zero_iff' (hm.mono_ac hμ)]
  exact hμ.ae_le h0

end General

theorem birth_add {P P' : Measure S11.ComparisonBase} {n : ℕ} (h : BirthMarginal P n) (h' : BirthMarginal P' n) : BirthMarginal (P + P') n := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  obtain ⟨g1,g2,g3,g4⟩ := h'
  have hq := P227.measurable_quantum 0 n
  have hg : Measurable fun x : S11.CallerMetadata × S11.QuantumChart => (gffLaw dWin fun _ => x.1.2).map fun z => (x,z) := by
    have : ∀ x : S11.CallerMetadata × S11.QuantumChart, IsProbabilityMeasure (gffLaw dWin fun _ => x.1.2) := fun x =>
      IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw P226.adm_disk'
        (continuousOn_const.locallyIntegrableOn dWin.isOpen.measurableSet)
    exact pair_kernel (P231.measurable_gff.comp measurable_fst.snd)
  unfold BirthMarginal
  dsimp only
  rw [Measure.restrict_add]
  have a1 := h1.add_measure g1
  have a2 := h2.add_measure g2
  refine ⟨a1,a2,?_,?_⟩
  · have e := AEMeasurable.map_add₀ (h1.prodMk (P231.measurable_disk.comp hq).aemeasurable) (g1.prodMk (P231.measurable_disk.comp hq).aemeasurable)
    refine (e ▸ Measure.AbsolutelyContinuous.add_left (h3.trans ?_) (g3.trans ?_) : _)
    · refine bind_ac_left P223.measurable_mixture.aemeasurable ?_
      rw [AEMeasurable.map_add₀ h1 g1]
      exact (Measure.le_add_right le_rfl).absolutelyContinuous
    · refine bind_ac_left P223.measurable_mixture.aemeasurable ?_
      rw [AEMeasurable.map_add₀ h1 g1]
      exact (Measure.le_add_left le_rfl).absolutelyContinuous
  · have e := AEMeasurable.map_add₀ ((h1.prodMk hq.aemeasurable).prodMk h2) ((g1.prodMk hq.aemeasurable).prodMk g2)
    refine (e ▸ Measure.AbsolutelyContinuous.add_left (h4.trans ?_) (g4.trans ?_) : _)
    · refine bind_ac_left hg.aemeasurable ?_
      rw [AEMeasurable.map_add₀ (h1.prodMk hq.aemeasurable) (g1.prodMk hq.aemeasurable)]
      exact (Measure.le_add_right le_rfl).absolutelyContinuous
    · refine bind_ac_left hg.aemeasurable ?_
      rw [AEMeasurable.map_add₀ (h1.prodMk hq.aemeasurable) (g1.prodMk hq.aemeasurable)]
      exact (Measure.le_add_left le_rfl).absolutelyContinuous

theorem fresh_aem {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {v : Y → Input} {D : Y → Data} (h : IsSampled μ v D) :
    AEMeasurable freshPair (μ.map fun y => ((v y).2.1,(D y).1.1)) := by
  have m1 : Measurable fun y => ((v y).2.1,(D y).1.1) := h.input.snd.fst.prodMk h.data.fst.fst
  refine freshPair_ae (AEMeasurable.comp_measurable (g := fun d : Base => rootCaller (withBase d) true) ?_ measurable_snd)
  rw [Measure.map_map measurable_snd m1]
  exact h.root

/-- Sampled explorations can be added. -/
theorem sampled_add {Y : Type} [MeasurableSpace Y] {μ ν : Measure Y} {v : Y → Input} {D : Y → Data} (h : IsSampled μ v D) (h' : IsSampled ν v D) :
    IsSampled (μ + ν) v D := by
  have hv := h.input
  have hD := h.data
  refine ⟨hv,hD,?_,fun n => ?_,?_,?_,?_⟩
  · rw [Measure.map_add _ _ (hv.snd.fst.prodMk hD.fst.fst.fst), Measure.map_add _ _ hv,
      bind_add_left fieldPair_measurable.aemeasurable fieldPair_measurable.aemeasurable, h.field, h'.field]
  · rw [Measure.map_add _ _ (f := fun y => (alone (D y).1).1) (alone_measurable.comp hD)]
    exact birth_add (h.charts n) (h'.charts n)
  · rw [Measure.map_add _ _ hD.fst.fst]
    exact h.root.add_measure h'.root
  · rw [Measure.map_add _ _ (hv.snd.fst.prodMk hD), Measure.map_add _ _ (hv.snd.fst.prodMk hD.fst.fst),
      bind_add_left (fresh_aem h) (fresh_aem h'), h.fresh, h'.fresh]
  · exact ae_add_measure_iff.2 ⟨h.shown,h'.shown⟩

theorem sampled_of {Λ : Measure Input} [IsFiniteMeasure Λ] {q : Kernel Input Data} (hq : IsExploration q Λ) :
    IsSampled (Λ ⊗ₘ q) Prod.fst Prod.snd := by
  have := hq.markov
  have h1 : (Λ ⊗ₘ q).map Prod.fst = Λ := Measure.fst_compProd Λ q
  have h2 : (Λ ⊗ₘ q).map Prod.snd = Λ.bind q := Measure.snd_compProd Λ q
  refine ⟨measurable_fst,measurable_snd,?_,fun n => ?_,?_,hq.fresh,hq.shown⟩
  · rw [h1]; exact hq.field
  · have := hq.charts n
    rwa [← h2, Measure.map_map alone_measurable measurable_snd] at this
  · have := hq.root
    rwa [← h2, Measure.map_map measurable_fst.fst measurable_snd] at this

/-- A joint law with the clauses is a surface with an exploration. -/
theorem exploration_of {J : Measure (Input × Data)} [IsFiniteMeasure J] (h : IsSampled J Prod.fst Prod.snd) :
    ∃ q, IsExploration q (J.map Prod.fst) ∧ (J.map Prod.fst) ⊗ₘ q = J := by
  have hj : (J.map Prod.fst) ⊗ₘ condDistrib Prod.snd Prod.fst J = J := by
    have := compProd_map_condDistrib (μ := J) (X := Prod.fst) (Y := Prod.snd) measurable_fst.aemeasurable measurable_snd.aemeasurable
    exact this.trans (Measure.map_id (μ := J))
  have hs : (J.map Prod.fst).bind (condDistrib Prod.snd Prod.fst J) = J.map Prod.snd := by
    rw [← Measure.snd_compProd, hj]; rfl
  refine ⟨condDistrib Prod.snd Prod.fst J,⟨inferInstance,?_,fun n => ?_,?_,?_,?_⟩,hj⟩
  · rw [hj]; exact h.field
  · rw [hs, Measure.map_map alone_measurable measurable_snd]; exact h.charts n
  · rw [hs, Measure.map_map measurable_fst.fst measurable_snd]; exact h.root
  · rw [hj]; exact h.fresh
  · rw [hj]; exact h.shown

theorem smul_exploration {Λ : Measure Input} [IsFiniteMeasure Λ] {q : Kernel Input Data} (hq : IsExploration q Λ) (c : ℝ≥0∞) :
    IsExploration q (c • Λ) := by
  have h := exploration_density hq (g := fun _ => c) measurable_const
  rwa [withDensity_const c] at h

theorem finite_smul {Λ : Measure Input} [IsFiniteMeasure Λ] {c : ℝ≥0∞} (hc : c ≠ ⊤) : IsFiniteMeasure (c • Λ) :=
  ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩

theorem add_exploration {Λ Λ' : Measure Input} [IsFiniteMeasure Λ] [IsFiniteMeasure Λ'] {q q' : Kernel Input Data} (hq : IsExploration q Λ)
    (hq' : IsExploration q' Λ') : ∃ Q, IsExploration Q (Λ + Λ') ∧ (Λ + Λ') ⊗ₘ Q = Λ ⊗ₘ q + Λ' ⊗ₘ q' := by
  have := hq.markov
  have := hq'.markov
  obtain ⟨Q,hQ,hJ⟩ := exploration_of (sampled_add (sampled_of hq) (sampled_of hq'))
  have hM : (Λ ⊗ₘ q + Λ' ⊗ₘ q').map Prod.fst = Λ + Λ' := by
    rw [Measure.map_add _ _ measurable_fst]
    have e1 : (Λ ⊗ₘ q).map Prod.fst = Λ := Measure.fst_compProd Λ q
    have e2 : (Λ' ⊗ₘ q').map Prod.fst = Λ' := Measure.fst_compProd Λ' q'
    rw [e1, e2]
  rw [hM] at hQ hJ
  exact ⟨Q,hQ,hJ⟩

/-- **One surface which contains both**, with total mass one. -/
theorem mixed {Λ Λ' : Measure Input} [IsFiniteMeasure Λ] [IsFiniteMeasure Λ'] (h0 : Λ ≠ 0) (hΛ : OnSphere Λ) (hΛ' : OnSphere Λ')
    {q q' : Kernel Input Data} (hq : IsExploration q Λ) (hq' : IsExploration q' Λ') :
    ∃ (M : Measure Input) (Q : Kernel Input Data), IsProbabilityMeasure M ∧ OnSphere M ∧ IsExploration Q M ∧
      Λ ⊗ₘ q ≪ M ⊗ₘ Q ∧ Λ' ⊗ₘ q' ≪ M ⊗ₘ Q := by
  have := hq.markov
  have := hq'.markov
  obtain ⟨c,hc⟩ : ∃ c : ℝ≥0∞, c = (Λ univ + Λ' univ)⁻¹ := ⟨_,rfl⟩
  have hs0 : Λ univ + Λ' univ ≠ 0 := by
    intro h
    exact h0 (Measure.measure_univ_eq_zero.1 (add_eq_zero.1 h).1)
  have hst : Λ univ + Λ' univ ≠ ⊤ := ENNReal.add_ne_top.2 ⟨measure_ne_top _ _,measure_ne_top _ _⟩
  have hc0 : c ≠ 0 := hc ▸ ENNReal.inv_ne_zero.2 hst
  have hct : c ≠ ⊤ := hc ▸ ENNReal.inv_ne_top.2 hs0
  have f1 := finite_smul (Λ := Λ) hct
  have f2 := finite_smul (Λ := Λ') hct
  obtain ⟨Q,hQ,hJ⟩ := add_exploration (smul_exploration hq c) (smul_exploration hq' c)
  have b1 : Λ ≪ c • Λ := Measure.absolutelyContinuous_smul hc0
  have b2 : Λ' ≪ c • Λ' := Measure.absolutelyContinuous_smul hc0
  refine ⟨c • Λ + c • Λ',Q,⟨?_⟩,?_,hQ,?_,?_⟩
  · rw [← smul_add, Measure.smul_apply, Measure.add_apply, smul_eq_mul]
    rw [hc]; exact ENNReal.inv_mul_cancel hs0 hst
  · have hm : Measurable fun v : Input => v.2.1.1 := by fun_prop
    unfold OnSphere
    rw [Measure.map_add _ _ hm]
    exact Measure.AbsolutelyContinuous.add_left ((Measure.smul_absolutelyContinuous.map hm).trans hΛ)
      ((Measure.smul_absolutelyContinuous.map hm).trans hΛ')
  · rw [hJ]
    exact (b1.compProd_left q).trans (Measure.le_add_right le_rfl).absolutelyContinuous
  · rw [hJ]
    exact (b2.compProd_left q').trans (Measure.le_add_left le_rfl).absolutelyContinuous

end CriticalFK.P1853
#print axioms CriticalFK.P1853.mixed
