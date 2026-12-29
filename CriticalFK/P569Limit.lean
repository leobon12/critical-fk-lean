import CriticalFK.P569Visits
import CriticalFK.P570Basic
import CriticalFK.I01StatementsActual9

/-! P569: the relaxed events decrease to the event of the witness, up to the null boundary of the witness. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P569
open I01

variable {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} {ξ : Ioi (0:ℝ)} {D : ST2.DGMetric} {η₀ : ℝ}

theorem relaxed_mono (hs : (visitWitness x ξ D η₀).Safe) {e e' : ℝ} (h : e ≤ e') :
    relaxedEvent x ξ D η₀ e ⊆ relaxedEvent x ξ D η₀ e' := by
  rintro ω ⟨h1, h2, h3, h4, h5⟩
  have hC : 0 ≤ upperReal x ξ D := ENNReal.toReal_nonneg
  have hs₀ : 1 < (visitWitness x ξ D η₀).s₀ := hs.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨h1.trans (add_le_add_right (ENNReal.ofReal_le_ofReal h) _),
    h2.trans (ENNReal.ofReal_le_ofReal (by linarith)), fun p hp => (h3 p hp).trans (add_le_add_right
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h (by linarith))) _),
    h4.trans (add_le_add_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h (by linarith))) _),
    h5.trans (by linarith)⟩

theorem event_relaxed {e : ℝ} (he : 0 ≤ e) :
    visitEvent x ξ D η₀ ⊆ relaxedEvent x ξ D η₀ e := by
  rintro ω ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩
  refine ⟨h1.le.trans le_self_add, h2.le.trans (ENNReal.ofReal_le_ofReal (by linarith)), ?_,
    h5.le.trans le_self_add, h6.trans (by linarith)⟩
  rintro p (rfl | rfl)
  exacts [h3.le.trans le_self_add, h4.le.trans le_self_add]

theorem le_of_errors {ε : ℕ → ℝ} (h : Tendsto ε atTop (𝓝 0)) (k : ℝ) {a b : ℝ≥0∞}
    (hab : ∀ N, a ≤ b + ENNReal.ofReal (k * ε N)) : a ≤ b := by
  refine ge_of_tendsto' (x := atTop (α := ℕ)) (f := fun N => b + ENNReal.ofReal (k * ε N)) ?_ hab
  have h1 : Tendsto (fun N => ENNReal.ofReal (k * ε N)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (h.const_mul k)
  simpa using h1.const_add b

/-- The default choice has tolerance zero, so a positive tolerance shows that the choice has its properties. -/
theorem witness_spec (h : 0 < (visitChoice x ξ D η₀).1) :
    OrdinaryWitnessSpec x ξ D (upperReal x ξ D) (min η₀ (upperReal x ξ D / 2)) (visitChoice x ξ D η₀) := by
  classical
  unfold visitChoice ordinaryWitnessChoice at h ⊢
  split_ifs at h ⊢ with h1
  · exact h1.choose_spec
  · exact absurd h (lt_irrefl _)

theorem relaxed_limit [StandardBorelSpace Ω] (hx : IsOrdinaryExtraction x) [IsProbabilityMeasure (ordinaryProposalLaw x)]
    (hw : OrdinaryWitnessSpec x ξ D (upperReal x ξ D) (min η₀ (upperReal x ξ D / 2)) (visitChoice x ξ D η₀))
    (hE : NullMeasurableSet (visitEvent x ξ D η₀) (ordinaryProposalLaw x))
    (hR : ∀ e, NullMeasurableSet (relaxedEvent x ξ D η₀ e) (ordinaryProposalLaw x))
    {ε : ℕ → ℝ} (h0 : ∀ N, 0 ≤ ε N) (ha : Antitone ε) (h : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun N => ordinaryProposalLaw x (measurableCore (ordinaryProposalLaw x) (relaxedEvent x ξ D η₀ (ε N))))
      atTop (𝓝 (ordinaryProposalLaw x (measurableCore (ordinaryProposalLaw x) (visitEvent x ξ D η₀)))) := by
  set μ := ordinaryProposalLaw x
  have hs := hw.2.2.2.1
  simp only [fun N => measure_congr (core_ae (hR (ε N))), measure_congr (core_ae hE)]
  have h1 : Tendsto (fun N => μ (relaxedEvent x ξ D η₀ (ε N))) atTop (𝓝 (μ (⋂ N, relaxedEvent x ξ D η₀ (ε N)))) :=
    tendsto_measure_iInter_atTop (fun N => hR _) (fun m n hmn => relaxed_mono hs (ha hmn)) ⟨0, measure_ne_top _ _⟩
  have h2 : μ (⋂ N, relaxedEvent x ξ D η₀ (ε N)) = μ (visitEvent x ξ D η₀) := by
    refine measure_congr ?_
    -- the boundary of the witness is null on the slab
    have hh : MeasurableSet {ω | |x.height ω| ≤ ((visitChoice x ξ D η₀).2.2 : ℝ)} :=
      measurableSet_le hx.2.2.2.2.1.abs measurable_const
    have hprob : IsProbabilityMeasure x.law := hx.2.1
    have slab {B : Set Ω} (hB : ordinarySlabLaw x (visitChoice x ξ D η₀).2.2 B = 0) :
        ∀ᵐ ω ∂μ, |x.height ω.1.1| ≤ ((visitChoice x ξ D η₀).2.2 : ℝ) → ω.1.1 ∉ B := by
      rw [slab_eq x hx.2.2.2.2.1, Measure.smul_apply, smul_eq_mul, mul_eq_zero] at hB
      have hB' := hB.resolve_left (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
      have h3 : ∀ᵐ ω ∂x.law, |x.height ω| ≤ ((visitChoice x ξ D η₀).2.2 : ℝ) → ω ∉ B :=
        (ae_restrict_iff' hh).1 (measure_eq_zero_iff_ae_notMem.1 hB')
      exact P570.sample_ae hx h3
    obtain ⟨-, -, -, -, -, -, b1, b2, b3, b4⟩ := hw
    filter_upwards [slab b1, slab b2, slab (b3 _ (.inl rfl)), slab (b3 _ (.inr rfl)), slab b4]
      with ω c1 c2 c3 c4 c5
    refine propext ⟨fun hω => ?_, fun hω => mem_iInter.2 fun N => event_relaxed (h0 N) hω⟩
    have hω' N : ω ∈ relaxedEvent x ξ D η₀ (ε N) := mem_iInter.1 hω N
    have hH : |x.height ω.1.1| ≤ ((visitChoice x ξ D η₀).2.2 : ℝ) := by
      refine ge_of_tendsto' (x := atTop (α := ℕ)) (f := fun N => ((visitChoice x ξ D η₀).2.2 : ℝ) + ε N) ?_ fun N => (hω' N).2.2.2.2
      simpa using h.const_add ((visitChoice x ξ D η₀).2.2 : ℝ)
    have g1 := le_of_errors h 1 fun N => by rw [one_mul]; exact (hω' N).1
    have g2 : (visitWitness x ξ D η₀).length (visitMetric x ξ D ω) ≤ ENNReal.ofReal (visitWitness x ξ D η₀).A₁ :=
      le_of_errors h 1 fun N => by
        rw [one_mul, ← ENNReal.ofReal_add (by linarith [hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1]) (h0 N)]
        exact (hω' N).2.1
    have g3 := fun p hp => le_of_errors h _ fun N => (hω' N).2.2.1 p hp
    have g4 := le_of_errors h _ fun N => (hω' N).2.2.2.1
    exact ⟨⟨g1.lt_of_ne fun e => c1 hH e.symm, g2.lt_of_ne (c2 hH), (g3 _ (.inl rfl)).lt_of_ne fun e => c3 hH e.symm,
      (g3 _ (.inr rfl)).lt_of_ne fun e => c4 hH e.symm, g4.lt_of_ne fun e => c5 hH e.symm⟩, hH⟩
  rwa [h2] at h1

#print axioms relaxed_limit
end CriticalFK.P569
