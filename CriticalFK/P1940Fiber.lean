import CriticalFK.P1720Gen

/-! P1940, part 1: independence lemmas. `fiber`: if Q is independent of (c,F) under ν ⊗ ρ, then Q is independent of (x,F) when the parameter c is a function of x
whose law has no singular part to ν. `select`: a coordinate which is chosen by independent data. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1940

variable {C E P Φ X : Type} [MeasurableSpace C] [MeasurableSpace E] [MeasurableSpace P] [MeasurableSpace Φ] [MeasurableSpace X]

theorem qmp {ν : Measure C} {ρ : Measure E} [SFinite ν] [SFinite ρ] {μ : Measure X} [SFinite μ] {c : X → C} (mc : Measurable c) (hc : μ.map c ≪ ν) :
    Measure.QuasiMeasurePreserving (fun z : X × E => (c z.1,z.2)) (μ.prod ρ) (ν.prod ρ) := by
  refine ⟨(mc.comp measurable_fst).prodMk measurable_snd, ?_⟩
  have h := Measure.map_prod_map μ ρ mc measurable_id
  rw [Measure.map_id] at h
  have e : (μ.prod ρ).map (fun z : X × E => (c z.1,z.2)) = (μ.map c).prod ρ := h.symm
  rw [e]
  exact hc.prod Measure.AbsolutelyContinuous.rfl

/-- **A fibre of an independence.** -/
theorem fiber {ν : Measure C} [IsProbabilityMeasure ν] {ρ : Measure E} [IsProbabilityMeasure ρ] {π : Measure Φ} [IsProbabilityMeasure π]
    {F : C × E → P} {Q : C × E → Φ} (hF : AEMeasurable F (ν.prod ρ)) (hQ : AEMeasurable Q (ν.prod ρ))
    (h : (ν.prod ρ).map (fun z => ((z.1,F z),Q z)) = ((ν.prod ρ).map fun z => (z.1,F z)).prod π)
    {μ : Measure X} [IsProbabilityMeasure μ] {c : X → C} (mc : Measurable c) (hc : μ.map c ≪ ν) :
    (μ.prod ρ).map (fun z => ((z.1,F (c z.1,z.2)),Q (c z.1,z.2))) = ((μ.prod ρ).map fun z => (z.1,F (c z.1,z.2))).prod π := by
  have q := qmp (ρ := ρ) mc hc
  have aF : AEMeasurable (fun z : X × E => F (c z.1,z.2)) (μ.prod ρ) := hF.comp_quasiMeasurePreserving q
  have aQ : AEMeasurable (fun z : X × E => Q (c z.1,z.2)) (μ.prod ρ) := hQ.comp_quasiMeasurePreserving q
  have a1 : AEMeasurable (fun z : X × E => (z.1,F (c z.1,z.2))) (μ.prod ρ) := measurable_fst.aemeasurable.prodMk aF
  have a2 : AEMeasurable (fun z : C × E => (z.1,F z)) (ν.prod ρ) := measurable_fst.aemeasurable.prodMk hF
  have : IsProbabilityMeasure ((μ.prod ρ).map fun z => (z.1,F (c z.1,z.2))) := (Measure.isProbabilityMeasure_map_iff a1).2 inferInstance
  have : IsProbabilityMeasure ((μ.prod ρ).map fun z => ((z.1,F (c z.1,z.2)),Q (c z.1,z.2))) :=
    (Measure.isProbabilityMeasure_map_iff (a1.prodMk aQ)).2 inferInstance
  -- the measure of a box
  have key : ∀ A : Set X, MeasurableSet A → ∃ g : C → ℝ≥0∞, ∀ (B : Set P) (D : Set Φ), MeasurableSet B → MeasurableSet D →
      ((μ.prod ρ).map fun z => ((z.1,F (c z.1,z.2)),Q (c z.1,z.2))) ((A ×ˢ B) ×ˢ D) =
        (∫⁻ x, g x.1 * B.indicator 1 x.2 ∂(ν.prod ρ).map fun z => (z.1,F z)) * π D := by
    intro A mA
    have hac : (μ.restrict A).map c ≪ ν := (Measure.absolutelyContinuous_of_le (Measure.map_mono Measure.restrict_le_self mc)).trans hc
    refine ⟨((μ.restrict A).map c).rnDeriv ν, fun B D mB mD => ?_⟩
    set g := ((μ.restrict A).map c).rnDeriv ν
    have mg : Measurable g := Measure.measurable_rnDeriv _ _
    set F' := hF.mk F
    set Q' := hQ.mk Q
    have mF : Measurable F' := hF.measurable_mk
    have mQ : Measurable Q' := hQ.measurable_mk
    have mS : MeasurableSet {z : C × E | F' z ∈ B ∧ Q' z ∈ D} := (mF mB).inter (mQ mD)
    have e0 : ((μ.prod ρ).map fun z => ((z.1,F (c z.1,z.2)),Q (c z.1,z.2))) ((A ×ˢ B) ×ˢ D) =
        ((μ.restrict A).prod ρ) ((fun z : X × E => (c z.1,z.2)) ⁻¹' {z : C × E | F' z ∈ B ∧ Q' z ∈ D}) := by
      rw [Measure.map_apply_of_aemeasurable (a1.prodMk aQ) ((mA.prod mB).prod mD)]
      have e1 : (μ.restrict A).prod ρ = (μ.prod ρ).restrict (A ×ˢ univ) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [e1, Measure.restrict_apply (q.measurable mS)]
      refine measure_congr ?_
      filter_upwards [q.ae hF.ae_eq_mk, q.ae hQ.ae_eq_mk] with z h1 h2
      refine propext ⟨fun h => ⟨⟨?_,?_⟩,h.1.1,mem_univ _⟩, fun h => ⟨⟨h.2.1,?_⟩,?_⟩⟩
      · exact mem_of_eq_of_mem h1.symm h.1.2
      · exact mem_of_eq_of_mem h2.symm h.2
      · exact mem_of_eq_of_mem h1 h.1.1
      · exact mem_of_eq_of_mem h2 h.1.2
    have e2 : ((μ.restrict A).prod ρ) ((fun z : X × E => (c z.1,z.2)) ⁻¹' {z : C × E | F' z ∈ B ∧ Q' z ∈ D}) =
        ∫⁻ z, g z.1 * {z : C × E | F' z ∈ B ∧ Q' z ∈ D}.indicator 1 z ∂ν.prod ρ := by
      rw [← Measure.map_apply q.measurable mS]
      have h1 := Measure.map_prod_map (μ.restrict A) ρ mc measurable_id
      rw [Measure.map_id] at h1
      have h2 : ((μ.restrict A).prod ρ).map (fun z : X × E => (c z.1,z.2)) = ((μ.restrict A).map c).prod ρ := h1.symm
      rw [h2, ← Measure.withDensity_rnDeriv_eq _ _ hac, Measure.prod_apply mS, lintegral_withDensity_eq_lintegral_mul _ mg (measurable_measure_prodMk_left mS),
        lintegral_prod (fun z : C × E => g z.1 * {z : C × E | F' z ∈ B ∧ Q' z ∈ D}.indicator 1 z)
          ((mg.comp measurable_fst).mul (measurable_one.indicator mS)).aemeasurable]
      refine lintegral_congr fun x => ?_
      show g x * _ = ∫⁻ y, g x * _ ∂ρ
      rw [lintegral_const_mul (f := fun y => {z : C × E | F' z ∈ B ∧ Q' z ∈ D}.indicator (1 : C × E → ℝ≥0∞) (x,y)) _
        ((measurable_one.indicator mS).comp measurable_prodMk_left)]
      congr 1
      show ρ (Prod.mk x ⁻¹' {z : C × E | F' z ∈ B ∧ Q' z ∈ D}) = _
      rw [← lintegral_indicator_one (measurable_prodMk_left mS)]
      rfl
    have a3 : AEMeasurable (fun z => ((z.1,F z),Q z)) (ν.prod ρ) := a2.prodMk hQ
    have mG : Measurable fun x : (C × P) × Φ => (g x.1.1 * B.indicator (1 : P → ℝ≥0∞) x.1.2) * D.indicator (1 : Φ → ℝ≥0∞) x.2 :=
      ((mg.comp measurable_fst.fst).mul ((measurable_one.indicator mB).comp measurable_fst.snd)).mul ((measurable_one.indicator mD).comp measurable_snd)
    have e3 : ∫⁻ z, g z.1 * {z : C × E | F' z ∈ B ∧ Q' z ∈ D}.indicator 1 z ∂ν.prod ρ =
        ∫⁻ x, (g x.1.1 * B.indicator 1 x.1.2) * D.indicator 1 x.2 ∂(ν.prod ρ).map fun z => ((z.1,F z),Q z) := by
      rw [lintegral_map' mG.aemeasurable a3]
      refine lintegral_congr_ae ?_
      filter_upwards [hF.ae_eq_mk, hQ.ae_eq_mk] with z h1 h2
      show _ = (g z.1 * B.indicator 1 (F z)) * D.indicator 1 (Q z)
      rw [h1, h2, mul_assoc]
      congr 1
      simp only [indicator_apply, mem_ofPred_eq, Pi.one_apply]
      by_cases b1 : F' z ∈ B <;> by_cases b2 : Q' z ∈ D <;> simp [b1, b2, F', Q']
    rw [e0, e2, e3, h, lintegral_prod_mul (f := fun x : C × P => g x.1 * B.indicator 1 x.2) (g := D.indicator 1)
      ((mg.comp measurable_fst).mul ((measurable_one.indicator mB).comp measurable_snd)).aemeasurable (measurable_one.indicator mD).aemeasurable,
      lintegral_indicator_one mD]
  refine Measure.ext_prod₃' fun {A B D} mA mB mD => ?_
  obtain ⟨g, hg⟩ := key A mA
  have h1 := hg B univ mB MeasurableSet.univ
  rw [measure_univ, mul_one, Measure.map_apply_of_aemeasurable (a1.prodMk aQ) ((mA.prod mB).prod MeasurableSet.univ)] at h1
  rw [hg B D mB mD, Measure.prod_prod, ← h1, Measure.map_apply_of_aemeasurable a1 (mA.prod mB)]
  congr 2
  ext z; simp

/-- **A coordinate chosen by independent data.** -/
theorem select {μ : Measure X} [IsProbabilityMeasure μ] {π : Measure Φ} [IsProbabilityMeasure π] {n : X → ℕ} (mn : Measurable n) :
    MeasurePreserving (fun z : X × (ℕ → Φ) => (z.1,z.2 (n z.1))) (μ.prod (Measure.infinitePi fun _ : ℕ => π)) (μ.prod π) := by
  refine (MeasurePreserving.id μ).skew_product (μc := Measure.infinitePi fun _ : ℕ => π) (μd := π) (g := fun x (G : ℕ → Φ) => G (n x)) ?_ (Eventually.of_forall fun x => ?_)
  · have h : Measurable fun z : ℕ × (X × (ℕ → Φ)) => z.2.2 z.1 :=
      measurable_from_prod_countable_right fun k => (measurable_pi_apply k).comp measurable_snd
    exact h.comp ((mn.comp measurable_fst).prodMk measurable_id)
  · exact (measurePreserving_eval_infinitePi (fun _ : ℕ => π) (n x)).map_eq

end CriticalFK.P1940
#print axioms CriticalFK.P1940.fiber
