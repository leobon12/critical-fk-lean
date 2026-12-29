import CriticalFK.P1622Lift

/-! P1899: two general lemmas on couplings. `lift_null`: what the lift of a coupling to finer samples reaches. `glue`: a coupling of refined points is put together with
additional data which were forgotten before. Nothing of Section 7 occurs here. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
namespace CriticalFK.P1899
open P1622 (lift fibre_ae fibre_ae' lift_map)

section Lift
variable {X Y X' Y' : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y']
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y] {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {T : X → X'} {S : Y → Y'}

/-- Finite measures Γ i on coarse samples which together reach almost every coarse sample of x: their lifts together reach almost every sample of x. -/
theorem lift_reaches {ι : Type} [Countable ι] {Γ : ι → Measure (X' × Y')} [∀ i, IsFiniteMeasure (Γ i)] (hT : Measurable T)
    (h : μ.map T ≪ Measure.sum fun i => (Γ i).map Prod.fst) : μ ≪ Measure.sum fun i => (lift μ ν T S (Γ i)).map Prod.fst := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  rw [Measure.sum_apply_eq_zero' hA] at h0
  have hk : MeasurableSet {x' : X' | condDistrib id T μ x' A = 0} := (Kernel.measurable_coe _ hA) (measurableSet_singleton 0)
  have h1 : ∀ i, ∀ᵐ r ∂Γ i, condDistrib id T μ r.1 A = 0 := fun i => by
    have h2 := h0 i
    rw [Measure.map_apply measurable_fst hA] at h2
    have h3 := (Measure.ae_comp_iff (measurable_fst hA).compl).1 (measure_eq_zero_iff_ae_notMem.1 h2)
    filter_upwards [h3] with r hr
    rw [Kernel.parallelComp_apply] at hr
    have h4 := (Measure.ae_prod_iff_ae_ae (measurable_fst hA).compl).1 hr
    exact measure_eq_zero_iff_ae_notMem.2 (h4.mono fun x hx => by
      obtain ⟨y,hy⟩ := hx.exists
      exact hy)
  have h5 : ∀ᵐ x' ∂μ.map T, condDistrib id T μ x' A = 0 :=
    h.ae_le (Measure.ae_sum_iff.2 fun i => (ae_map_iff measurable_fst.aemeasurable hk).2 (h1 i))
  have h6 := fibre_ae' (μ := μ) hT (A := Prod.snd ⁻¹' Aᶜ) (measurable_snd hA.compl) (h5.mono fun x' hx' => measure_eq_zero_iff_ae_notMem.1 hx')
  exact measure_eq_zero_iff_ae_notMem.2 h6

end Lift

/-- Λ is a law of refined points p with samples s p, without new null sets against the samples π z of Γ. Then the points can be put on one space with z. -/
theorem glue {Z P S : Type} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] [MeasurableSpace P] [MeasurableSpace S] [MeasurableEq S]
    (Γ : Measure Z) [IsFiniteMeasure Γ] (Λ : Measure P) [IsFiniteMeasure Λ] {π : Z → S} {s : P → S} (hπ : Measurable π) (hs : Measurable s)
    (h : Λ.map s ≪ Γ.map π) :
    ∃ M : Measure (P × Z), IsFiniteMeasure M ∧ M.map Prod.fst = Λ ∧ M.map Prod.snd ≪ Γ ∧ (∀ᵐ r ∂M, s r.1 = π r.2) ∧
      ∀ B : Set S, MeasurableSet B → (Γ.map π).restrict B ≪ Λ.map s → Γ.restrict (π ⁻¹' B) ≪ M.map Prod.snd := by
  let k : Kernel S Z := condDistrib id π Γ
  have hM : ∀ A : Set Z, MeasurableSet A → ((Λ ⊗ₘ k.comap s hs).map Prod.snd) A = ∫⁻ x, k x A ∂Λ.map s := fun A hA => by
    rw [Measure.map_apply measurable_snd hA, Measure.compProd_apply (measurable_snd hA), lintegral_map (Kernel.measurable_coe k hA) hs]
    rfl
  have zero : ∀ A : Set Z, MeasurableSet A → ((((Λ ⊗ₘ k.comap s hs).map Prod.snd) A = 0) ↔ ∀ᵐ x ∂Λ.map s, k x A = 0) := fun A hA => by
    rw [hM A hA, lintegral_eq_zero_iff (Kernel.measurable_coe k hA)]; rfl
  refine ⟨Λ ⊗ₘ k.comap s hs,inferInstance,Measure.fst_compProd _ _,?_,?_,fun B hB hc => ?_⟩
  · refine Measure.AbsolutelyContinuous.mk fun A hA h0 => (zero A hA).2 (h.ae_le ?_)
    have h1 := fibre_ae (μ := Γ) hπ (A := Prod.snd ⁻¹' Aᶜ) (measurable_snd hA.compl) (measure_eq_zero_iff_ae_notMem.1 h0)
    exact h1.mono fun x hx => measure_eq_zero_iff_ae_notMem.2 hx
  · have hE : MeasurableSet {r : S × Z | π r.2 = r.1} := measurableSet_eq_fun (hπ.comp measurable_snd) measurable_fst
    have h1 := h.ae_le (fibre_ae (μ := Γ) hπ (A := {r : S × Z | π r.2 = r.1}) hE (ae_of_all _ fun z => rfl))
    have hF : MeasurableSet {r : P × Z | s r.1 = π r.2} := measurableSet_eq_fun (hs.comp measurable_fst) (hπ.comp measurable_snd)
    refine (Measure.ae_compProd_iff hF).2 ?_
    exact (ae_of_ae_map hs.aemeasurable h1).mono fun p hp => hp.mono fun z hz => Eq.symm hz
  · refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    have hk : MeasurableSet {x : S | k x A = 0} := (Kernel.measurable_coe k hA) (measurableSet_singleton 0)
    have h1 := (ae_restrict_iff' hB).1 (hc.ae_le ((zero A hA).1 h0))
    have h2 : ∀ᵐ x ∂Γ.map π, ∀ᵐ z ∂k x, (x,z) ∈ {r : S × Z | r.1 ∈ B → r.2 ∉ A} := h1.mono fun x hx => by
      by_cases hb : x ∈ B
      · exact (measure_eq_zero_iff_ae_notMem.1 (hx hb)).mono fun z hz _ => hz
      · exact ae_of_all _ fun z hb' => absurd hb' hb
    have hR : MeasurableSet {r : S × Z | r.1 ∈ B → r.2 ∉ A} := (measurable_fst hB).imp (measurable_snd hA).compl
    have h3 := fibre_ae' (μ := Γ) hπ hR h2
    rw [Measure.restrict_apply hA]
    exact measure_eq_zero_iff_ae_notMem.2 (h3.mono fun z hz hz' => hz hz'.2 hz'.1)

end CriticalFK.P1899
#print axioms CriticalFK.P1899.lift_reaches
#print axioms CriticalFK.P1899.glue
