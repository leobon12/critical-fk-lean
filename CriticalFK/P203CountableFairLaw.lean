import CriticalFK.P203FairJoint
import Mathlib.Probability.ProductMeasure

/-! Cylinder tests for a sequence of fair signs, retaining an arbitrary
first coordinate. This is a finite-measure uniqueness argument. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

namespace CriticalFK.P203

def fairCoinLaw : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

instance : IsProbabilityMeasure fairCoinLaw := by
  unfold fairCoinLaw
  infer_instance

theorem fairCoinLaw_singleton (b : Bool) : fairCoinLaw {b} = (1 / 2 : ℝ≥0∞) := by
  rw [fairCoinLaw, PMF.toMeasure_apply_singleton _ b (measurableSet_singleton _),
    PMF.uniformOfFintype_apply]
  simp

def fairSequenceLaw : Measure (ℕ → Bool) := Measure.infinitePi (fun _ => fairCoinLaw)

instance : IsProbabilityMeasure fairSequenceLaw := by
  unfold fairSequenceLaw
  infer_instance

theorem fairSequenceLaw_finite_singleton (s : Finset ℕ) (ε : s → Bool) :
    (fairSequenceLaw.map s.restrict) {ε} = (1 / 2 : ℝ≥0∞) ^ s.card := by
  rw [fairSequenceLaw, Measure.infinitePi_map_restrict, Measure.pi_singleton]
  simp [fairCoinLaw_singleton]

/-- A retained observation and all signs have the product law as soon as
every finite selection of distinct signs has the product cylinder masses. -/
theorem measure_eq_prod_fairSequence
    {X : Type*} [MeasurableSpace X]
    (μ : Measure (X × (ℕ → Bool))) [IsFiniteMeasure μ]
    (ν : Measure X) [IsFiniteMeasure ν]
    (h : ∀ (n : ℕ) (i : Fin n → ℕ), Function.Injective i →
      ∀ C, MeasurableSet C → ∀ ε : Fin n → Bool,
        μ (C ×ˢ {a | (fun k => a (i k)) = ε}) = ν C * (1 / 2 : ℝ≥0∞) ^ n) :
    μ = ν.prod fairSequenceLaw := by
  apply Measure.ext_prod
  intro C D hC hD
  let η : Measure (ℕ → Bool) := (μ.restrict (Prod.fst ⁻¹' C)).map Prod.snd
  have he : η = ν C • fairSequenceLaw := by
    apply IsProjectiveLimit.unique (P := fun s : Finset ℕ => η.map s.restrict)
      (fun _ => rfl)
    intro s
    have hr : Measurable (s.restrict : (ℕ → Bool) → (s → Bool)) :=
      measurable_pi_iff.2 (fun j => measurable_pi_apply (j : ℕ))
    apply Measure.ext_of_singleton
    intro ε
    rw [Measure.map_smul (hf := hr.aemeasurable), Measure.smul_apply, smul_eq_mul,
      fairSequenceLaw_finite_singleton]
    symm
    let e : s ≃ Fin s.card := Fintype.equivFinOfCardEq (by simp)
    let i : Fin s.card → ℕ := fun k => (e.symm k).val
    have hi : Function.Injective i := Subtype.val_injective.comp e.symm.injective
    have hh := h s.card i hi C hC (fun k => ε (e.symm k))
    change (((μ.restrict (Prod.fst ⁻¹' C)).map Prod.snd).map s.restrict) {ε} = _
    rw [Measure.map_map hr measurable_snd,
      Measure.map_apply (hr.comp measurable_snd) (measurableSet_singleton _),
      Measure.restrict_apply ((hr.comp measurable_snd) (measurableSet_singleton _))]
    rw [← hh]
    congr 1
    ext p
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, Function.comp_apply,
      mem_prod, mem_setOf_eq]
    constructor
    · rintro ⟨hp, hc⟩
      refine ⟨hc, funext fun k => ?_⟩
      exact congrFun hp (e.symm k)
    · rintro ⟨hc, hp⟩
      refine ⟨funext fun j => ?_, hc⟩
      change p.2 (j : ℕ) = ε j
      have hj := congrFun hp (e j)
      change p.2 (e.symm (e j)).val = ε (e.symm (e j)) at hj
      exact (congrArg (fun a : s => p.2 (a : ℕ)) (e.symm_apply_apply j)).symm.trans
        (hj.trans (congrArg (fun a : s => ε a) (e.symm_apply_apply j)))
  have hh := congrArg (fun ρ => ρ D) he
  change ((μ.restrict (Prod.fst ⁻¹' C)).map Prod.snd) D =
    (ν C • fairSequenceLaw) D at hh
  rw [Measure.map_apply measurable_snd hD,
    Measure.restrict_apply (measurable_snd hD), Measure.smul_apply, smul_eq_mul] at hh
  rw [Measure.prod_prod]
  convert hh using 1
  congr 1
  ext p
  exact and_comm

end CriticalFK.P203
