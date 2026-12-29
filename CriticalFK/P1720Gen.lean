import CriticalFK.P650Class
import CriticalFK.P465Fresh
import IGBlueprint.Lib.N79_1RulLawKer
import IGBlueprint.Lib.N11_4ShlMsr

/-! P1720, part 1: independence from rectangles, and a law of a pair seen through functions which are not assumed measurable (only their
compositions with the sample are). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1720

/-- A measure is the sum over the values of a function with countably many values. -/
theorem split_sum {Ω V : Type} [MeasurableSpace Ω] [Countable V] {μ : Measure Ω} {c : Ω → V} (mc : ∀ v, MeasurableSet {ω | c ω = v})
    {A : Set Ω} (mA : MeasurableSet A) : μ A = ∑' v, μ (A ∩ {ω | c ω = v}) := by
  rw [← measure_iUnion (fun v v' h => ?_) fun v => mA.inter (mc v), ← inter_iUnion]
  · congr 1; ext ω; simp
  · exact disjoint_left.2 fun ω h1 h2 => h (h1.2.symm.trans h2.2)

/-- **Independence of a sequence from rectangles.** -/
theorem prod_of_rect {Ω Y F : Type} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace F] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure F} [IsProbabilityMeasure P] {q : Ω → Y} {G : Ω → ℕ → F} (mq : Measurable q) (mG : Measurable G)
    (h : ∀ K, MeasurableSet K → ∀ (S : Finset ℕ) (C : ℕ → Set F), (∀ n, MeasurableSet (C n)) →
      μ {ω | q ω ∈ K ∧ ∀ n ∈ S, G ω n ∈ C n} = μ {ω | q ω ∈ K} * ∏ n ∈ S, P (C n)) :
    μ.map (fun ω => (q ω, G ω)) = (μ.map q).prod (Measure.infinitePi fun _ : ℕ => P) := by
  symm
  refine Measure.prod_eq fun K C mK mC => ?_
  rw [Measure.map_apply (mq.prodMk mG) (mK.prod mC), Measure.map_apply mq mK]
  set a := μ (q ⁻¹' K) with ha
  have mqK := mq mK
  have e : ∀ C, MeasurableSet C → μ ((fun ω => (q ω, G ω)) ⁻¹' K ×ˢ C) = (μ.restrict (q ⁻¹' K)).map G C := fun C mC => by
    rw [Measure.map_apply mG mC, Measure.restrict_apply (mG mC), inter_comm]; rfl
  rw [e C mC]
  by_cases h0 : a = 0
  · rw [h0, zero_mul, Measure.restrict_eq_zero.2 h0, Measure.map_zero]; rfl
  have ht : a ≠ ⊤ := measure_ne_top _ _
  have k : a⁻¹ • (μ.restrict (q ⁻¹' K)).map G = Measure.infinitePi fun _ : ℕ => P := by
    refine Measure.eq_infinitePi _ fun S t mt => ?_
    have mb : MeasurableSet (Set.pi (S : Set ℕ) t) := MeasurableSet.pi S.countable_toSet fun n _ => mt n
    rw [Measure.smul_apply, ← e _ mb, smul_eq_mul]
    have h1 := h K mK S t mt
    have h2 : (fun ω => (q ω, G ω)) ⁻¹' K ×ˢ Set.pi (S : Set ℕ) t = {ω | q ω ∈ K ∧ ∀ n ∈ S, G ω n ∈ t n} := by ext ω; rfl
    rw [h2, h1, ← mul_assoc]
    show a⁻¹ * a * _ = _
    rw [ENNReal.inv_mul_cancel h0 ht, one_mul]
  rw [← k, Measure.smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul]

open IGBlueprint.Lib.N79_1Rul.Law IGBlueprint.Lib.N11_4Shl in
/-- **A fresh sequence stays fresh** under maps which keep its law and depend on the past; nothing is assumed on the measurability of the
maps `Ψ`, `R`. -/
theorem fresh_through {Ω E X Φ : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace E] [StandardBorelSpace E]
    [MeasurableSpace X] [MeasurableSpace Φ] [StandardBorelSpace Φ] {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure Φ}
    [IsProbabilityMeasure P] {q : Ω → E} {G : Ω → Φ} (aq : AEMeasurable q μ) (aG : AEMeasurable G μ)
    (h : μ.map (fun ω => (q ω, G ω)) = (μ.map q).prod P) {p : Ω → X} {f : Ω → Φ} (ap : AEMeasurable p μ) (af : AEMeasurable f μ)
    {Ψ : E → X} {R : E → Φ → Φ} (hR : ∀ e, MeasurePreserving (R e) P P) (e1 : ∀ᵐ ω ∂μ, p ω = Ψ (q ω)) (e2 : ∀ᵐ ω ∂μ, f ω = R (q ω) (G ω)) :
    μ.map (fun ω => (p ω, f ω)) = (μ.map p).prod P := by
  have aZ : AEMeasurable (fun ω => (q ω, G ω)) μ := aq.prodMk aG
  have : IsProbabilityMeasure (μ.map q) := (Measure.isProbabilityMeasure_map_iff aq).2 inferInstance
  symm
  refine Measure.prod_eq fun A C mA mC => ?_
  rw [Measure.map_apply_of_aemeasurable (ap.prodMk af) (mA.prod mC), Measure.map_apply_of_aemeasurable ap mA]
  set T : Set (E × Φ) := {z | Ψ z.1 ∈ A ∧ R z.1 z.2 ∈ C} with hT
  have k1 : ((fun ω => (p ω, f ω)) ⁻¹' A ×ˢ C : Set Ω) =ᵐ[μ] (fun ω => (q ω, G ω)) ⁻¹' T := by
    filter_upwards [e1, e2] with ω a b
    show ((p ω, f ω) ∈ A ×ˢ C) = (Ψ (q ω) ∈ A ∧ R (q ω) (G ω) ∈ C)
    rw [a, b]; rfl
  have k2 : (p ⁻¹' A : Set Ω) =ᵐ[μ] q ⁻¹' (Ψ ⁻¹' A) := by
    filter_upwards [e1] with ω a
    show (p ω ∈ A) = (Ψ (q ω) ∈ A)
    rw [a]
  have n1 : NullMeasurableSet ((fun ω => (q ω, G ω)) ⁻¹' T) μ := ((ap.prodMk af).nullMeasurableSet_preimage (mA.prod mC)).congr k1
  have n2 : NullMeasurableSet (q ⁻¹' (Ψ ⁻¹' A)) μ := (ap.nullMeasurableSet_preimage mA).congr k2
  have n3 : NullMeasurableSet T ((μ.map q).prod P) := by rw [← h]; exact null_factor aZ n1
  have n4 : NullMeasurableSet (Ψ ⁻¹' A) (μ.map q) := null_factor aq n2
  rw [measure_congr k1, measure_congr k2, ← map_set aZ n1, h, ← map_set aq n2, Measure.prod_apply₀ n3]
  have k3 : ∀ e, P (Prod.mk e ⁻¹' T) = (Ψ ⁻¹' A).indicator (fun _ => P C) e := fun e => by
    by_cases he : Ψ e ∈ A
    · rw [indicator_of_mem (show e ∈ Ψ ⁻¹' A from he), ← (hR e).measure_preimage mC.nullMeasurableSet]
      congr 1; ext g; exact and_iff_right he
    · rw [indicator_of_notMem (show e ∉ Ψ ⁻¹' A from he)]
      have : Prod.mk e ⁻¹' T = ∅ := eq_empty_of_forall_notMem fun g hg => he hg.1
      rw [this, measure_empty]
  simp only [k3]
  rw [lintegral_indicator₀ n4, setLIntegral_const, mul_comm]

end CriticalFK.P1720
