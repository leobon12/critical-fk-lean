import CriticalFK.P1208Shift
import CriticalFK.P1208Base
import CriticalFK.P1208Defs
import LQGMetric.Prob.CondIndepEv

/-! P1208: two weights which are independent given the field modulo the period and fresh in one
direction have a fresh product. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin
open scoped Real ENNReal InnerProductSpace
namespace CriticalFK.P1208
open S10 P1180

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- Vanishing set integrals on `a ∩ b` give vanishing set integrals on the join. -/
theorem zero_sup {M : Measure Ω} {m₁ m₂ : MeasurableSpace Ω} (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ)
    {Z : Ω → ℂ} (hZ : Integrable Z M)
    (h : ∀ a b, MeasurableSet[m₁] a → MeasurableSet[m₂] b → ∫ ω in a ∩ b, Z ω ∂M = 0) :
    ∀ s, MeasurableSet[m₁ ⊔ m₂] s → ∫ ω in s, Z ω ∂M = 0 := by
  have hle : m₁ ⊔ m₂ ≤ mΩ := sup_le h₁ h₂
  intro s hs
  refine MeasurableSpace.induction_on_inter (m := m₁ ⊔ m₂)
    (C := fun s _ => ∫ ω in s, Z ω ∂M = 0)
    QuantumZipper.Thm18Asm.sup_eq_generateFrom_interPi
    QuantumZipper.Thm18Asm.isPiSystem_interPi (by simp) ?_ ?_ ?_ s hs
  · rintro _ ⟨a, b, ha, hb, rfl⟩
    exact h a b ha hb
  · intro t ht h0
    have h1 := h univ univ MeasurableSet.univ MeasurableSet.univ
    rw [inter_univ, setIntegral_univ] at h1
    rw [setIntegral_compl (hle t ht) hZ, h0, h1, sub_zero]
  · intro f hd hf h0
    rw [integral_iUnion (fun i => hle _ (hf i)) hd hZ.integrableOn]
    simp [h0]

/-- The defect whose integral against a fresh weight vanishes. -/
def defect (K : Ω → PlaneField) (θ : Dir) (t : ℝ) (χ : PlaneTest) (ω : Ω) : ℂ :=
  cis (K ω (χ + t • lap θ)) - fac θ t χ * cis (K ω χ)

variable {M : Measure Ω} {K : Ω → PlaneField}

theorem measurable_defect (hK : Measurable K) (θ : Dir) (t : ℝ) (χ : PlaneTest) :
    Measurable (defect K θ t χ) :=
  (P1155.cis_meas.comp ((measurable_distOn_apply _).comp hK)).sub
    ((P1155.cis_meas.comp ((measurable_distOn_apply _).comp hK)).const_mul _)

omit mΩ in
theorem norm_defect (θ : Dir) (t : ℝ) (χ : PlaneTest) (ω : Ω) :
    ‖defect K θ t χ ω‖ ≤ 1 + ‖fac θ t χ‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, P1155.cis_norm, P1155.cis_norm, mul_one]

theorem defect_int [IsFiniteMeasure M] (hK : Measurable K) {ξ : Ω → ℂ} (hξ : Integrable ξ M)
    (θ : Dir) (t : ℝ) (χ : PlaneTest) : Integrable (fun ω => ξ ω * defect K θ t χ ω) M :=
  (hξ.bdd_mul (c := 1 + ‖fac θ t χ‖) (measurable_defect hK θ t χ).aestronglyMeasurable
    (ae_of_all _ (norm_defect θ t χ))).congr (ae_of_all _ fun _ => mul_comm _ _)

theorem fresh_iff [IsFiniteMeasure M] (hK : Measurable K) {ξ : Ω → ℂ} (hξ : Integrable ξ M)
    (θ : Dir) : Fresh M K θ ξ ↔ ∀ t χ, ∫ ω, ξ ω * defect K θ t χ ω ∂M = 0 := by
  have hm : ∀ φ : PlaneTest, Integrable (fun ω => ξ ω * cis (K ω φ)) M := fun φ =>
    P1155.mul_cis_int hξ ((measurable_distOn_apply φ).comp hK)
  refine forall_congr' fun t => forall_congr' fun χ => ?_
  have e : ∫ ω, ξ ω * defect K θ t χ ω ∂M = ∫ ω, ξ ω * cis (K ω (χ + t • lap θ)) ∂M -
      fac θ t χ * ∫ ω, ξ ω * cis (K ω χ) ∂M := by
    rw [← integral_const_mul, ← integral_sub (hm _) ((hm _).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [defect]; ring
  rw [e, sub_eq_zero]

theorem fac_add {θ : Dir} {ψ : PlaneTest} (hψ : ∫ z, ψ z * θ.1 z = 0) (t : ℝ) (χ : PlaneTest) :
    fac θ t (χ + ψ) = fac θ t χ := by
  have hi : ∀ φ : PlaneTest, Integrable fun z => φ z * θ.1 z := fun φ =>
    N25_1Fin.integrable_test_mul φ θ.2.1.continuous
  have : ∫ z, (χ + ψ : PlaneTest) z * θ.1 z = ∫ z, χ z * θ.1 z := by
    rw [← add_zero (∫ z, χ z * θ.1 z), ← hψ, ← integral_add (hi χ) (hi ψ)]
    exact integral_congr_ae (ae_of_all _ fun z => add_mul (χ z) (ψ z) _)
  unfold fac; rw [this]

/-- A test which does not meet the direction can be moved into the weight. -/
theorem Fresh.cis_mul {θ : Dir} {ξ : Ω → ℂ} (h : Fresh M K θ ξ) {ψ : PlaneTest}
    (hψ : ∫ z, ψ z * θ.1 z = 0) : Fresh M K θ (fun ω => ξ ω * cis (K ω ψ)) := by
  intro t χ
  have e : ∀ φ : PlaneTest, ∫ ω, ξ ω * cis (K ω ψ) * cis (K ω φ) ∂M =
      ∫ ω, ξ ω * cis (K ω (φ + ψ)) ∂M := fun φ => by
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    show _ = ξ ω * cis (K ω (φ + ψ))
    rw [map_add, P1155.cis_add]; ring
  rw [e, e, ← fac_add hψ t χ, ← h t (χ + ψ), add_right_comm]

theorem int_smul {θ : Dir} {ψ : PlaneTest} (hψ : ∫ z, ψ z * θ.1 z = 0) (s : ℝ) :
    ∫ z, (s • ψ : PlaneTest) z * θ.1 z = 0 := by
  have : ∫ z, (s • ψ : PlaneTest) z * θ.1 z = s * ∫ z, ψ z * θ.1 z := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z => mul_assoc s (ψ z) _)
  rw [this, hψ, mul_zero]

/-- All multiples of one real variable kill the sets which it generates. -/
theorem kill_one [IsFiniteMeasure M] {Y : Ω → ℝ} (hY : Measurable Y) {Z : Ω → ℂ}
    (hZ : Integrable Z M) (h : ∀ s : ℝ, ∫ ω, Z ω * cis (s * Y ω) ∂M = 0) {B : Set Ω}
    (hB : MeasurableSet[MeasurableSpace.comap Y inferInstance] B) : ∫ ω in B, Z ω ∂M = 0 := by
  refine P1155.kill (Y := fun s : ℝ => fun ω => s * Y ω) (fun s => hY.const_mul s)
    (fun s t => ⟨∑ i ∈ s, t i * i, fun ω => ?_⟩) hZ h (B := B) ?_
  · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  · refine (le_iSup (fun s : ℝ => MeasurableSpace.comap (fun ω => s * Y ω) inferInstance) 1) B ?_
    have e : (fun ω => (1 : ℝ) * Y ω) = Y := funext fun _ => one_mul _
    show MeasurableSet[MeasurableSpace.comap (fun ω => (1 : ℝ) * Y ω) inferInstance] B
    rw [e]; exact hB

/-- Values of a test which does not meet the direction may be recorded. -/
theorem Fresh.restrict [IsFiniteMeasure M] (hK : Measurable K) {θ : Dir} {ξ : Ω → ℂ}
    (hξ : Integrable ξ M) (h : Fresh M K θ ξ) {ψ : PlaneTest} (hψ : ∫ z, ψ z * θ.1 z = 0)
    {B : Set Ω} (hB : MeasurableSet[MeasurableSpace.comap (fun ω => K ω ψ) inferInstance] B) :
    Fresh M K θ (B.indicator ξ) := by
  have hY : Measurable fun ω => K ω ψ := (measurable_distOn_apply ψ).comp hK
  have hBm : MeasurableSet B := hY.comap_le B hB
  rw [fresh_iff hK (hξ.indicator hBm)]
  intro t χ
  have h1 := kill_one hY (defect_int hK hξ θ t χ) (fun s => ?_) hB
  · rw [← integral_indicator hBm] at h1
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ B <;> simp [hω]
  · have h2 := (fresh_iff hK (P1155.mul_cis_int hξ ((measurable_distOn_apply (s • ψ)).comp hK)) θ).1
      (h.cis_mul (int_smul hψ s)) t χ
    rw [← h2]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    show _ = ξ ω * cis (K ω (s • ψ)) * _
    rw [map_smul, smul_eq_mul]; ring

end CriticalFK.P1208
