import CriticalFK.P1182CrossB
import CriticalFK.P1182Plan

/-! P1182: the first piece of the short plan, `P1182.Gap1`, is proved. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1182
open S10 P801 P1022 P1092

/-- Retained couplings for two arbitrary boundary constants. -/
theorem cross_const (hF : S43.U6_1a) (u v : ℝ) (n : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, n < N ∧
    ∀ R T : ℕ, N ≤ R → N ≤ T →
    ∃ P : Measure (DiskPair R T), ∃ flags : MeasurableSpace (DiskPair R T),
    ∃ G : Set (DiskPair R T),
      @AdmissiblePair _ (MeasurableSpace.comap Prod.fst inferInstance)
        (MeasurableSpace.comap Prod.snd inferInstance) flags (by exact Prod.instMeasurableSpace)
        P (P203.fieldBall R) (P203.fieldBall T) (P203.fieldBall n) u v Prod.fst Prod.snd
        (fun x => diskHierarchy (P203.fieldBall R) u x.1)
        (fun x => diskHierarchy (P203.fieldBall T) v x.2) G ∧
      P Gᶜ ≤ ENNReal.ofReal ε := by
  obtain ⟨N, hnN, hN⟩ := Cross.raw u v (n + 2) ε hε
  refine ⟨N, by omega, fun R T hR hT => ?_⟩
  obtain ⟨P, hp, herr⟩ := hN R T hR hT
  have hR' : n + 1 ≤ R := by omega
  have hT' : n + 1 ≤ T := by omega
  exact ⟨Cross.resampledLaw u v n R T hR' hT' P, agreementFlags n R T, FieldAgreement n R T,
    Cross.canonical_admissible hF (Cross.marginals u v n R T hR' hT' P hp)
      (agreementFlags_le (by omega) (by omega)) (agreementFlags_success n R T)
      (ae_of_all _ fun x hx => aligned_of_agreement (by omega) (by omega) hx)
      (Cross.markov u v n R T hR' hT' P hp),
    (Cross.agreement u v n R T hR' hT' (by omega) (by omega) P hp).trans herr⟩

theorem Gap1_of : Gap1 := by
  intro hF p q n ε hε
  choose N h1 h2 using fun e f : Bool =>
    cross_const hF (P203.diskBoundary p e) (P203.diskBoundary q f) n ε hε
  refine ⟨N false false + N false true + N true false + N true true,
    by have := h1 false false; omega, fun R T hR hT e f => h2 e f R T ?_ ?_⟩ <;>
    cases e <;> cases f <;> omega

end CriticalFK.P1182
