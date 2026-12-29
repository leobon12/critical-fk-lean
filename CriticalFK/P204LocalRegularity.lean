import CriticalFK.P202Lift

/-! Regularity under restriction and for bounded boundary means. These
lemmas let HF7 compare laws on a slit window instead of requiring an
extension of its Dirichlet field to the whole plane. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric LQGMetric IGBlueprint

namespace CriticalFK.P204
open S10

theorem negativeRegularity_restrict {h : PlaneField} (hh : NegativeRegularity h)
    (V : Window) : NegativeRegularity (restrictField V h) := by
  intro K hK hKV ε hε
  obtain ⟨C, hC, hb⟩ := hh K hK (subset_univ _) ε hε
  refine ⟨C, hC, fun φ hφ z hz δ hδ hδ1 hB => ?_⟩
  rw [P202.scaled_restrict hφ hδ hB]
  exact hb φ hφ z hz δ hδ hδ1 (subset_univ _)

theorem smallCarpet_restrict {A : Set ℂ} (hA : SmallCarpet ⊤ A)
    (V : Window) : SmallCarpet V A :=
  fun K hK _ => hA K hK (subset_univ _)

/-- A bounded deterministic mean preserves the same uniform negative
regularity bound as the centered free field. -/
theorem ae_gff_bounded_regular {U : Window} (hU : ZBAdmissible U)
    {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points U))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ z ∈ points U, |m z| ≤ M) :
    ∀ᵐ h ∂gffLaw U m, NegativeRegularity h := by
  have hG := Lib.N25_2.gff_gffLaw hU hm
  have : IsProbabilityMeasure (gffLaw U m) := hG.1
  have hZ := ((Lib.N25_2.gff_iff hm).1 hG).2.2
  filter_upwards [P202.ae_zero_regular hU hZ] with h hh K hK _ ε hε
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ z ∈ K, ‖z‖ ≤ R := by
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨R, hR⟩ := exists_nat_ge r
    exact ⟨R, fun z hz => (mem_closedBall_zero_iff.1 (hr hz)).trans hR⟩
  obtain ⟨C, hC, hbound⟩ := hh R ε hε
  refine ⟨C + M * Real.pi, by positivity, fun φ hφ z hz δ hδ hδ1 hB => ?_⟩
  have h1 := hbound φ hφ z (hR z hz) δ hδ hδ1 hB
  have he : (id h - regular U m) (scaledTest U φ z δ) =
      h (scaledTest U φ z δ) - ∫ w, m w * scaledTest U φ z δ w := by
    show h _ - regular U m _ = _
    rw [Lib.N25_2.regular_apply hm]
  rw [he] at h1
  have h2 := P202.fun_scaled U hφ hδ hB (fun w hw => hb w (hB hw))
  have h3 := mul_le_mul_of_nonneg_left (P202.sq_le_pow hδ hδ1 hε)
    (show 0 ≤ M * Real.pi by positivity)
  have h4 := abs_sub_abs_le_abs_sub (h (scaledTest U φ z δ))
    (∫ w, m w * scaledTest U φ z δ w)
  show |h (scaledTest U φ z δ)| ≤
    (C + M * Real.pi) * δ ^ (2 - (ε : ℝ))
  nlinarith

end CriticalFK.P204
