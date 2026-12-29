import CriticalFK.P76Candidate
import CriticalFK.P76EndpointExistence

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.P76
open S03 F03

/-- The normalized explicit construction solves the analytic equation. This
statement deliberately does not identify its moments with `S03.F`. -/
theorem explicitCut_analytic {x A B : ℝ} (hA : 0 < A) (hAB : A < B)
    (hmean : moment A B 1 = c x)
    (hnorm : densityMass A B (inversionDensity A B) = 1) :
    let C := explicitCut (c x) A B
    C.left < 0 ∧ 0 < C.right ∧ |C.left| ≤ C.right ∧ C.right < c x ∧
      ContinuousOn C.rho (Icc C.left C.right) ∧
      ContDiffOn ℝ 1 C.rho (Ioo C.left C.right) ∧
      C.rho C.left = 0 ∧ C.rho C.right = 0 ∧
      (∀ y ∈ Ioo C.left C.right, 0 < C.rho y) ∧
      (∫ y in C.left..C.right, C.rho y) = 1 ∧
      ∀ y ∈ Ioo C.left C.right,
        Tendsto (truncatedResolvent x C y) (𝓝[>] 0) (𝓝 (y/2)) := by
  let C := explicitCut (c x) A B
  have hgeo := cut_geometry_of_mean hA hAB hmean
  have hl : C.left < 0 := hgeo.1
  have hr : 0 < C.right := hgeo.2.1
  have hab : C.left < C.right := hl.trans hr
  have hbc : C.right < c x := hgeo.2.2.2
  have hc : Continuous C.rho :=
    (inversionDensity_continuous hA hAB).comp (by fun_prop)
  have hzero : C.rho C.left = 0 ∧ C.rho C.right = 0 := by
    dsimp [C, explicitCut]
    simp only [sub_sub_cancel, sq_sqrt hA.le, sq_sqrt (hA.trans hAB).le]
    exact ⟨(explicit_density_properties hA hAB).2.2.1,
      (explicit_density_properties hA hAB).2.1⟩
  refine ⟨hl, hr, hgeo.2.2.1, hbc, hc.continuousOn, ?_, hzero.1, hzero.2, ?_, ?_, ?_⟩
  · apply (inversionDensity_contDiffOn hA hAB).comp
    · exact (contDiffOn_const.sub contDiffOn_id).pow 2
    · exact fun y hy => squared_coordinate_mem_open hA hAB hy
  · intro y hy
    exact (explicit_density_properties hA hAB).2.2.2 _
      (squared_coordinate_mem_open hA hAB hy)
  · have he := explicitCut_moments hA hAB hmean 0
    have hn : diskMoment A B (c x) 0 = 1 := by
      simpa only [diskMoment, pow_zero, one_mul, densityMass] using hnorm
    simpa only [pow_zero, one_mul] using he.trans hn
  · apply hilbert_resolvent hab hbc hc.continuousOn
    have htr : (fun s => C.rho (c x-sqrt s)) = inversionDensity A B := by
      funext s
      dsimp [C, explicitCut]
      rw [sub_sub_cancel, inversionDensity_square_sqrt hA hAB]
    have hPV := inversionDensity_hilbert hA hAB
    rw [hmean] at hPV
    rw [htr]
    simpa only [C, explicitCut, sub_sub_cancel, sq_sqrt hA.le,
      sq_sqrt (hA.trans hAB).le] using hPV

theorem exists_analytic_cut {x : ℝ} (hx : 0 < x) (hxX : x < X) :
    ∃ C : S03.Cut,
      C.left < 0 ∧ 0 < C.right ∧ |C.left| ≤ C.right ∧ C.right < c x ∧
      ContinuousOn C.rho (Icc C.left C.right) ∧
      ContDiffOn ℝ 1 C.rho (Ioo C.left C.right) ∧
      C.rho C.left = 0 ∧ C.rho C.right = 0 ∧
      (∀ y ∈ Ioo C.left C.right, 0 < C.rho y) ∧
      (∫ y in C.left..C.right, C.rho y) = 1 ∧
      ∀ y ∈ Ioo C.left C.right,
        Tendsto (truncatedResolvent x C y) (𝓝[>] 0) (𝓝 (y/2)) := by
  obtain ⟨A, B, hA, hAB, hmean, hnorm⟩ := exists_normalized_endpoints (cStar_lt_c hx hxX)
  exact ⟨explicitCut (c x) A B, explicitCut_analytic hA hAB hmean hnorm⟩

end CriticalFK.P76
