import CriticalFK.P76Regularity
import CriticalFK.P76Geometry
import CriticalFK.P76Bounds
import CriticalFK.P76Hilbert
import CriticalFK.F03RationalHilbert

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.P76
open S03 F03

def explicitCut (q A B : ℝ) : S03.Cut :=
  ⟨q-sqrt B, q-sqrt A, fun y => inversionDensity A B ((q-y)^2)⟩

lemma squared_coordinate_mem_open {A B q y : ℝ} (hA : 0 < A) (hAB : A < B)
    (hy : y ∈ Ioo (q-sqrt B) (q-sqrt A)) : (q-y)^2 ∈ Ioo A B := by
  have hsA := sq_sqrt hA.le
  have hsB := sq_sqrt (hA.trans hAB).le
  have hα := sqrt_pos.mpr hA
  have hβ := sqrt_pos.mpr (hA.trans hAB)
  constructor <;> nlinarith [hy.1, hy.2]

lemma inversionDensity_square_sqrt {A B : ℝ} (hA : 0 < A) (hAB : A < B) (s : ℝ) :
    inversionDensity A B ((sqrt s)^2) = inversionDensity A B s := by
  by_cases hs : 0 ≤ s
  · rw [sq_sqrt hs]
  · have hs' : s ≤ 0 := (lt_of_not_ge hs).le
    have hB : 0 < B := hA.trans hAB
    have hpoly : (s-A)*(B-s) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have hz : sqrt (-(A*B)) = 0 := sqrt_eq_zero_of_nonpos (by nlinarith [mul_pos hA hB])
    simp [inversionDensity, cutRoot, sqrt_eq_zero_of_nonpos hs',
      sqrt_eq_zero_of_nonpos hpoly, hz]

lemma explicitCut_moments {A B q : ℝ} (hA : 0 < A) (hAB : A < B)
    (hmean : moment A B 1 = q) (p : ℕ) :
    (∫ y in (explicitCut q A B).left..(explicitCut q A B).right,
      y^p*(explicitCut q A B).rho y) = diskMoment A B q p := by
  have hgeo := cut_geometry_of_mean hA hAB hmean
  have hab : q-sqrt B < q-sqrt A := by linarith [hgeo.1, hgeo.2.1]
  have hc : Continuous (fun y : ℝ => inversionDensity A B ((q-y)^2)) :=
    (inversionDensity_continuous hA hAB).comp (by fun_prop)
  have hlo : (q-(q-sqrt A))^2 = A := by simp [sq_sqrt hA.le]
  have hhi : (q-(q-sqrt B))^2 = B := by simp [sq_sqrt (hA.trans hAB).le]
  change (∫ y in q-sqrt B..q-sqrt A, y^p*inversionDensity A B ((q-y)^2)) = _
  rw [integral_sqrt_coordinate (f := fun y => y^p*inversionDensity A B ((q-y)^2)) hab.le hgeo.2.2.2
    ((continuousOn_id.pow p).mul hc.continuousOn), hlo, hhi]
  simp only [sub_sub_cancel, inversionDensity_square_sqrt hA hAB, diskMoment]

/-- Analytic assembly for the actual-model resolvent. The displayed moment
identification remains a required input; this is not `U3_resolvent_of`. -/
theorem explicitCut_isResolvent (hcrit : CriticalFK.S03.U3_criticalDisk)
    {x A B : ℝ} (hxX : x < X) (hA : 0 < A) (hAB : A < B)
    (hmean : moment A B 1 = c x)
    (hmom : ∀ p : ℕ, F p x = diskMoment A B (c x) p) :
    S03.IsResolvent x (explicitCut (c x) A B) := by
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
  have hpos : ∀ y ∈ Ioo C.left C.right, 0 < C.rho y := by
    intro y hy
    exact (explicit_density_properties hA hAB).2.2.2 _
      (squared_coordinate_mem_open hA hAB hy)
  have hm : ∀ p : ℕ, F p x = ∫ y in C.left..C.right, y^p*C.rho y := by
    intro p
    exact (hmom p).trans (explicitCut_moments hA hAB hmean p).symm
  refine ⟨hl.le, hr, hgeo.2.2.1,
    cut_right_le_cStar_of_moments hcrit hxX.le hl.le hc.continuousOn hzero hpos hm,
    hbc, hc.continuousOn, ?_, hzero.1, hzero.2, hpos, ?_, hm, ?_⟩
  · apply (inversionDensity_contDiffOn hA hAB).comp
    · exact (contDiffOn_const.sub contDiffOn_id).pow 2
    · exact fun y hy => squared_coordinate_mem_open hA hAB hy
  · have hh := hm 0
    simpa only [F_zero, pow_zero, one_mul] using hh.symm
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

end CriticalFK.P76
