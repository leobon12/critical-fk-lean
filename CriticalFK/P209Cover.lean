import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! P209: finitely many disjoint intervals of prescribed small sizes, with a large part of the
logarithmic length of `(a, b)`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace CriticalFK.P209

theorem lintegral_inv_Ioo {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ r in Ioo a b, ENNReal.ofReal r⁻¹ = ENNReal.ofReal (Real.log (b / a)) := by
  have hI : IntegrableOn (fun r : ℝ => r⁻¹) (Ioo a b) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
    exact continuousOn_inv₀.mono fun r hr => (ha.trans_le hr.1).ne'
  rw [← ofReal_integral_eq_lintegral_ofReal hI ((ae_restrict_iff' measurableSet_Ioo).2
    (ae_of_all _ fun r hr => inv_nonneg.2 (ha.trans hr.1).le)), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]

theorem exists_intervals {a b : ℝ} (ha : 0 < a) (hab : a < b) (δ : ℝ → ℝ)
    (hδ : ∀ s ∈ Ioo a b, 0 < δ s) :
    ∃ (F : Finset ℝ) (r : ℝ → ℝ), (∀ s ∈ F, s ∈ Ioo a b ∧ 0 < r s ∧ r s < δ s ∧ r s ≤ s / 2 ∧
        a < s - r s ∧ s + r s < b) ∧
      (F : Set ℝ).PairwiseDisjoint (fun s => Ioo (s - r s) (s + r s)) ∧
      Real.log (b / a) / 8 ≤ ∑ s ∈ F, r s / s := by
  let R : ℝ → ℝ := fun s => min (min (δ s) (s / 2)) (min (s - a) (b - s))
  have hR : ∀ s ∈ Ioo a b, 0 < R s := fun s hs => by
    have h1 := hδ s hs
    have h2 := hs.1
    have h3 := hs.2
    simp only [R, lt_min_iff]
    exact ⟨⟨h1, by linarith⟩, by linarith, by linarith⟩
  obtain ⟨t, r, htc, hts, hr, hcov, hdis⟩ := Besicovitch.exists_disjoint_closedBall_covering_ae
    (volume : Measure ℝ) (fun _ => univ) (Ioo a b)
    (fun x _ δ hδ => ⟨δ / 2, mem_univ _, by constructor <;> linarith⟩) R hR
  have hprop : ∀ s ∈ t, s ∈ Ioo a b ∧ 0 < r s ∧ r s < δ s ∧ r s ≤ s / 2 ∧
      a < s - r s ∧ s + r s < b := fun s hs => by
    have h1 := (hr s hs).2.2
    simp only [R, lt_min_iff] at h1
    exact ⟨hts hs, (hr s hs).2.1, h1.1.1, h1.1.2.le, by linarith [h1.2.1], by linarith [h1.2.2]⟩
  have hL : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).2 hab)
  have : Countable t := htc.to_subtype
  let ν : Measure ℝ := volume.withDensity fun r => ENNReal.ofReal r⁻¹
  have hν : ∀ E, MeasurableSet E → ν E = ∫⁻ r in E, ENNReal.ofReal r⁻¹ := fun E hE =>
    withDensity_apply _ hE
  have hsum : ENNReal.ofReal (Real.log (b / a)) ≤ ∑' s : t, ENNReal.ofReal (4 * (r s / s)) := by
    rw [← lintegral_inv_Ioo ha hab.le, ← hν _ measurableSet_Ioo]
    have h0 : ν (Ioo a b \ ⋃ x ∈ t, closedBall x (r x)) = 0 :=
      withDensity_absolutelyContinuous _ _ hcov
    calc ν (Ioo a b) ≤ ν ((Ioo a b \ ⋃ x ∈ t, closedBall x (r x)) ∪
          ⋃ x ∈ t, closedBall x (r x)) := measure_mono (by rw [sdiff_union_self]; exact subset_union_left)
      _ ≤ 0 + ν (⋃ x ∈ t, closedBall x (r x)) := (measure_union_le _ _).trans (by rw [h0])
      _ ≤ ∑' s : t, ν (closedBall (s : ℝ) (r s)) := by
          rw [zero_add]; exact measure_biUnion_le _ htc _
      _ ≤ _ := ENNReal.tsum_le_tsum fun s => ?_
    obtain ⟨h1, h2, -, h4, h5, -⟩ := hprop s s.2
    have hs0 : 0 < (s : ℝ) := ha.trans h1.1
    rw [hν _ measurableSet_closedBall]
    calc _ ≤ ∫⁻ _ in closedBall (s : ℝ) (r s), ENNReal.ofReal (2 / s) := by
          refine setLIntegral_mono' measurableSet_closedBall fun u hu => ENNReal.ofReal_le_ofReal ?_
          have hu' : s / 2 ≤ u := by
            rw [Real.closedBall_eq_Icc] at hu; linarith [hu.1]
          rw [← inv_div]
          exact inv_anti₀ (by linarith) hu'
      _ = _ := by
          rw [setLIntegral_const, Real.volume_closedBall, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have h2 : ENNReal.ofReal (Real.log (b / a) / 2) < ∑' s : t, ENNReal.ofReal (4 * (r s / s)) :=
    ((ENNReal.ofReal_lt_ofReal_iff hL).2 (by linarith)).trans_le hsum
  rw [ENNReal.tsum_eq_iSup_sum, lt_iSup_iff] at h2
  obtain ⟨G, hG⟩ := h2
  refine ⟨G.map (Function.Embedding.subtype _), r, fun s hs => ?_, fun x hx y hy hxy => ?_, ?_⟩
  · obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hs
    exact hprop u u.2
  · obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 hy
    have hsub : ∀ x : ℝ, Ioo (x - r x) (x + r x) ⊆ closedBall x (r x) := fun x => by
      rw [Real.closedBall_eq_Icc]; exact Ioo_subset_Icc_self
    exact (hdis u.2 v.2 hxy).mono (hsub u) (hsub v)
  · have hnn : ∀ s ∈ G, 0 ≤ 4 * (r s / s) := fun s _ => by
      obtain ⟨h1, h2, -⟩ := hprop s s.2
      have hs0 : 0 < (s : ℝ) := ha.trans h1.1
      positivity
    rw [← ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.mul_sum] at hG
    have h3 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 hG
    rw [Finset.sum_map]
    show _ ≤ ∑ s ∈ G, r s / s
    linarith

end CriticalFK.P209
