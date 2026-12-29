import CriticalFK.P162CauchyBins
import CriticalFK.P162ReferenceBins
import CriticalFK.P162Clock

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162

lemma sum_atoms {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (μ : Measure G) [IsProbabilityMeasure μ] : ∑ c, μ.real {c} = 1 := by
  simpa using sum_measureReal_singleton (μ := μ) (Finset.univ : Finset G)

lemma labelError_from_noncentral {G : Type} [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (o : G) {μ ν : ℕ → Measure G}
    (hμ : ∀ n, IsProbabilityMeasure (μ n)) (hν : ∀ n, IsProbabilityMeasure (ν n))
    {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n)
    (h : ∀ a ≠ o, Tendsto (fun n => c n * ((μ n).real {a} - (ν n).real {a})) atTop (𝓝 0)) :
    Tendsto (fun n => c n * labelError (μ n) (ν n)) atTop (𝓝 0) := by
  apply labelError_scaled_tendsto hc
  intro a
  by_cases ha : a = o
  · subst a
    have H := tendsto_finsetSum (Finset.univ.erase o) (fun a ha => h a (Finset.mem_erase.mp ha).1)
    simp only [Finset.sum_const_zero] at H
    convert H.neg using 1
    · funext n
      let _ := hμ n
      let _ := hν n
      have hs : ∑ a, c n * ((μ n).real {a} - (ν n).real {a}) = 0 := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_atoms, sum_atoms, sub_self, mul_zero]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ o)] at hs
      linarith
    · simp
  · exact h a ha

lemma cauchy_pairLabel_atom {a : ℝ} (ha : 0 < a) {N : ℕ} (h : ℝ≥0)
    (c d : Option (Bool × Fin N)) :
    ((cauchyStepLaw h).map (pairLabel a N)).real {(c,d)} =
      ((cauchyMeasure 0 (F04.cauchyTimeScale h)).map (binLabel a N)).real {c} *
      ((cauchyMeasure 0 (F04.cauchyTimeScale h)).map (binLabel a N)).real {d} := by
  change (((cauchyMeasure 0 (F04.cauchyTimeScale h)).prod
    (cauchyMeasure 0 (F04.cauchyTimeScale h))).map
      (Prod.map (binLabel a N) (binLabel a N))).real {(c,d)} = _
  rw [← Measure.map_prod_map _ _ (measurable_binLabel ha N) (measurable_binLabel ha N),
    ← singleton_prod_singleton, measureReal_prod_prod]

lemma cauchy_none_limit {h : ℕ → ℝ≥0} (hp : ∀ n, 0 < h n)
    (h0 : Tendsto h atTop (𝓝 0)) {a : ℝ} (ha : 0 < a) (N : ℕ) :
    Tendsto (fun n => ((cauchyMeasure 0 (F04.cauchyTimeScale (h n))).map (binLabel a N)).real {none})
      atTop (𝓝 1) := by
  have hz (c : Bool × Fin N) : Tendsto
      (fun n => ((cauchyMeasure 0 (F04.cauchyTimeScale (h n))).map (binLabel a N)).real {some c})
      atTop (𝓝 0) := by
    have H := (cauchy_bin_limit hp h0 ha c).mul (NNReal.tendsto_coe.mpr h0)
    simpa only [NNReal.coe_zero, mul_zero, div_mul_cancel₀ _ (show (h _ : ℝ) ≠ 0 from (show (0 : ℝ) < h _ from hp _).ne')] using H
  have H := tendsto_finsetSum Finset.univ (fun c _ => hz c)
  simp only [Finset.sum_const_zero] at H
  convert (show Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) from tendsto_const_nhds).sub H using 1
  · funext n
    have hs := sum_atoms ((cauchyMeasure 0 (F04.cauchyTimeScale (h n))).map (binLabel a N))
    rw [Fintype.sum_option] at hs
    linarith
  · simp

theorem reference_label_limit {q : ℤ → ℝ} (hq : P33.LogTail q)
    {P : ℕ → ℝ} (hp : ∀ n, 1 < P n) (hP : Tendsto P atTop atTop)
    {a : ℝ} (ha : 0 < a) (N : ℕ) :
    Tendsto (fun n => labelError ((qStepLaw q (P n)).map (pairLabel a N))
      ((cauchyStepLaw (mesh (P n))).map (pairLabel a N)) / mesh (P n)) atTop (𝓝 0) := by
  let _ := hq.isProbabilityMeasure_move
  have hm n : IsProbabilityMeasure (qStepLaw q (P n)) := by unfold qStepLaw; infer_instance
  let _ (n) := hm n
  let u n := (qStepLaw q (P n)).map (pairLabel a N)
  let v n := (cauchyStepLaw (mesh (P n))).map (pairLabel a N)
  have hup n : IsProbabilityMeasure (u n) := by dsimp [u]; infer_instance
  have hvp n : IsProbabilityMeasure (v n) := by dsimp [v]; infer_instance
  have h0 := mesh_tendsto hP
  have hp' n := mesh_pos (hp n)
  have ht (s : Bool) : Tendsto (fun k : ℕ => q (orientInt s k) /
      (Real.log k / (Real.pi ^ 2 * (k : ℝ) ^ 2))) atTop (𝓝 1) := by
    cases s; exact hq.left; exact hq.right
  have hl (c : Bool × Fin N) : Tendsto (fun n => (u n).real {(some c,none)} / mesh (P n)) atTop
      (𝓝 (((a * (c.2.val + 1))⁻¹ - (a * (c.2.val + 2))⁻¹) / 2)) := by
    simp only [u, qStep_left_bin hq.nonneg ha (zero_lt_one.trans (hp _)), div_mesh (hp _)]
    exact (lattice_intensity (ht c.1) (by positivity) (by nlinarith)).comp hP
  have hr (c : Bool × Fin N) : Tendsto (fun n => (u n).real {(none,some c)} / mesh (P n)) atTop
      (𝓝 (((a * (c.2.val + 1))⁻¹ - (a * (c.2.val + 2))⁻¹) / 2)) := by
    simp only [u, qStep_right_bin hq.nonneg ha (zero_lt_one.trans (hp _)), div_mesh (hp _)]
    exact (lattice_intensity (ht c.1) (by positivity) (by nlinarith)).comp hP
  let p n := (cauchyMeasure 0 (F04.cauchyTimeScale (mesh (P n)))).map (binLabel a N)
  have hpbin (c : Bool × Fin N) := cauchy_bin_limit hp' h0 ha c
  have hpnone := cauchy_none_limit hp' h0 ha N
  have hpzero (c : Bool × Fin N) : Tendsto (fun n => (p n).real {some c}) atTop (𝓝 0) := by
    have H := (hpbin c).mul (mesh_coe_tendsto hP)
    simpa only [mul_zero, div_mul_cancel₀ _ (show (mesh (P _) : ℝ) ≠ 0 from (show (0 : ℝ) < mesh (P _) from hp' _).ne')] using H
  have H := labelError_from_noncentral (none,none) hup hvp
    (c := fun n => (mesh (P n) : ℝ)⁻¹) (fun n => by positivity) ?_
  · simpa only [div_eq_mul_inv, mul_comm] using H
  intro c hc
  rcases c with ⟨c,d⟩
  cases c with
  | none =>
    cases d with
    | none => exact (hc rfl).elim
    | some d =>
      have H := (hr d).sub ((hpbin d).mul hpnone)
      simp only [mul_one, sub_self] at H
      convert H using 1
      funext n
      dsimp only [v]
      rw [cauchy_pairLabel_atom ha]
      ring
  | some c =>
    cases d with
    | none =>
      have H := (hl c).sub ((hpbin c).mul hpnone)
      simp only [mul_one, sub_self] at H
      convert H using 1
      funext n
      dsimp only [v]
      rw [cauchy_pairLabel_atom ha]
      ring
    | some d =>
      have H := ((hpbin c).mul (hpzero d)).neg
      simp only [mul_zero, neg_zero] at H
      convert H using 1
      funext n
      dsimp [u,v]
      rw [qStep_both_bins ha, cauchy_pairLabel_atom ha]
      ring

end CriticalFK.P162
