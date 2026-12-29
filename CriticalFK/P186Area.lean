import CriticalFK.S09StatementsMass

/-! P186: the deterministic finite-measure spatial transfer (P5.17, p.82).
Step functions on matched cells; no hypotheses. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P186

/-- The integral against a finite measure is near the step sum over a finite disjoint family;
the error is the oscillation on the cells and the bound of `f` times the leftover mass. -/
theorem abs_integral_sub_step {Y : Type*} [MeasurableSpace Y] (m : Measure Y) [IsFiniteMeasure m]
    {f : Y → ℝ} (hf : Integrable f m) {M t : ℝ} (hM : ∀ x, |f x| ≤ M) (ht : 0 ≤ t)
    {J : Finset ℕ} {S : ℕ → Set Y} (hS : ∀ i ∈ J, MeasurableSet (S i))
    (hd : Set.PairwiseDisjoint (J : Set ℕ) S) (r : ℕ → ℝ)
    (hr : ∀ i ∈ J, ∀ x ∈ S i, |f x - r i| ≤ t) :
    |∫ x, f x ∂m - ∑ i ∈ J, r i * m.real (S i)| ≤
      t * m.real univ + M * (m.real univ - ∑ i ∈ J, m.real (S i)) := by
  have hU : MeasurableSet (⋃ i ∈ J, S i) := Finset.measurableSet_biUnion J hS
  have hsum : m.real (⋃ i ∈ J, S i) = ∑ i ∈ J, m.real (S i) :=
    measureReal_biUnion_finset hd hS
  have h1 : ∫ x in ⋃ i ∈ J, S i, f x ∂m = ∑ i ∈ J, ∫ x in S i, f x ∂m :=
    integral_biUnion_finset J hS hd fun i _ => hf.integrableOn
  have h2 : ∀ i ∈ J, |∫ x in S i, f x ∂m - r i * m.real (S i)| ≤ t * m.real (S i) := by
    intro i hi
    have e : ∫ x in S i, f x ∂m - r i * m.real (S i) = ∫ x in S i, (f x - r i) ∂m := by
      rw [integral_sub hf.integrableOn (integrable_const _), integral_const, smul_eq_mul,
        measureReal_restrict_apply_univ, mul_comm]
    rw [e, ← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const (measure_lt_top m _) fun x hx => hr i hi x hx
  have h3 : |∫ x in (⋃ i ∈ J, S i)ᶜ, f x ∂m| ≤ M * m.real (⋃ i ∈ J, S i)ᶜ := by
    rw [← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const (measure_lt_top m _) fun x _ => hM x
  rw [measureReal_compl hU, hsum] at h3
  have h4 : |∑ i ∈ J, (∫ x in S i, f x ∂m - r i * m.real (S i))| ≤
      t * ∑ i ∈ J, m.real (S i) := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h2)
  have h5 : ∑ i ∈ J, m.real (S i) ≤ m.real univ := by
    rw [← hsum]; exact measureReal_mono (subset_univ _)
  rw [← integral_add_compl hU hf, h1]
  have e : ∑ i ∈ J, ∫ x in S i, f x ∂m + ∫ x in (⋃ i ∈ J, S i)ᶜ, f x ∂m
      - ∑ i ∈ J, r i * m.real (S i) =
      ∑ i ∈ J, (∫ x in S i, f x ∂m - r i * m.real (S i)) + ∫ x in (⋃ i ∈ J, S i)ᶜ, f x ∂m := by
    rw [Finset.sum_sub_distrib]; ring
  rw [e]
  exact (abs_add_le _ _).trans
    (add_le_add (h4.trans (mul_le_mul_of_nonneg_left h5 ht)) h3)

theorem WeakAreaTransfer_of : CriticalFK.S09.WeakAreaTransfer := by
  classical
  intro Y _ _ _ _ μ ν hμ hν hmass C A hA h
  refine ⟨hμ, hν, fun f hf hb => ?_⟩
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  have hM' : ∀ x, |f x| ≤ |M| := fun x => (hM _ (mem_range_self x)).trans (le_abs_self M)
  have hfi : ∀ (m : Measure Y) [IsFiniteMeasure m], Integrable f m := fun m _ =>
    Integrable.of_bound hf.aestronglyMeasurable |M| (ae_of_all _ hM')
  have hV : 0 ≤ ν.real univ := measureReal_nonneg
  have hM0 := abs_nonneg M
  rw [Metric.tendsto_nhds]
  intro τ hτ
  obtain ⟨t, ht, htV⟩ : ∃ t > 0, t * ν.real univ < τ / 8 := by
    refine ⟨τ / (8 * (ν.real univ + 1)), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  obtain ⟨η, hη, hηM⟩ : ∃ η > 0, |M| * η < τ / 8 := by
    refine ⟨τ / (8 * (|M| + 1)), by positivity, ?_⟩
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  obtain ⟨ρ, hρ, hosc⟩ :=
    Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous hf) t ht
  obtain ⟨J, ⟨hC, hCd, hleft⟩, hAd, hAm, hnear⟩ := h (ρ / 2) (by linarith) η hη
  let r : ℕ → ℝ := fun i => if hi : (C i).Nonempty then f hi.some else 0
  have hrC : ∀ i ∈ J, ∀ x, ∀ y ∈ C i, dist x y < ρ / 2 → |f x - r i| ≤ t := by
    intro i hi x y hy hxy
    have hne : (C i).Nonempty := ⟨y, hy⟩
    simp only [r, hne, dite_true]
    have h1 : dist y hne.some ≤ Metric.diam (C i) :=
      Metric.dist_le_diam_of_mem (Metric.isBounded_of_compactSpace) hy hne.some_mem
    have h2 := (hC i hi).2
    exact (hosc (by linarith [dist_triangle x y hne.some])).le
  have key := abs_integral_sub_step ν (hfi ν) hM' ht.le (fun i hi => (hC i hi).1) hCd r
    fun i hi x hx => hrC i hi x x hx (by simpa using by linarith)
  have hleft' : ν.real univ - ∑ i ∈ J, ν.real (C i) < η := by
    rw [← measureReal_biUnion_finset hCd fun i hi => (hC i hi).1,
      ← measureReal_compl (Finset.measurableSet_biUnion J fun i hi => (hC i hi).1)]
    exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 hleft
  have hm : Tendsto (fun n => (μ n).real univ) atTop (𝓝 (ν.real univ)) := hmass
  have hAm' : ∀ i ∈ J, Tendsto (fun n => (μ n).real (A n i)) atTop (𝓝 (ν.real (C i))) := hAm
  have l1 : Tendsto (fun n => ∑ i ∈ J, r i * (μ n).real (A n i)) atTop
      (𝓝 (∑ i ∈ J, r i * ν.real (C i))) :=
    tendsto_finsetSum J fun i hi => (hAm' i hi).const_mul (r i)
  have l2 : Tendsto (fun n => t * (μ n).real univ +
        |M| * ((μ n).real univ - ∑ i ∈ J, (μ n).real (A n i))) atTop
      (𝓝 (t * ν.real univ + |M| * (ν.real univ - ∑ i ∈ J, ν.real (C i)))) :=
    (hm.const_mul t).add ((hm.sub (tendsto_finsetSum J hAm')).const_mul _)
  have hb2 : t * ν.real univ + |M| * (ν.real univ - ∑ i ∈ J, ν.real (C i)) < τ / 4 := by
    have := mul_le_mul_of_nonneg_left hleft'.le hM0
    linarith
  filter_upwards [hnear (ρ / 2) (by linarith), l2.eventually_lt_const hb2,
    (Metric.tendsto_nhds.1 l1) (τ / 4) (by linarith)] with n h1 h2 h3
  have := hμ n
  have k := abs_integral_sub_step (μ n) (hfi (μ n)) hM' ht.le (fun i _ => hA n i) (hAd n) r
    fun i hi x hx => by
      obtain ⟨y, hy, hxy⟩ := h1 i hi x hx
      exact hrC i hi x y hy hxy
  rw [Real.dist_eq] at h3 ⊢
  have k' := abs_lt.1 (k.trans_lt h2)
  have key' := abs_lt.1 (key.trans_lt hb2)
  have h3' := abs_lt.1 h3
  rw [abs_lt]
  constructor <;> linarith [k'.1, k'.2, key'.1, key'.2, h3'.1, h3'.2]

end CriticalFK.P186
#print axioms CriticalFK.P186.WeakAreaTransfer_of
