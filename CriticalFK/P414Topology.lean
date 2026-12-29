import CriticalFK.S22StatementsCalibration

/-! P414: the two deterministic facts of p.212 (rescaling of compact graphs, subsequence principle)
and a continuous-mapping lemma for a deterministic convergent parameter. No hypotheses. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace CriticalFK.P414

theorem CommonSubsequenceLimit_of : CriticalFK.S22.CommonSubsequenceLimit := by
  intro E _ x y h
  by_contra hn
  obtain ⟨U, hU, hf⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨s, hs, hsU⟩ := extraction_of_frequently_atTop hf
  obtain ⟨t, _, ht⟩ := h s hs
  obtain ⟨n, hn⟩ := (ht.eventually hU).exists
  exact hsU _ hn

theorem GraphRescaling_of : CriticalFK.S22.GraphRescaling := by
  intro S _ _ _ K D a c hK hD hc hlim ha
  have hDc : Continuous fun p : S × S => c * D p.1 p.2 := continuous_const.mul hD
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hDc.continuousOn
  set G := S22.distanceGraph (fun x y => c * D x y) with hG
  have hGr : G = range (fun p : S × S => (p.1, p.2, c * D p.1 p.2)) := by
    ext ⟨x, y, r⟩
    simp only [hG, S22.distanceGraph, mem_ofPred_eq, mem_range, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro rfl; exact ⟨x, y, rfl, rfl, rfl⟩
    · rintro ⟨x', y', rfl, rfl, rfl⟩; rfl
  have hGc : IsCompact G := by
    rw [hGr]
    exact isCompact_range (continuous_fst.prodMk (continuous_snd.prodMk hDc))
  have hGn : G.Nonempty := by rw [hGr]; exact range_nonempty _
  have key (n : ℕ) (r : ℝ) (x' y' : S) (h : |r - c * D x' y'| ≤ Metric.hausdorffDist (K n) G) :
      |a n * r - D x' y'| ≤
        |a n| * Metric.hausdorffDist (K n) G + |a n - c⁻¹| * M := by
    have e : a n * r - D x' y' =
        a n * (r - c * D x' y') + (a n - c⁻¹) * (c * D x' y') := by
      field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    gcongr
    exact hM (x', y') (mem_univ _)
  have hb : Tendsto (fun n => Metric.hausdorffDist (K n) G +
      (|a n| * Metric.hausdorffDist (K n) G + |a n - c⁻¹| * M)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => |a n - c⁻¹|) atTop (𝓝 0) := by
      simpa using (ha.sub_const c⁻¹).abs
    simpa using hlim.add ((ha.abs.mul hlim).add (h1.mul_const M))
  refine squeeze_zero (fun _ => Metric.hausdorffDist_nonneg) (fun n => ?_) hb
  have hM0 : 0 ≤ M := (norm_nonneg _).trans
    (hM (Classical.arbitrary S, Classical.arbitrary S) (mem_univ _))
  have hh : 0 ≤ Metric.hausdorffDist (K n) G := Metric.hausdorffDist_nonneg
  have hr : 0 ≤ |a n| * Metric.hausdorffDist (K n) G + |a n - c⁻¹| * M := by positivity
  have fin : Metric.hausdorffEDist (K n) G ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hK n).2 hGn
      (hK n).1.isBounded hGc.isBounded
  have close (x y x' y' : S) (r : ℝ)
      (h : dist (x, y, r) (x', y', c * D x' y') ≤ Metric.hausdorffDist (K n) G) :
      dist (x, y, a n * r) (x', y', D x' y') ≤ Metric.hausdorffDist (K n) G +
        (|a n| * Metric.hausdorffDist (K n) G + |a n - c⁻¹| * M) := by
    simp only [Prod.dist_eq, max_le_iff, Real.dist_eq] at h ⊢
    have := key n r x' y' h.2.2
    exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith⟩
  apply Metric.hausdorffDist_le_of_mem_dist (by linarith)
  · rintro _ ⟨⟨x, y, r⟩, hp, rfl⟩
    obtain ⟨⟨x', y', r'⟩, hq, hd⟩ := hGc.exists_infDist_eq_dist hGn (x, y, r)
    obtain rfl : r' = c * D x' y' := hq
    exact ⟨(x', y', D x' y'), rfl, close _ _ _ _ _
      (hd ▸ Metric.infDist_le_hausdorffDist_of_mem hp fin)⟩
  · rintro ⟨x', y', r'⟩ hq
    obtain rfl : r' = D x' y' := hq
    obtain ⟨⟨x, y, r⟩, hp, hd⟩ := (hK n).1.exists_infDist_eq_dist (hK n).2 (x', y', c * D x' y')
    refine ⟨(x, y, a n * r), ⟨_, hp, rfl⟩, ?_⟩
    rw [dist_comm]
    apply close
    have h := Metric.infDist_le_hausdorffDist_of_mem (x := (x', y', c * D x' y')) (s := G)
      (t := K n) rfl (by rwa [Metric.hausdorffEDist_comm])
    rwa [hd, dist_comm, Metric.hausdorffDist_comm] at h

/-- Continuous mapping with a deterministic parameter `l k → l₀`, on any topological space. -/
theorem weakLimit_parameter {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : ℕ → Measure X} {ν : Measure X} (h : S03.WeakLimit μ ν)
    (F : ℝ≥0 → X → ℝ) (hF : Continuous (Function.uncurry F)) (C : ℝ)
    (hC : ∀ l x, |F l x| ≤ C) {l : ℕ → ℝ≥0} {l₀ : ℝ≥0} (hl : Tendsto l atTop (𝓝 l₀)) :
    Tendsto (fun k => ∫ x, F (l k) x ∂μ k) atTop (𝓝 (∫ x, F l₀ x ∂ν)) := by
  have := h.1
  have := h.2.1
  let B : ℕ → Set ℝ≥0 := fun j => Metric.closedBall l₀ (1 / ((j : ℝ) + 1))
  let H : ℕ → X → ℝ := fun j x => sSup ((fun m => |F m x - F l₀ x|) '' B j)
  have hr (j : ℕ) : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
  have hmem (j : ℕ) : l₀ ∈ B j := Metric.mem_closedBall_self (hr j).le
  have hd (m : ℝ≥0) (x : X) : |F m x - F l₀ x| ≤ 2 * C :=
    (abs_sub _ _).trans (by linarith [hC m x, hC l₀ x])
  have hbdd (j : ℕ) (x : X) : BddAbove ((fun m => |F m x - F l₀ x|) '' B j) :=
    ⟨2 * C, by rintro _ ⟨m, _, rfl⟩; exact hd m x⟩
  have hle (j : ℕ) (x : X) {m : ℝ≥0} (hm : m ∈ B j) : |F m x - F l₀ x| ≤ H j x :=
    le_csSup (hbdd j x) ⟨m, hm, rfl⟩
  have h0 (j : ℕ) (x : X) : 0 ≤ H j x := (abs_nonneg _).trans (hle j x (hmem j))
  have hub (j : ℕ) (x : X) : H j x ≤ 2 * C :=
    csSup_le ⟨_, _, hmem j, rfl⟩ (by rintro _ ⟨m, _, rfl⟩; exact hd m x)
  have hcF (m : ℝ≥0) : Continuous (F m) := hF.comp (continuous_const.prodMk continuous_id)
  have hcH (j : ℕ) : Continuous (H j) := by
    apply (isCompact_closedBall l₀ (1 / ((j : ℝ) + 1))).continuous_sSup
      (f := fun x m => |F m x - F l₀ x|)
    exact ((hF.comp (continuous_snd.prodMk continuous_fst)).sub
      ((hcF l₀).comp continuous_fst)).abs
  have hint (g : X → ℝ) (hg : Continuous g) (R : ℝ) (hR : ∀ x, |g x| ≤ R) (ρ : Measure X)
      [IsFiniteMeasure ρ] : Integrable g ρ :=
    Integrable.of_bound hg.measurable.aestronglyMeasurable R (ae_of_all _ hR)
  have hHabs (j : ℕ) (x : X) : |H j x| ≤ 2 * C := by rw [abs_of_nonneg (h0 j x)]; exact hub j x
  have hHlim : Tendsto (fun j => ∫ x, H j x ∂ν) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := ν) (F := H) (f := fun _ => 0)
      (fun _ => 2 * C) (fun j => (hcH j).measurable.aestronglyMeasurable) (integrable_const _)
      (fun j => ae_of_all _ (hHabs j)) (ae_of_all _ fun x => ?_)
    · simpa using this
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hx : Continuous fun m => F m x := hF.comp (continuous_id.prodMk continuous_const)
    obtain ⟨δ, hδ, hb⟩ := Metric.continuous_iff.mp hx l₀ (ε / 2) (half_pos hε)
    obtain ⟨J, hJ⟩ := exists_nat_one_div_lt hδ
    refine ⟨J, fun j hj => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 j x)]
    refine lt_of_le_of_lt (csSup_le ⟨_, _, hmem j, rfl⟩ ?_) (half_lt_self hε)
    rintro _ ⟨m, hm, rfl⟩
    refine (hb m (lt_of_le_of_lt (Metric.mem_closedBall.mp hm) (lt_of_le_of_lt ?_ hJ))).le
    gcongr
  have hbase : Tendsto (fun k => ∫ x, F l₀ x ∂μ k) atTop (𝓝 (∫ x, F l₀ x ∂ν)) :=
    h.2.2 (BoundedContinuousFunction.ofNormedAddCommGroup (F l₀) (hcF l₀) C (hC l₀))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj⟩ := (hHlim.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 3))).exists
  have hHk : Tendsto (fun k => ∫ x, H j x ∂μ k) atTop (𝓝 (∫ x, H j x ∂ν)) :=
    h.2.2 (BoundedContinuousFunction.ofNormedAddCommGroup (H j) (hcH j) (2 * C) (hHabs j))
  have e3 := hl.eventually (Metric.closedBall_mem_nhds l₀ (hr j))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hHk.eventually (gt_mem_nhds hj)).and
    (((Metric.tendsto_nhds.mp hbase) (ε / 3) (by linarith)).and e3))
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN k hk
  have h4 : |∫ x, F (l k) x ∂μ k - ∫ x, F l₀ x ∂μ k| ≤ ∫ x, H j x ∂μ k := by
    rw [← integral_sub (hint _ (hcF _) C (hC _) _) (hint _ (hcF _) C (hC _) _)]
    refine abs_integral_le_integral_abs.trans (integral_mono
      ((hint _ (hcF _) C (hC _) _).sub (hint _ (hcF _) C (hC _) _)).abs
      (hint _ (hcH j) _ (hHabs j) _) fun x => hle j x h3)
  rw [Real.dist_eq] at h2 ⊢
  calc _ ≤ |∫ x, F (l k) x ∂μ k - ∫ x, F l₀ x ∂μ k| +
        |∫ x, F l₀ x ∂μ k - ∫ x, F l₀ x ∂ν| := abs_sub_le _ _ _
    _ < ε := by linarith

end CriticalFK.P414
