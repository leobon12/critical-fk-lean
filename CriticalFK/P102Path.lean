import Mathlib

/-! Càdlàg functions on `[0,∞)`: step functions, local finite sums, limits
which are uniform on compact time intervals. -/
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace CriticalFK.P102

theorem isCadlag_step (x c : ℝ) : IsCadlag fun t : ℝ≥0 => if x ≤ (t : ℝ) then c else 0 := by
  have hr : ∀ t : ℝ≥0, x ≤ t → ∀ s ∈ Ioi t, (if x ≤ (s : ℝ) then c else 0) = c := by
    intro t ht s hs
    exact ite_eq_left (ht.trans (NNReal.coe_le_coe.2 (le_of_lt hs)))
  have hl : ∀ t : ℝ≥0, (t : ℝ) ≤ x → ∀ s ∈ Iio t, (if x ≤ (s : ℝ) then c else 0) = 0 := by
    intro t ht s hs
    exact ite_eq_right (not_le.2 ((NNReal.coe_lt_coe.2 hs).trans_le ht))
  have hlt : ∀ t : ℝ≥0, x < t →
      (fun s : ℝ≥0 => if x ≤ (s : ℝ) then c else 0) =ᶠ[𝓝 t] fun _ => c := by
    intro t ht
    filter_upwards [(isOpen_Ioi.preimage NNReal.continuous_coe).mem_nhds
      (show t ∈ ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioi x from ht)] with s hs
    exact ite_eq_left (le_of_lt hs)
  have hgt : ∀ t : ℝ≥0, (t : ℝ) < x →
      (fun s : ℝ≥0 => if x ≤ (s : ℝ) then c else 0) =ᶠ[𝓝 t] fun _ => 0 := by
    intro t ht
    filter_upwards [(isOpen_Iio.preimage NNReal.continuous_coe).mem_nhds
      (show t ∈ ((↑) : ℝ≥0 → ℝ) ⁻¹' Iio x from ht)] with s hs
    exact ite_eq_right (not_le.2 hs)
  refine ⟨fun t => ?_, fun t => ?_⟩
  · rcases le_or_gt x t with h | h
    · refine (continuousWithinAt_const (b := c)).congr (hr t h) ?_
      exact ite_eq_left h
    · exact ((continuousAt_const (y := (0 : ℝ))).congr (hgt t h).symm).continuousWithinAt
  · rcases lt_or_ge x t with h | h
    · exact ⟨c, (tendsto_const_nhds.congr' (hlt t h).symm).mono_left nhdsWithin_le_nhds⟩
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hl t h s hs).symm

theorem isCadlag_finsetSum {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0 → ℝ)
    (h : ∀ i ∈ s, IsCadlag (f i)) : IsCadlag fun t => ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).fun_add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

/-- Being càdlàg is a local property. -/
theorem isCadlag_of_local {f : ℝ≥0 → ℝ}
    (h : ∀ T : ℕ, ∃ g : ℝ≥0 → ℝ, IsCadlag g ∧ ∀ t : ℝ≥0, (t : ℝ) ≤ T → f t = g t) :
    IsCadlag f := by
  have key : ∀ t : ℝ≥0, ∃ g : ℝ≥0 → ℝ, IsCadlag g ∧ f =ᶠ[𝓝 t] g := by
    intro t
    obtain ⟨T, hT⟩ := exists_nat_gt (t : ℝ)
    obtain ⟨g, hg, hfg⟩ := h T
    refine ⟨g, hg, ?_⟩
    filter_upwards [(isOpen_Iio.preimage NNReal.continuous_coe).mem_nhds
      (show t ∈ ((↑) : ℝ≥0 → ℝ) ⁻¹' Iio (T : ℝ) from hT)] with s hs
    exact hfg s (le_of_lt hs)
  refine ⟨fun t => ?_, fun t => ?_⟩
  · obtain ⟨g, hg, e⟩ := key t
    exact (hg.isRightContinuous t).congr_of_eventuallyEq (e.filter_mono nhdsWithin_le_nhds)
      e.eq_of_nhds
  · obtain ⟨g, hg, e⟩ := key t
    obtain ⟨l, hl⟩ := hg.tendsto_nhdsLT t
    exact ⟨l, hl.congr' (e.filter_mono nhdsWithin_le_nhds).symm⟩

/-- A limit, uniform on compact time intervals, of càdlàg functions is càdlàg. -/
theorem isCadlag_of_uniform {F : ℕ → ℝ≥0 → ℝ} {f : ℝ≥0 → ℝ} (hF : ∀ n, IsCadlag (F n))
    (h : ∀ T : ℕ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t : ℝ≥0, (t : ℝ) ≤ T → dist (F n t) (f t) < ε) :
    IsCadlag f := by
  have key : ∀ t : ℝ≥0, ∀ ε > 0, ∃ n, ∀ᶠ s in 𝓝 t, dist (F n s) (f s) < ε := by
    intro t ε hε
    obtain ⟨T, hT⟩ := exists_nat_gt (t : ℝ)
    obtain ⟨n, hn⟩ := (h T ε hε).exists
    refine ⟨n, ?_⟩
    filter_upwards [(isOpen_Iio.preimage NNReal.continuous_coe).mem_nhds
      (show t ∈ ((↑) : ℝ≥0 → ℝ) ⁻¹' Iio (T : ℝ) from hT)] with s hs
    exact hn s (le_of_lt hs)
  refine ⟨fun t => ?_, fun t => ?_⟩
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := key t (ε / 3) (by linarith)
    have h1 := Metric.tendsto_nhds.1 ((hF n).isRightContinuous t) (ε / 3) (by linarith)
    filter_upwards [h1, hn.filter_mono nhdsWithin_le_nhds] with s hs1 hs2
    have h3 := hn.self_of_nhds
    calc dist (f s) (f t) ≤ dist (f s) (F n s) + dist (F n s) (F n t) + dist (F n t) (f t) :=
          dist_triangle4 _ _ _ _
      _ < ε := by rw [dist_comm (f s)]; linarith
  · rcases eq_or_neBot (𝓝[<] t) with hb | hb
    · exact ⟨0, by rw [hb]; exact tendsto_bot⟩
    refine CompleteSpace.complete (f := map f (𝓝[<] t)) ?_
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨n, hn⟩ := key t (ε / 4) (by linarith)
    obtain ⟨l, hl⟩ := (hF n).tendsto_nhdsLT t
    have h1 := Metric.tendsto_nhds.1 hl (ε / 4) (by linarith)
    have h2 := h1.and (hn.filter_mono nhdsWithin_le_nhds)
    refine ⟨f '' _, image_mem_map h2, ?_⟩
    rintro _ ⟨a, ⟨ha1, ha2⟩, rfl⟩ _ ⟨b, ⟨hb1, hb2⟩, rfl⟩
    have e1 : dist (f a) l < ε / 2 := by
      calc dist (f a) l ≤ dist (f a) (F n a) + dist (F n a) l := dist_triangle _ _ _
        _ < ε / 2 := by rw [dist_comm (f a)]; linarith
    have e2 : dist (f b) l < ε / 2 := by
      calc dist (f b) l ≤ dist (f b) (F n b) + dist (F n b) l := dist_triangle _ _ _
        _ < ε / 2 := by rw [dist_comm (f b)]; linarith
    calc dist (f a) (f b) ≤ dist (f a) l + dist (f b) l := dist_triangle_right _ _ _
      _ < ε := by linarith

/-- Geometric control of the increments gives a limit, uniformly on compact intervals. -/
theorem uniform_of_geometric {F : ℕ → ℝ≥0 → ℝ} {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    (h : ∀ T : ℕ, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ t : ℝ≥0, (t : ℝ) ≤ T →
      dist (F n t) (F (n + 1) t) ≤ C * ρ ^ n) :
    (∀ t, Tendsto (fun n => F n t) atTop (𝓝 (limUnder atTop fun n => F n t))) ∧
    ∀ T : ℕ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t : ℝ≥0, (t : ℝ) ≤ T →
      dist (F n t) (limUnder atTop fun n => F n t) < ε := by
  have key : ∀ T : ℕ, ∃ C : ℝ, ∀ᶠ m in atTop, ∀ t : ℝ≥0, (t : ℝ) ≤ T →
      ∀ n, dist (F (n + m) t) (F (n + 1 + m) t) ≤ (C * ρ ^ m) * ρ ^ n := by
    intro T
    obtain ⟨C, hC⟩ := h T
    obtain ⟨m, hm⟩ := eventually_atTop.1 hC
    refine ⟨C, eventually_atTop.2 ⟨m, fun k hk t ht n => ?_⟩⟩
    have := hm (n + k) (by omega) t ht
    rw [show n + 1 + k = n + k + 1 by ring]
    exact this.trans (le_of_eq (by rw [pow_add]; ring))
  have hlim : ∀ t, Tendsto (fun n => F n t) atTop (𝓝 (limUnder atTop fun n => F n t)) := by
    intro t
    obtain ⟨T, hT⟩ := exists_nat_ge (t : ℝ)
    obtain ⟨C, hC⟩ := key T
    obtain ⟨m, hm⟩ := hC.exists
    have hc : CauchySeq fun n => F (n + m) t := cauchySeq_of_le_geometric ρ _ h1 (hm t hT)
    exact ((cauchySeq_shift m).1 hc).tendsto_limUnder
  refine ⟨hlim, fun T ε hε => ?_⟩
  obtain ⟨C, hC⟩ := key T
  have hz : Tendsto (fun m : ℕ => C * ρ ^ m / (1 - ρ)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul C).div_const (1 - ρ)
  filter_upwards [hC, hz.eventually (gt_mem_nhds hε)] with m hm hlt t ht
  have := dist_le_of_le_geometric_of_tendsto₀ ρ (C * ρ ^ m) h1 (hm t ht)
    ((tendsto_add_atTop_iff_nat m).2 (hlim t))
  simp only [zero_add] at this
  exact this.trans_lt hlt

end CriticalFK.P102
