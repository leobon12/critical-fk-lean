import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.UrysohnsLemma

/-! P290, 2: abstract lemmas about laws on Polish spaces: domination by continuous tests, and convergence in probability from the
identification of all limit laws. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical BoundedContinuousFunction

namespace CriticalFK.P290

/-- An inequality for all continuous tests with values in `[0,1]` holds for all Borel sets. -/
theorem le_of_tests {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [NormalSpace E]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [μ.WeaklyRegular] [ν.OuterRegular] {e : ℝ≥0∞}
    (h : ∀ f : C(E, ℝ), (∀ x, f x ∈ Icc (0 : ℝ) 1) → ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂ν + e)
    {B : Set E} (hB : MeasurableSet B) : μ B ≤ ν B + e := by
  refine le_of_forall_lt fun r hr => ?_
  obtain ⟨K, hKB, hK, hrK⟩ := hB.exists_lt_isClosed_of_ne_top (measure_ne_top μ B) hr
  refine lt_of_lt_of_le hrK (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
  obtain ⟨U, hBU, hU, hUν⟩ := B.exists_isOpen_lt_add (μ := ν) (measure_ne_top ν B) (ENNReal.coe_ne_zero.2 hε.ne')
  obtain ⟨f, f0, f1, f01⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl hK
    (disjoint_left.2 fun x hx hx' => hx (hBU (hKB hx')))
  have h1 : μ K ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
    rw [← lintegral_indicator_one hK.measurableSet]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, f1 hx]; simp
    · rw [indicator_of_notMem hx]; exact zero_le
  have h2 : ∫⁻ x, ENNReal.ofReal (f x) ∂ν ≤ ν U := by
    rw [← lintegral_indicator_one hU.measurableSet]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]; exact ENNReal.ofReal_le_one.2 (f01 x).2
    · rw [f0 hx]; simp
  calc μ K ≤ ν U + e := h1.trans ((h f f01).trans (add_le_add h2 le_rfl))
    _ ≤ (ν B + ε) + e := add_le_add hUν.le le_rfl
    _ = ν B + e + ε := by ring

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Extraction.** Frequently bad events of mass `≥ δ`, minus countably many families of exceptional events which are each rare for large `n`:
some point is frequently bad, and along these times it leaves each family of exceptional events for good. -/
theorem exists_frequently {Q : Measure Ω} [IsFiniteMeasure Q] {Bad : ℕ → Set Ω} {U : ℕ → ℕ → Set Ω} {Z : Set Ω} (hZ : Q Z = 0)
    (hB : ∀ n, NullMeasurableSet (Bad n) Q) {δ : ℝ≥0∞} (hδ : δ ≠ 0) (hδ' : δ ≠ ⊤) (h1 : ∃ᶠ n in atTop, δ ≤ Q (Bad n))
    (h2 : ∀ i, ∀ᶠ n in atTop, Q (U i n) ≤ δ * 4⁻¹ ^ (i + 1)) :
    ∃ ω ∉ Z, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (∀ m, ω ∈ Bad (ψ m)) ∧ ∀ i, ∀ᶠ m in atTop, ω ∉ U i (ψ m) := by
  -- times with many families under control
  have step : ∀ N i : ℕ, ∃ n > N, δ ≤ Q (Bad n) ∧ ∀ j < i, Q (U j n) ≤ δ * 4⁻¹ ^ (j + 1) := fun N i => by
    have h3 : ∀ᶠ n in atTop, ∀ j < i, Q (U j n) ≤ δ * 4⁻¹ ^ (j + 1) := by
      have := (Finset.range i).eventually_all (l := atTop) (p := fun j n => Q (U j n) ≤ δ * 4⁻¹ ^ (j + 1))
      simp only [Finset.mem_range] at this
      exact this.2 fun j _ => h2 j
    obtain ⟨n, h, h', h''⟩ := (h1.and_eventually (h3.and (eventually_gt_atTop N))).exists
    exact ⟨n, h'', h, h'⟩
  choose nx hnx hb hu using step
  let φ : ℕ → ℕ := Nat.rec (nx 0 0) fun k N => nx N (k + 1)
  have e0 : ∀ k, φ (k + 1) = nx (φ k) (k + 1) := fun k => rfl
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun k => by rw [e0]; exact hnx _ _
  have hbφ : ∀ k, δ ≤ Q (Bad (φ k)) := fun k => by cases k with
    | zero => exact hb _ _
    | succ k => rw [e0]; exact hb _ _
  have huφ : ∀ k, ∀ j < k, Q (U j (φ k)) ≤ δ * 4⁻¹ ^ (j + 1) := fun k => by cases k with
    | zero => intro j hj; omega
    | succ k => rw [e0]; exact hu _ _
  -- the good part of the bad events
  let R : ℕ → Set Ω := fun k => ⋃ j ∈ Finset.range k, toMeasurable Q (U j (φ k))
  have hR : ∀ k, Q (R k) ≤ δ * 2⁻¹ := fun k => by
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc ∑ j ∈ Finset.range k, Q (toMeasurable Q (U j (φ k))) ≤ ∑ j ∈ Finset.range k, δ * 4⁻¹ ^ (j + 1) :=
          Finset.sum_le_sum fun j hj => by rw [measure_toMeasurable]; exact huφ k j (Finset.mem_range.1 hj)
      _ ≤ ∑' j : ℕ, δ * 4⁻¹ ^ (j + 1) := ENNReal.sum_le_tsum _
      _ ≤ ∑' j : ℕ, δ * (2⁻¹ * 2⁻¹ ^ (j + 1)) := ENNReal.tsum_le_tsum fun j => by
          gcongr
          rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), mul_pow]
          gcongr
          exact pow_le_of_le_one zero_le (ENNReal.inv_le_one.2 one_le_two) (by omega)
      _ = δ * 2⁻¹ := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
            ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
  let G : ℕ → Set Ω := fun k => Bad (φ k) \ R k
  have hRm : ∀ k, MeasurableSet (R k) := fun k =>
    Finset.measurableSet_biUnion _ fun j _ => measurableSet_toMeasurable _ _
  have hG : ∀ k, δ * 2⁻¹ ≤ Q (G k) := fun k => by
    have h4 : Q (Bad (φ k)) ≤ Q (G k) + Q (R k) := (measure_mono (by intro x hx; by_cases h : x ∈ R k; exacts [Or.inr h, Or.inl ⟨hx, h⟩])).trans
      (measure_union_le _ _)
    have h5 : δ ≤ Q (G k) + δ * 2⁻¹ := (hbφ k).trans (h4.trans (add_le_add le_rfl (hR k)))
    have h6 : δ * 2⁻¹ + δ * 2⁻¹ = δ := by rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
    have h7 : δ * 2⁻¹ ≠ ⊤ := ENNReal.mul_ne_top hδ' (by simp)
    exact (ENNReal.add_le_add_iff_right h7).1 (h6.le.trans h5)
  have hGm : ∀ k, NullMeasurableSet (G k) Q := fun k => (hB _).diff (hRm k).nullMeasurableSet
  have h8 : δ * 2⁻¹ ≤ Q (⋂ N, ⋃ k ≥ N, G k) := by
    have ha : Antitone fun N => ⋃ k ≥ N, G k := fun M N h => biUnion_subset_biUnion_left fun k (hk : N ≤ k) => h.trans hk
    refine ge_of_tendsto' (tendsto_measure_iInter_atTop (μ := Q)
      (fun N => .iUnion fun k => .iUnion fun _ => hGm k) ha ⟨0, measure_ne_top _ _⟩) fun N => ?_
    exact (hG N).trans (measure_mono (subset_biUnion_of_mem (u := G) (show N ∈ {k | k ≥ N} from le_refl N)))
  have h9 : ((⋂ N, ⋃ k ≥ N, G k) \ Z).Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := Q) fun h => ?_
    rw [measure_sdiff_null hZ] at h
    rw [h] at h8
    exact (mul_ne_zero hδ (by simp)) (le_antisymm h8 zero_le)
  obtain ⟨ω, hω, hωZ⟩ := h9
  have hf : ∃ᶠ k in atTop, ω ∈ G k := frequently_atTop.2 fun N => by
    obtain ⟨k, hk, h⟩ := mem_iUnion₂.1 (mem_iInter.1 hω N)
    exact ⟨k, hk, h⟩
  obtain ⟨χ, hχ, h⟩ := extraction_of_frequently_atTop hf
  refine ⟨ω, hωZ, φ ∘ χ, hφ.comp hχ, fun m => (h m).1, fun i => ?_⟩
  filter_upwards [hχ.tendsto_atTop.eventually_gt_atTop i] with m hm hU
  exact (h m).2 (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hm)) (subset_toMeasurable _ _ hU))

end CriticalFK.P290
