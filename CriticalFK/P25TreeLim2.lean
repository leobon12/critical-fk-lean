import CriticalFK.P25TreeLim

/-! P25, existence: the identity for the whole tree, if the leaves cover almost everything. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P25
namespace Tr
variable {T : Tr} {B : ℝ}

/-- A set of nodes is exhausted by finite sets. -/
theorem exists_exh (N : Set Nd) : ∃ A : ℕ → Finset Nd, Monotone A ∧ (∀ n, (A n : Set Nd) ⊆ N) ∧
    ∀ ν ∈ N, ∃ n, ν ∈ A n := by
  obtain ⟨f, hf⟩ := exists_injective_nat Nd
  have hfin : ∀ n, {ν | ν ∈ N ∧ f ν < n}.Finite := fun n =>
    ((Set.finite_lt_nat n).preimage hf.injOn).subset fun ν hν => hν.2
  refine ⟨fun n => (hfin n).toFinset, fun m n hmn ν hν => ?_, fun n ν hν => ?_, fun ν hν => ?_⟩
  · rw [Set.Finite.mem_toFinset] at hν ⊢; exact ⟨hν.1, hν.2.trans_le hmn⟩
  · rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hν; exact hν.1
  · exact ⟨f ν + 1, by rw [Set.Finite.mem_toFinset]; exact ⟨hν, Nat.lt_succ_self _⟩⟩

theorem tl_ev {N : Set Nd} {A : ℕ → Finset Nd} (hm : Monotone A) (hA : ∀ ν ∈ N, ∃ n, ν ∈ A n) :
    ∀ {ν : Nd}, tl N ν → ∀ᶠ n in atTop, tl (A n : Set Nd) ν
  | [], _ => Eventually.of_forall fun _ => trivial
  | i :: ν, h => by
    obtain ⟨n, hn⟩ := hA ν h.2
    filter_upwards [tl_ev hm hA h.1, eventually_ge_atTop n] with k h1 h2
    exact ⟨h1, hm h2 hn⟩

theorem Ok.lim (h : T.Ok B) {N : Set Nd} (Φ : HTest) {ω : Om} (hfull : volume (H \ T.rg N ω) = 0)
    {A : ℕ → Finset Nd} (hm : Monotone A) (hAN : ∀ n, (A n : Set Nd) ⊆ N)
    (hA : ∀ ν ∈ N, ∃ n, ν ∈ A n) :
    Tendsto (fun n => ∑' ν, T.term Φ (A n) ω ν) atTop (𝓝 (∑' ν, T.term Φ N ω ν)) := by
  set I := ∫ z in H, wt B Φ z with hI
  have hHm : MeasurableSet H := QuantumZipper.isOpen_H.measurableSet
  have hIN : ∫ z in T.rg N ω, wt B Φ z = I := by
    refine setIntegral_congr_set ?_
    refine (ae_eq_set.2 ⟨?_, hfull⟩)
    rw [sdiff_eq_empty.2 (h.rg_sub N ω)]; exact measure_empty
  have hIA : ∀ n, ∫ z in T.rg (A n) ω, wt B Φ z ≤ I := fun n =>
    setIntegral_mono_set (wt_int B Φ).integrableOn (ae_of_all _ fun z => wt_nonneg h.B_nonneg Φ z)
      (h.rg_sub _ ω).eventuallyLE
  set q : ℕ → Nd → ℝ := fun n ν => if tl (A n : Set Nd) ν ∧ ν ∉ N then T.wn B Φ N ω ν else 0
  have hsN := h.wn_sum Φ N ω
  rw [hIN] at hsN
  have hq0 : ∀ n ν, 0 ≤ q n ν ∧ q n ν ≤ T.wn B Φ N ω ν := fun n ν => by
    simp only [q]; split_ifs
    · exact ⟨h.wn_nonneg Φ N ω ν, le_rfl⟩
    · exact ⟨le_rfl, h.wn_nonneg Φ N ω ν⟩
  have hqs : ∀ n, Summable (q n) := fun n =>
    Summable.of_nonneg_of_le (fun ν => (hq0 n ν).1) (fun ν => (hq0 n ν).2) hsN.summable
  have hqt : Tendsto (fun n => ∑' ν, q n ν) atTop (𝓝 I) := by
    rw [← hsN.tsum_eq]
    refine tendsto_tsum_of_dominated_convergence hsN.summable (fun ν => ?_)
      (Eventually.of_forall fun n ν => by rw [Real.norm_of_nonneg (hq0 n ν).1]; exact (hq0 n ν).2)
    by_cases hν : tl N ν ∧ ν ∉ N
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tl_ev hm hA hν.1] with n hn
      exact (ite_eq_left ⟨hn, hν.2⟩).symm
    · have e1 : T.wn B Φ N ω ν = 0 := by
        unfold wn cl; rw [ite_eq_right fun hh => hν hh.1]; simp
      have e2 : ∀ n, q n ν = 0 := fun n => ite_eq_right fun hh => hν ⟨tl_mono (hAN n) hh.1, hh.2⟩
      simp only [e1, e2]; exact tendsto_const_nhds
  have hsA : ∀ n, HasSum (T.wn B Φ (A n) ω) (∫ z in T.rg (A n) ω, wt B Φ z) := fun n =>
    h.wn_sum Φ _ ω
  have hS1 : ∀ n, Summable (T.term Φ (A n) ω) := fun n =>
    Summable.of_norm_bounded (hsA n).summable (h.term_le Φ _ ω)
  have hS2 : Summable (T.term Φ N ω) := Summable.of_norm_bounded hsN.summable (h.term_le Φ _ ω)
  have hb : ∀ n, ‖(∑' ν, T.term Φ (A n) ω ν) - ∑' ν, T.term Φ N ω ν‖ ≤ 2 * (I - ∑' ν, q n ν) := by
    intro n
    have h1 : ∀ ν, ‖T.term Φ (A n) ω ν - T.term Φ N ω ν‖ ≤
        T.wn B Φ (A n) ω ν + T.wn B Φ N ω ν - 2 * q n ν := fun ν => by
      by_cases hν : tl (A n : Set Nd) ν ∧ ν ∉ N
      · have hν' : ν ∉ (A n : Set Nd) := fun hh => hν.2 (hAN n hh)
        have e0 : tl N ν := tl_mono (hAN n) hν.1
        have e1 : T.term Φ (A n) ω ν = T.term Φ N ω ν := by
          unfold term; rw [ite_eq_left ⟨hν.1, hν'⟩, ite_eq_left ⟨e0, hν.2⟩]
        have e2 : T.wn B Φ (A n) ω ν = T.wn B Φ N ω ν := by
          have : T.bd (A n) ω ν ↔ T.bd N ω ν :=
            ⟨fun hh => ⟨⟨e0, hν.2⟩, hh.2⟩, fun hh => ⟨⟨hν.1, hν'⟩, hh.2⟩⟩
          unfold wn cl; simp only [this]
        have e3 : q n ν = T.wn B Φ N ω ν := ite_eq_left hν
        rw [e1, e2, e3, sub_self, norm_zero]; linarith
      · have e3 : q n ν = 0 := ite_eq_right hν
        rw [e3, mul_zero, sub_zero]
        exact (norm_sub_le _ _).trans (add_le_add (h.term_le Φ _ ω ν) (h.term_le Φ _ ω ν))
    have h2 := ((hsA n).add hsN).sub ((hqs n).hasSum.mul_left 2)
    rw [← (hS1 n).tsum_sub hS2]
    refine (tsum_of_norm_bounded h2 h1).trans ?_
    linarith [hIA n]
  have h0 : Tendsto (fun n => 2 * (I - ∑' ν, q n ν)) atTop (𝓝 0) := by
    have := (hqt.const_sub I).const_mul 2
    simpa using this
  exact tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun n => norm_nonneg _) hb h0)

/-- **The identity of the whole tree.** -/
theorem Ok.lim_id (h : T.Ok B) {N : Set Nd} (hfull : ∀ᵐ ω ∂T.P, volume (H \ T.rg N ω) = 0)
    (Φ : HTest) : ∫ ω, Complex.exp (∑' ν, T.term Φ N ω ν) ∂T.P = Complex.exp (ee id T.x0 Φ) := by
  have hP := h.prob
  obtain ⟨A, hm, hAN, hA⟩ := exists_exh N
  have h1 := tendsto_integral_of_dominated_convergence (μ := T.P)
    (F := fun n ω => Complex.exp (∑' ν, T.term Φ (A n) ω ν))
    (f := fun ω => Complex.exp (∑' ν, T.term Φ N ω ν)) (fun _ => (1 : ℝ))
    (fun n => (Complex.measurable_exp.comp
      (Measurable.tsum fun ν => h.mterm Φ _ ν)).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun ω => norm_exp_le (re_tsum_nonpos fun ν => h.term_re Φ _ ν ω))
    (by filter_upwards [hfull] with ω hω
        exact (Complex.continuous_exp.tendsto _).comp (h.lim Φ hω hm hAN hA))
  refine tendsto_nhds_unique h1 ?_
  simp only [(h.fin_id Φ (A _)).2]
  exact tendsto_const_nhds

end Tr
end CriticalFK.P25
