import CriticalFK.P468TreeWeight

/-! Weighted characters at finite depth in an admissible cutting tree. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P468
open P25 P25.Tr
variable {T : Tr} {B : ℝ} {A : Set Nd} {d : ℕ}

/-- A split set with bounded depth leaves a final region at each fixed point. -/
theorem point_rg (h : T.Ok B) (hA : ∀ ν ∈ A, ν.length ≤ d) {z : ℂ} (hz : z ∈ H) :
    ∀ᵐ ω ∂T.P, z ∈ T.rg A ω := by
  filter_upwards [h.ae_on hz] with ω hω
  obtain ⟨ν, hν, hx⟩ := hω (d + 1)
  obtain ⟨κ, hκ, hzκ⟩ : ∃ κ, T.bd A ω κ ∧ z ∈ V (T.ch κ ω) := by
    rcases Typed.first h (A := A) hx with ht | he
    · exact ⟨ν, ⟨⟨ht, fun hm => by have := hA ν hm; omega⟩, hx.1⟩, hx.2⟩
    · exact he
  exact mem_iUnion.2 ⟨κ, mem_iUnion.2 ⟨hκ, hzκ⟩⟩

/-- Every bounded-depth stopping of the tree covers almost all the domain. -/
theorem bounded_full (h : T.Ok B) (hA : ∀ ν ∈ A, ν.length ≤ d) :
    ∀ᵐ ω ∂T.P, volume (H \ T.rg A ω) = 0 := by
  have hP := h.prob
  have hm : MeasurableSet {q : Om × ℂ | q.2 ∈ H → q.2 ∈ T.rg (A) q.1} := by
    have e : {q : Om × ℂ | q.2 ∈ H → q.2 ∈ T.rg (A) q.1} =
        (Prod.snd ⁻¹' H)ᶜ ∪ {q : Om × ℂ | q.2 ∈ T.rg (A) q.1} := by
      ext q; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, imp_iff_not_or]
    rw [e]
    exact (measurable_snd QuantumZipper.isOpen_H.measurableSet).compl.union (h.meas_rg _)
  have h1 : ∀ᵐ z : ℂ, ∀ᵐ ω ∂T.P, z ∈ H → z ∈ T.rg (A) ω := ae_of_all _ fun z => by
    by_cases hz : z ∈ H
    · filter_upwards [point_rg h hA hz] with ω hω _ using hω
    · exact ae_of_all _ fun ω hz' => absurd hz' hz
  have h2 := (Measure.ae_ae_comm (μ := T.P) (ν := (volume : Measure ℂ))
    (p := fun ω z => z ∈ H → z ∈ T.rg (A) ω) hm).2 h1
  filter_upwards [h2] with ω hω
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hω] with z hz hz' using hz'.2 (hz hz'.1)

theorem weighted_tendsto (h : T.Ok B) (Φ : HTest) {g : Om → ℂ}
    (hg : Measurable g) (hg1 : ∀ ω, ‖g ω‖ ≤ 1)
    (hfull : ∀ᵐ ω ∂T.P, volume (H \ T.rg A ω) = 0)
    {C : ℕ → Finset Nd} (hm : Monotone C) (hCA : ∀ n, (C n : Set Nd) ⊆ A)
    (hC : ∀ ν ∈ A, ∃ n, ν ∈ C n) :
    Tendsto (fun n => ∫ ω, g ω * Complex.exp (∑' ν, T.term Φ (C n) ω ν) ∂T.P)
      atTop (𝓝 (∫ ω, g ω * Complex.exp (∑' ν, T.term Φ A ω ν) ∂T.P)) := by
  have hP := h.prob
  exact tendsto_integral_of_dominated_convergence (μ := T.P)
    (F := fun n ω => g ω * Complex.exp (∑' ν, T.term Φ (C n) ω ν))
    (f := fun ω => g ω * Complex.exp (∑' ν, T.term Φ A ω ν)) (fun _ => (1 : ℝ))
    (fun n => (hg.mul (Complex.measurable_exp.comp
      (Measurable.tsum fun ν => h.mterm Φ _ ν))).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun ω => by
      rw [norm_mul]
      exact mul_le_one₀ (hg1 _) (norm_nonneg _)
        (norm_exp_le (re_tsum_nonpos fun ν => h.term_re Φ _ ν ω)))
    (by filter_upwards [hfull] with ω hω
        exact ((Complex.continuous_exp.tendsto _).comp (h.lim Φ hω hm hCA hC)).const_mul _)

/-- Integrating out every cut after depth `d` preserves all bounded tests of
the earlier curves, jointly with the characteristic functional of the field. -/
theorem limit_weight (h : T.Ok B) (Φ : HTest) {g : Om → ℂ}
    (hg : Measurable g) (hg1 : ∀ ω, ‖g ω‖ ≤ 1)
    (hgu : ∀ μ : Nd, d < μ.length → ∀ ω c, g (Function.update ω μ c) = g ω)
    (hfull : ∀ᵐ ω ∂T.P, volume (H \ T.rg A ω) = 0) :
    ∫ ω, g ω * Complex.exp (∑' ν, T.term Φ A ω ν) ∂T.P =
      ∫ ω, g ω * Complex.exp (∑' ν, T.term Φ (A ∩ {ν | ν.length ≤ d}) ω ν) ∂T.P := by
  obtain ⟨C, hm, hCA, hC⟩ := exists_exh A
  have h1 := weighted_tendsto h Φ hg hg1 hfull hm hCA hC
  let D : ℕ → Finset Nd := fun n => (C n).filter fun ν => ν.length ≤ d
  have hDm : Monotone D := fun m n hmn => Finset.filter_subset_filter _ (hm hmn)
  have hDA : ∀ n, (D n : Set Nd) ⊆ A ∩ {ν | ν.length ≤ d} := by
    intro n ν hν
    obtain ⟨hn, hd⟩ := Finset.mem_filter.1 hν
    exact ⟨hCA n hn, hd⟩
  have hD : ∀ ν ∈ A ∩ {ν | ν.length ≤ d}, ∃ n, ν ∈ D n := by
    intro ν hν
    obtain ⟨n, hn⟩ := hC ν hν.1
    exact ⟨n, Finset.mem_filter.2 ⟨hn, hν.2⟩⟩
  have h2 := weighted_tendsto h Φ hg hg1 (bounded_full h (fun _ hν => hν.2)) hDm hDA hD
  have he : (fun n => ∫ ω, g ω * Complex.exp (∑' ν, T.term Φ (C n) ω ν) ∂T.P) =
      (fun n => ∫ ω, g ω * Complex.exp (∑' ν, T.term Φ (D n) ω ν) ∂T.P) := by
    funext n
    exact finite_weight Φ hg hg1 h d hgu (C n)
  rw [he] at h1
  exact tendsto_nhds_unique h1 h2

end CriticalFK.P468

#print axioms CriticalFK.P468.bounded_full
#print axioms CriticalFK.P468.limit_weight
