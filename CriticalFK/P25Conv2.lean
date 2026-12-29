import CriticalFK.P25Conv

/-! P25, existence: the martingale of the values at a point, and its limit. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P25
namespace Tr
variable {T : Tr} {B : ℝ}

theorem Ok.int_Un (h : T.Ok B) (z : ℂ) (n : ℕ) : Integrable (T.Un z n) T.P := by
  have := h.prob
  exact Integrable.of_bound (h.mUn z n).aestronglyMeasurable B
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact h.Un_le z n ω)

theorem Ok.sum_on (h : T.Ok B) (z : ℂ) (n : ℕ) :
    Summable fun ν : Nd => T.P.real {ω | ν.length = n ∧ T.on z ν ω} := by
  have hP := h.prob
  have hm : ∀ ν : Nd, MeasurableSet {ω | ν.length = n ∧ T.on z ν ω} := fun ν =>
    (MeasurableSet.const _).inter (h.mon z ν)
  have hd : Pairwise fun ν ν' : Nd => Disjoint {ω | ν.length = n ∧ T.on z ν ω}
      {ω | ν'.length = n ∧ T.on z ν' ω} := fun ν ν' hne =>
    disjoint_left.2 fun ω h1 h2 => hne (h.same_gen (h1.1.trans h2.1.symm) h1.2.1 h2.2.1 h1.2.2 h2.2.2)
  refine ENNReal.summable_toReal ?_
  rw [← measure_iUnion hd hm]
  exact measure_ne_top _ _

theorem Ok.mart (h : T.Ok B) (z : ℂ) : Martingale (T.Un z) Fl T.P := by
  have hP := h.prob
  refine martingale_of_setIntegral_eq_succ (fun n => ?_) (h.int_Un z) fun n s hs => ?_
  · have e : T.Un z n = T.Un z n ∘ rs n := by
      funext ω
      show T.Un z n ω = T.Un z n (rs n ω)
      unfold Un
      refine tsum_congr fun ν => ?_
      split_ifs with hl
      · exact (va_rs z hl.le ω).symm
      · rfl
    have h1 : Measurable[MeasurableSpace.comap (rs n) inferInstance] (T.Un z n) := by
      rw [e]; exact (h.mUn z n).comp (comap_measurable (rs n))
    exact h1.stronglyMeasurable
  · obtain ⟨t, ht, rfl⟩ := hs
    have hsm : MeasurableSet (rs n ⁻¹' t) := measurable_rs n ht
    rw [eq_comm, ← sub_eq_zero, ← integral_sub (h.int_Un z (n + 1)).integrableOn
      (h.int_Un z n).integrableOn]
    simp only [h.Un_succ]
    have hF : ∀ ν : Nd, Integrable (fun ω => if ν.length = n then T.dv z ν ω else 0) T.P := fun ν => by
      split_ifs
      · exact Integrable.of_bound (h.mdv z ν).aestronglyMeasurable (2 * B)
          (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact h.dv_le z ν ω)
      · exact integrable_zero _ _ _
    have hsum : Summable fun ν : Nd =>
        ∫ ω in rs n ⁻¹' t, ‖if ν.length = n then T.dv z ν ω else 0‖ ∂T.P := by
      refine Summable.of_nonneg_of_le (fun ν => integral_nonneg fun ω => norm_nonneg _) (fun ν => ?_)
        ((h.sum_on z n).mul_left (2 * B))
      have hm : MeasurableSet {ω | ν.length = n ∧ T.on z ν ω} :=
        (MeasurableSet.const _).inter (h.mon z ν)
      have h2 : ∀ ω, ‖if ν.length = n then T.dv z ν ω else 0‖ ≤
          {ω | ν.length = n ∧ T.on z ν ω}.indicator (fun _ => 2 * B) ω := fun ω => by
        by_cases hω : ν.length = n ∧ T.on z ν ω
        · rw [indicator_of_mem (show ω ∈ {ω | ν.length = n ∧ T.on z ν ω} from hω), ite_eq_left hω.1,
            Real.norm_eq_abs]
          exact h.dv_le z ν ω
        · rw [indicator_of_notMem (show ω ∉ {ω | ν.length = n ∧ T.on z ν ω} from hω)]
          split_ifs with hl
          · rw [h.dv_zero fun ho => hω ⟨hl, ho⟩, norm_zero]
          · rw [norm_zero]
      calc _ ≤ ∫ ω, ‖if ν.length = n then T.dv z ν ω else 0‖ ∂T.P :=
            setIntegral_le_integral (hF ν).norm (ae_of_all _ fun ω => norm_nonneg _)
        _ ≤ ∫ ω, {ω | ν.length = n ∧ T.on z ν ω}.indicator (fun _ => 2 * B) ω ∂T.P :=
            integral_mono (hF ν).norm ((integrable_const _).indicator hm) h2
        _ = _ := by rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_comm]
    rw [← integral_tsum_of_summable_integral_norm (fun ν => (hF ν).integrableOn) hsum]
    refine (tsum_congr fun ν => ?_).trans tsum_zero
    split_ifs with hl
    · refine h.dv_mean z ν hsm fun ω c => ?_
      have : rs n (Function.update ω ν c) = rs n ω := by
        funext κ
        unfold rs
        split_ifs with hκ
        · exact Function.update_of_ne (fun e => by rw [e, hl] at hκ; exact lt_irrefl _ hκ) _ _
        · rfl
      show rs n (Function.update ω ν c) ∈ t ↔ rs n ω ∈ t
      rw [this]
    · simp

/-- **The values at a point converge.** -/
theorem Ok.conv (h : T.Ok B) (z : ℂ) :
    ∀ᵐ ω ∂T.P, ∃ u, Tendsto (fun n => T.Un z n ω) atTop (𝓝 u) := by
  have hP := h.prob
  refine (h.mart z).submartingale.exists_ae_tendsto_of_bdd (R := B.toNNReal) fun n => ?_
  refine (eLpNorm_le_of_ae_bound (C := B) (ae_of_all _ fun ω => ?_)).trans ?_
  · rw [Real.norm_eq_abs]; exact h.Un_le z n ω
  · simp [ENNReal.ofReal]

end Tr
end CriticalFK.P25
