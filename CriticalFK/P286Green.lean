import CriticalFK.P286Walk

/-! P286, 13: the total mass `E ∫ e^{-ℓ(U u)} du` is positive and finite. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open MoT.POIA (nexp nexp_le_one measurable_nexp nexp_zero nexp_eq_zero)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P286

variable {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D] {P : Measure Ω} {ℓ : D → ℝ≥0∞} {X : Ω → D} {U V : ℝ → Ω → D}

theorem nexp_lt_one {x : ℝ≥0∞} (h : 0 < x) : nexp x < 1 := by
  by_contra hc
  have h1 : nexp x = 1 := le_antisymm (nexp_le_one _) (not_lt.1 hc)
  have h2 := MoT.POIA.one_sub_nexp_le x
  by_cases ht : x = ⊤
  · rw [ht, MoT.POIA.nexp_top] at h1; exact zero_ne_one h1
  · have h3 := MoT.POIA.nexp_ofReal (ENNReal.toReal_nonneg (a := x))
    rw [ENNReal.ofReal_toReal ht, h1] at h3
    have h4 : (0 : ℝ) < x.toReal := ENNReal.toReal_pos h.ne' ht
    have h5 : Real.exp (-x.toReal) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
    have := ENNReal.ofReal_lt_one.2 h5
    rw [← h3] at this
    exact lt_irrefl _ this

theorem Walk.g_mul (w : Walk P ℓ X U V) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∫⁻ ω, nexp (ℓ (U (s + t) ω)) ∂P = (∫⁻ ω, nexp (ℓ (U s ω)) ∂P) * ∫⁻ ω, nexp (ℓ (U t ω)) ∂P := by
  have h := w.incr s s t hs le_rfl ht (fun _ => 1) measurable_const
  simpa using h

theorem Walk.g_zero (w : Walk P ℓ X U V) : ∫⁻ ω, nexp (ℓ (U 0 ω)) ∂P = 1 := by
  have := w.prob
  rw [lintegral_congr_ae (w.zero.mono fun ω h => by rw [h, nexp_zero])]
  simp

theorem Walk.g_nat (w : Walk P ℓ X U V) (n : ℕ) : ∫⁻ ω, nexp (ℓ (U n ω)) ∂P = (∫⁻ ω, nexp (ℓ (U 1 ω)) ∂P) ^ n := by
  induction n with
  | zero => simpa using w.g_zero
  | succ n ih => rw [Nat.cast_succ, w.g_mul n.cast_nonneg zero_le_one, ih, pow_succ]

theorem Walk.g_anti (w : Walk P ℓ X U V) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : ∫⁻ ω, nexp (ℓ (U t ω)) ∂P ≤ ∫⁻ ω, nexp (ℓ (U s ω)) ∂P := by
  have h := w.g_mul hs (sub_nonneg.2 hst)
  rw [add_sub_cancel] at h
  have := w.prob
  rw [h]
  refine mul_le_of_le_one_right' ((lintegral_mono fun ω => nexp_le_one _).trans ?_)
  simp

theorem Walk.green_lt (w : Walk P ℓ X U V) (h : ∀ᵐ ω ∂P, 0 < ℓ (U 1 ω)) : green P ℓ U < ⊤ := by
  have := w.prob
  have hm : Measurable fun ω => nexp (ℓ (U 1 ω)) := measurable_nexp.comp (w.mℓ.comp (w.mU.comp (measurable_const.prodMk measurable_id)))
  have h1 : ∫⁻ ω, nexp (ℓ (U 1 ω)) ∂P < 1 := by
    by_contra hc
    have h2 : (fun ω => nexp (ℓ (U 1 ω))) =ᵐ[P] fun _ => (1 : ℝ≥0∞) := by
      refine ae_eq_of_ae_le_of_lintegral_le (.of_forall fun ω => nexp_le_one _) ?_ measurable_const.aemeasurable (by simpa using not_lt.1 hc)
      exact ne_top_of_le_ne_top (by simp : (∫⁻ _, (1 : ℝ≥0∞) ∂P) ≠ ⊤) (lintegral_mono fun ω => nexp_le_one _)
    obtain ⟨ω, a, b⟩ := (h.and h2).exists
    exact (nexp_lt_one a).ne b
  have hcov : Ioi (0 : ℝ) ⊆ ⋃ n : ℕ, Ioc (n : ℝ) (n + 1) := fun t ht => by
    have h3 : 0 < ⌈t⌉₊ := Nat.ceil_pos.2 ht
    refine mem_iUnion.2 ⟨⌈t⌉₊ - 1, ?_, ?_⟩
    · have := Nat.ceil_lt_add_one (le_of_lt (mem_Ioi.1 ht))
      rw [Nat.cast_sub h3]; push_cast; linarith
    · have := Nat.le_ceil t
      rw [Nat.cast_sub h3]; push_cast; linarith
  unfold green
  calc _ ≤ ∫⁻ t in ⋃ n : ℕ, Ioc (n : ℝ) (n + 1), ∫⁻ ω, nexp (ℓ (U t ω)) ∂P := lintegral_mono_set hcov
    _ ≤ ∑' n : ℕ, ∫⁻ t in Ioc (n : ℝ) (n + 1), ∫⁻ ω, nexp (ℓ (U t ω)) ∂P := lintegral_iUnion_le _ _
    _ ≤ ∑' n : ℕ, (∫⁻ ω, nexp (ℓ (U 1 ω)) ∂P) ^ n := ENNReal.tsum_le_tsum fun n => by
        refine (setLIntegral_mono measurable_const fun t ht => w.g_anti n.cast_nonneg ht.1.le).trans ?_
        rw [setLIntegral_const, Real.volume_Ioc, w.g_nat]; simp
    _ = (1 - ∫⁻ ω, nexp (ℓ (U 1 ω)) ∂P)⁻¹ := ENNReal.tsum_geometric _
    _ < ⊤ := ENNReal.inv_lt_top.2 (tsub_pos_of_lt h1)

theorem Walk.g_pos (w : Walk P ℓ X U V) {t : ℝ} (ht : 0 ≤ t) : 0 < ∫⁻ ω, nexp (ℓ (U t ω)) ∂P := by
  have := w.prob
  have hm : Measurable fun ω => nexp (ℓ (U t ω)) := measurable_nexp.comp (w.mℓ.comp (w.mU.comp (measurable_const.prodMk measurable_id)))
  refine pos_iff_ne_zero.2 fun h => ?_
  obtain ⟨ω, a, b⟩ := ((w.fin t ht).and ((lintegral_eq_zero_iff hm).1 h)).exists
  exact a (nexp_eq_zero.1 b)

theorem Walk.green_pos (w : Walk P ℓ X U V) : 0 < green P ℓ U := by
  have h1 : (∫⁻ ω, nexp (ℓ (U 1 ω)) ∂P) ≤ green P ℓ U := by
    calc _ = ∫⁻ _ in Ioc (0 : ℝ) 1, ∫⁻ ω, nexp (ℓ (U 1 ω)) ∂P := by rw [setLIntegral_const]; simp
      _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ ω, nexp (ℓ (U t ω)) ∂P := setLIntegral_mono' measurableSet_Ioc fun t ht => w.g_anti ht.1.le ht.2
      _ ≤ _ := lintegral_mono_set Ioc_subset_Ioi_self
  exact (w.g_pos zero_le_one).trans_le h1

end CriticalFK.P286
