import CriticalFK.P468TreePrefix

/-! Conditional characters after any fixed number of splitting levels. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P468
open P25 P25.Tr
variable {T : Tr} {B : ℝ} (Φ : HTest) {g : Om → ℂ}
variable (hg : Measurable g) (hg1 : ∀ ω, ‖g ω‖ ≤ 1)
include hg hg1

/-- One splitting step has mean zero, also with the weight. -/
theorem step_weight (h : T.Ok B) {A : Finset Nd} {μ : Nd} (hgu : ∀ ω c, g (Function.update ω μ c) = g ω) (hμ : μ ∉ A)
    (ht : tl (A : Set Nd) μ) :
    ∫ ω, g ω * (Complex.exp (∑' ν, Function.update (T.term Φ A ω) μ 0 ν) *
      (Complex.exp (∑' i : Ix, T.E Φ (i :: μ) ω) - Complex.exp (T.E Φ μ ω))) ∂T.P = 0 := by
  have hP := h.prob
  have hm0 : Measurable fun ω : Om => g ω := hg
  have hm1 : Measurable fun ω => ∑' ν, Function.update (T.term Φ A ω) μ 0 ν := by
    refine Measurable.tsum fun ν => ?_
    by_cases hν : ν = μ
    · subst hν; simp only [Function.update_self]; exact measurable_const
    · simp only [Function.update_of_ne hν]; exact h.mterm Φ A ν
  have hm2 : Measurable fun ω => ∑' i : Ix, T.E Φ (i :: μ) ω := Measurable.tsum fun i => h.mE Φ _
  refine h.resample μ (Integrable.of_bound (C := 2) (hm0.mul ((Complex.measurable_exp.comp hm1).mul
    ((Complex.measurable_exp.comp hm2).sub (Complex.measurable_exp.comp (h.mE Φ μ))))
      ).aestronglyMeasurable (ae_of_all _ fun ω => ?_)) fun ω => ?_
  · rw [norm_mul, norm_mul]
    have h1 := norm_exp_le (update_re Φ h (A : Set Nd) μ ω)
    have h2 := norm_exp_le (re_tsum_nonpos fun i : Ix => h.E_re Φ (i :: μ) ω)
    have h3 := norm_exp_le (h.E_re Φ μ ω)
    calc _ ≤ 1 * (1 * (1 + 1)) := mul_le_mul (hg1 _) (mul_le_mul h1
          ((norm_sub_le _ _).trans (add_le_add h2 h3)) (norm_nonneg _) zero_le_one)
          (by positivity) zero_le_one
      _ = 2 := by norm_num
  · have e0 : ∀ c, g (Function.update ω μ c) = g ω := hgu ω
    have e1 : ∀ c, (∑' ν, Function.update (T.term Φ A (Function.update ω μ c)) μ 0 ν) =
        ∑' ν, Function.update (T.term Φ A ω) μ 0 ν := fun c => tsum_congr fun ν => by
      by_cases hν : ν = μ
      · subst hν; simp only [Function.update_self]
      · simp only [Function.update_of_ne hν]
        unfold term
        by_cases hc : tl (A : Set Nd) ν ∧ ν ∉ (A : Set Nd)
        · rw [ite_eq_left hc, ite_eq_left hc]
          obtain ⟨h1, h2⟩ := upd (T := T) (A := (A : Set Nd)) (μ := μ) (by exact_mod_cast hμ) ω c hc.1
          unfold E; rw [h1]; simp only [h2]
        · rw [ite_eq_right hc, ite_eq_right hc]
    have e2 := fun c => upd (T := T) (A := (A : Set Nd)) (μ := μ) (by exact_mod_cast hμ) ω c ht
    have e3 : ∀ c, T.E Φ μ (Function.update ω μ c) = T.E Φ μ ω := fun c => by
      unfold E; rw [(e2 c).1]; simp only [(e2 c).2]
    simp only [e0, e1, e3]
    rw [integral_const_mul, integral_const_mul]
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
    by_cases hex : ω ∈ T.ex μ
    · have e4 : ∀ c, (∑' i : Ix, T.E Φ (i :: μ) (Function.update ω μ c)) =
          ∑' i, if c ∈ (T.S μ).ok i then ee (T.ch μ ω ∘ (T.S μ).kid i c) ((T.S μ).lr i) Φ else 0 :=
        fun c => tsum_congr fun i => by
          rw [kids Φ μ _ ((e2 c).2.2 hex), (e2 c).1, Function.update_self]
      simp only [e4]
      have hid := split_id (h μ) (h.gd μ ω) Φ
      have hint : Integrable (fun c => Complex.exp (∑' i, if c ∈ (T.S μ).ok i then
          ee (T.ch μ ω ∘ (T.S μ).kid i c) ((T.S μ).lr i) Φ else 0)) (T.S μ).law := by
        by_contra hn
        rw [integral_undef hn] at hid
        exact Complex.exp_ne_zero _ hid.symm
      have := (h μ).prob
      rw [integral_sub hint (integrable_const _), hid, integral_const, probReal_univ, one_smul]
      unfold E
      rw [ite_eq_left hex, sub_self]
    · have e4 : ∀ c, (∑' i : Ix, T.E Φ (i :: μ) (Function.update ω μ c)) = 0 := fun c => by
        rw [← tsum_zero (α := ℂ) (β := Ix)]
        exact tsum_congr fun i => kids_zero Φ μ _ (fun hh => hex ((e2 c).2.1 hh)) i
      have e5 : T.E Φ μ ω = 0 := ite_eq_right hex
      simp only [e4, e5, sub_self, integral_zero]


/-- A bounded function of the first `d + 1` levels can be retained when the
later splittings are integrated out. -/
theorem finite_weight (h : T.Ok B) (d : ℕ)
    (hgu : ∀ μ : Nd, d < μ.length → ∀ ω c, g (Function.update ω μ c) = g ω)
    (A : Finset Nd) :
    ∫ ω, g ω * Complex.exp (∑' ν, T.term Φ A ω ν) ∂T.P =
      ∫ ω, g ω * Complex.exp (∑' ν, T.term Φ (A.filter fun ν => ν.length ≤ d) ω ν) ∂T.P := by
  have hP := h.prob
  have hm0 : Measurable g := hg
  refine Finset.induction_on_max_value (f := (List.length : Nd → ℕ)) A (by simp) ?_
  clear A
  intro μ A hμ hlen ih
  by_cases hμ0 : μ.length ≤ d
  · have he : (insert μ A).filter (fun ν => ν.length ≤ d) = insert μ A := by
      apply Finset.filter_eq_self.2
      intro ν hν
      rcases Finset.mem_insert.1 hν with rfl | hν
      · exact hμ0
      · exact (hlen ν hν).trans hμ0
    rw [he]
  · have he : (insert μ A).filter (fun ν => ν.length ≤ d) = A.filter (fun ν => ν.length ≤ d) := by
      ext ν
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hn, hd⟩
        · exact (hμ0 hd).elim
        · exact ⟨hn, hd⟩
      · exact fun hn => ⟨Or.inr hn.1, hn.2⟩
    rw [he, ← ih, Finset.coe_insert]
    by_cases ht : tl (A : Set Nd) μ
    · have hinj : Function.Injective fun i : Ix => i :: μ := fun i j e => (List.cons.inj e).1
      have hsum : ∀ᵐ ω ∂T.P, HasSum (T.term Φ (insert μ (A : Set Nd)) ω)
          ((∑' ν, Function.update (T.term Φ A ω) μ 0 ν) + ∑' i : Ix, T.E Φ (i :: μ) ω) ∧
          ∑' ν, T.term Φ A ω ν = (∑' ν, Function.update (T.term Φ A ω) μ 0 ν) + T.E Φ μ ω := by
        filter_upwards [(h.fin_id Φ A).1, h.ae_val] with ω hs hv
        have h3 := hs.hasSum.update μ 0
        have h4 := (hasSum_extend_zero (a := ∑' i : Ix, T.E Φ (i :: μ) ω) hinj).2
          (h.kid_summable Φ μ (hv μ)).hasSum
        refine ⟨?_, ?_⟩
        · rw [term_insert Φ hμ hlen ht ω]; exact h3.summable.hasSum.add h4
        · rw [h3.tsum_eq]
          have : T.term Φ A ω μ = T.E Φ μ ω := ite_eq_left ⟨ht, by exact_mod_cast hμ⟩
          rw [this]; ring
      have hbd : ∀ A' : Set Nd, Integrable (fun ω => g ω * Complex.exp (∑' ν, T.term Φ A' ω ν)) T.P :=
        fun A' => Integrable.of_bound (C := 1) (hm0.mul (Complex.measurable_exp.comp
          (Measurable.tsum fun ν => h.mterm Φ A' ν))).aestronglyMeasurable
          (ae_of_all _ fun ω => by
            rw [norm_mul]
            exact mul_le_one₀ (hg1 _) (norm_nonneg _) (norm_exp_le (re_tsum_nonpos fun ν => h.term_re Φ A' ν ω)))
      rw [← sub_eq_zero, ← integral_sub (hbd _) (hbd _), ← step_weight Φ hg hg1 h (hgu μ (by omega)) hμ ht]
      refine integral_congr_ae ?_
      filter_upwards [hsum] with ω hω
      simp only [hω.1.tsum_eq, hω.2, Complex.exp_add]; ring
    · simp only [term_same Φ hlen ht]


end CriticalFK.P468

#print axioms CriticalFK.P468.step_weight

#print axioms CriticalFK.P468.finite_weight
