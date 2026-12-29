import CriticalFK.P25TreeLim2
import CriticalFK.P25MeanPt

/-! P25, Jordan cells: the identity of the tree with a bounded weight which reads the first curve only. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P25
namespace Tr
variable {T : Tr} {B : ℝ} (Φ : HTest) {g : Curve → ℂ} (hg : Measurable g) (hg1 : ∀ c, ‖g c‖ ≤ 1)
include hg hg1

/-- One splitting step has mean zero, also with the weight. -/
theorem Ok.step_wt (h : T.Ok B) {A : Finset Nd} {μ : Nd} (hμ0 : μ ≠ []) (hμ : μ ∉ A)
    (ht : tl (A : Set Nd) μ) :
    ∫ ω, g (ω []) * (Complex.exp (∑' ν, Function.update (T.term Φ A ω) μ 0 ν) *
      (Complex.exp (∑' i : Ix, T.E Φ (i :: μ) ω) - Complex.exp (T.E Φ μ ω))) ∂T.P = 0 := by
  have hP := h.prob
  have hm0 : Measurable fun ω : Om => g (ω []) := hg.comp (measurable_pi_apply _)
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
  · have e0 : ∀ c, Function.update ω μ c [] = ω [] := fun c => Function.update_of_ne hμ0.symm _ _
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

/-- The weighted identity after splitting finitely many nodes, among them the root. -/
theorem Ok.fin_wt (h : T.Ok B) (A : Finset Nd) : [] ∈ A →
    ∫ ω, g (ω []) * Complex.exp (∑' ν, T.term Φ A ω ν) ∂T.P =
      ∫ ω, g (ω []) * Complex.exp (∑' ν, T.term Φ ({[]} : Finset Nd) ω ν) ∂T.P := by
  have hP := h.prob
  have hm0 : Measurable fun ω : Om => g (ω []) := hg.comp (measurable_pi_apply _)
  refine Finset.induction_on_max_value (f := (List.length : Nd → ℕ)) A (fun h => by simp at h) ?_
  clear A
  intro μ A hμ hlen ih hmem
  by_cases hμ0 : μ = []
  · subst hμ0
    have hA : A = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun κ hκ => hμ ?_
      have h1 := hlen κ hκ
      have h2 : κ = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 h1)
      rwa [h2] at hκ
    rw [hA]; rfl
  · have h0 : [] ∈ A := by
      rcases Finset.mem_insert.1 hmem with h1 | h1
      · exact absurd h1.symm hμ0
      · exact h1
    rw [← ih h0, Finset.coe_insert]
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
      have hbd : ∀ A' : Set Nd, Integrable (fun ω => g (ω []) * Complex.exp (∑' ν, T.term Φ A' ω ν)) T.P :=
        fun A' => Integrable.of_bound (C := 1) (hm0.mul (Complex.measurable_exp.comp
          (Measurable.tsum fun ν => h.mterm Φ A' ν))).aestronglyMeasurable
          (ae_of_all _ fun ω => by
            rw [norm_mul]
            exact mul_le_one₀ (hg1 _) (norm_nonneg _) (norm_exp_le (re_tsum_nonpos fun ν => h.term_re Φ A' ν ω)))
      rw [← sub_eq_zero, ← integral_sub (hbd _) (hbd _), ← h.step_wt Φ hg hg1 hμ0 hμ ht]
      refine integral_congr_ae ?_
      filter_upwards [hsum] with ω hω
      simp only [hω.1.tsum_eq, hω.2, Complex.exp_add]; ring
    · simp only [term_same Φ hlen ht]

/-- **The identity of the whole tree with a weight.** -/
theorem Ok.lim_wt (h : T.Ok B) {N : Set Nd} (hN : [] ∈ N) (hfull : ∀ᵐ ω ∂T.P, volume (H \ T.rg N ω) = 0) :
    ∫ ω, g (ω []) * Complex.exp (∑' ν, T.term Φ N ω ν) ∂T.P =
      ∫ c, g c * gc ((T.S []).reg c) ((T.S []).M c) Φ ∂(T.S []).law := by
  have hP := h.prob
  have hm0 : Measurable fun ω : Om => g (ω []) := hg.comp (measurable_pi_apply _)
  obtain ⟨A, hm, hAN, hA⟩ := exists_exh N
  have h1 := tendsto_integral_of_dominated_convergence (μ := T.P)
    (F := fun n ω => g (ω []) * Complex.exp (∑' ν, T.term Φ (A n) ω ν))
    (f := fun ω => g (ω []) * Complex.exp (∑' ν, T.term Φ N ω ν)) (fun _ => (1 : ℝ))
    (fun n => (hm0.mul (Complex.measurable_exp.comp
      (Measurable.tsum fun ν => h.mterm Φ _ ν))).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun ω => by
      rw [norm_mul]
      exact mul_le_one₀ (hg1 _) (norm_nonneg _) (norm_exp_le (re_tsum_nonpos fun ν => h.term_re Φ _ ν ω)))
    (by filter_upwards [hfull] with ω hω
        exact ((Complex.continuous_exp.tendsto _).comp (h.lim Φ hω hm hAN hA)).const_mul _)
  obtain ⟨n₀, hn₀⟩ := hA [] hN
  have h2 : Tendsto (fun n => ∫ ω, g (ω []) * Complex.exp (∑' ν, T.term Φ (A n) ω ν) ∂T.P) atTop
      (𝓝 (∫ ω, g (ω []) * Complex.exp (∑' ν, T.term Φ ({[]} : Finset Nd) ω ν) ∂T.P)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n₀] with n hn
    exact (h.fin_wt Φ hg hg1 (A n) (hm hn hn₀)).symm
  rw [tendsto_nhds_unique h1 h2]
  have hpr := fun ν => (h ν).prob
  have h3 : (∫ c, g c * gc ((T.S []).reg c) ((T.S []).M c) Φ ∂(T.S []).law) =
      ∫ ω : Om, g (ω []) * gc ((T.S []).reg (ω [])) ((T.S []).M (ω [])) Φ ∂T.P := by
    have hmp := measurePreserving_eval_infinitePi (fun ν => (T.S ν).law) []
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable]
    · rfl
    · rw [hmp.map_eq]
      exact hg.aestronglyMeasurable.mul ((h []).id Φ).1
  rw [h3]
  refine integral_congr_ae ?_
  filter_upwards [h.ae_val] with ω hω
  congr 1
  obtain ⟨t, ht, he⟩ := split_sum (h []) (gd_id) (hω []) Φ
  have hinj : Function.Injective fun i : Ix => i :: ([] : Nd) := fun i j e => (List.cons.inj e).1
  have e1 : T.term Φ (({[]} : Finset Nd) : Set Nd) ω =
      Function.extend (fun i : Ix => i :: ([] : Nd)) (fun i => T.E Φ (i :: []) ω) 0 := by
    have hA0 : ∀ κ ∈ (∅ : Finset Nd), κ.length ≤ ([] : Nd).length := fun κ hκ => by simp at hκ
    have h5 := term_insert (T := T) Φ (A := ∅) (μ := []) (by simp) hA0 trivial ω
    rw [show (({[]} : Finset Nd) : Set Nd) = insert [] ((∅ : Finset Nd) : Set Nd) by simp, h5]
    have h6 : Function.update (T.term Φ ((∅ : Finset Nd) : Set Nd) ω) [] 0 = 0 := by
      funext ν
      rcases ν with _ | ⟨i, ν⟩
      · simp
      · rw [Function.update_of_ne (by simp)]
        exact ite_eq_right fun hh => by simpa using hh.1.2
    rw [h6, zero_add]
  have e2 : HasSum (fun i : Ix => T.E Φ (i :: []) ω) t := by
    refine ht.congr_fun fun i => ?_
    rw [kids Φ [] ω (mem_univ _) i]; rfl
  rw [e1, ((hasSum_extend_zero hinj).2 e2).tsum_eq, he]
  have e3 : localCoord id '' (T.S []).reg (ω []) = (T.S []).reg (ω []) := image_id' _
  rw [e3]
  unfold gc
  congr 4
  refine setIntegral_congr_fun (reg_open (h []) _).measurableSet fun z hz => ?_
  have hz' : z ∈ H := reg_sub (h []) _ hz
  show (T.S []).M (ω []) (iv id z) * Φ z = _
  rw [show iv id z = z from gd_id.iv_coord hz']

end Tr
end CriticalFK.P25
