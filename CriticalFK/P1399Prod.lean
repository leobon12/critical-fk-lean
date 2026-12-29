import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.Basic

/-! P1399: integration of products which read disjoint coordinates of a finite product
of probability laws on countable spaces. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical BigOperators
namespace CriticalFK.P1399

/-- `f` reads only the coordinates in `A`. -/
def On {ι X Y : Type*} (A : Finset ι) (f : (ι → X) → Y) : Prop :=
  ∀ x y : ι → X, (∀ i ∈ A, x i = y i) → f x = f y

section
variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]
  (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)]

omit [DiscreteMeasurableSpace X] [Countable X] in
theorem coord_indep : iIndepFun (fun (i : ι) (x : ι → X) => x i) (Measure.pi μ) :=
  iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id

omit [DiscreteMeasurableSpace X] [Countable X] in
/-- Reading a product law along an injection gives a product law. -/
theorem map_comp {κ : Type*} [Fintype κ] (e : κ → ι) (he : Function.Injective e) :
    (Measure.pi μ).map (fun x k => x (e k)) = Measure.pi fun k => μ (e k) := by
  have h := (coord_indep μ).precomp he
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map (fun k => (measurable_pi_apply (e k)).aemeasurable)).1 h
  rw [h2]
  congr 1
  funext k
  exact (measurePreserving_eval μ (e k)).map_eq

theorem prod_dep {I : Type*} (J : Finset I) (B : I → Finset ι)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (B i) (B j)) (G : I → (ι → X) → ℝ≥0∞)
    (hG : ∀ i ∈ J, On (B i) (G i)) :
    ∫⁻ x, ∏ i ∈ J, G i x ∂Measure.pi μ = ∏ i ∈ J, ∫⁻ x, G i x ∂Measure.pi μ := by
  have hne : Nonempty (ι → X) := nonempty_of_isProbabilityMeasure (Measure.pi μ)
  obtain ⟨x0⟩ := hne
  induction J using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    have ih' := ih (fun i hi j hj => hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
      (fun i hi => hG i (Finset.mem_insert_of_mem hi))
    simp only [Finset.prod_insert ha]
    rw [← ih']
    let D := J.biUnion B
    have hdis : Disjoint (B a) D := by
      rw [Finset.disjoint_biUnion_right]
      exact fun b hb => hd a (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem hb)
        fun h => ha (h ▸ hb)
    let ext : (A : Finset ι) → (A → X) → ι → X := fun A y i => if h : i ∈ A then y ⟨i, h⟩ else x0 i
    let F1 : (B a → X) → ℝ≥0∞ := fun y => G a (ext (B a) y)
    let F2 : (D → X) → ℝ≥0∞ := fun y => ∏ i ∈ J, G i (ext D y)
    have h1 : G a = F1 ∘ fun x (i : B a) => x i := by
      funext x
      exact hG a (Finset.mem_insert_self _ _) _ _ fun i hi => by simp [ext, hi]
    have h2 : (fun x => ∏ i ∈ J, G i x) = F2 ∘ fun x (i : D) => x i := by
      funext x
      refine Finset.prod_congr rfl fun j hj => hG j (Finset.mem_insert_of_mem hj) _ _ fun i hi => ?_
      have : i ∈ D := Finset.mem_biUnion.2 ⟨j, hj, hi⟩
      simp [ext, this]
    have hi := ((coord_indep μ).indepFun_finset (B a) D hdis fun i => measurable_pi_apply i).comp
      (φ := F1) (ψ := F2) (measurable_of_countable _) (measurable_of_countable _)
    rw [← h1, ← h2] at hi
    exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (measurable_of_countable _)
      (measurable_of_countable _) hi

/-- First integrate the coordinates which carry the queried cells, then the blocks. -/
theorem seam_block {I S : Type*} [MeasurableSpace S] (J : Finset I) (B : I → Finset ι) (u : I → ι)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (B i) (B j)) (hu : ∀ i ∈ J, ∀ j ∈ J, u i ∉ B j)
    (chunk : I → X → S) (γ : I → Measure S) (g : I → (ι → X) → S → ℝ≥0∞)
    (hg : ∀ i ∈ J, ∀ s, On (B i) fun x => g i x s) {C : ℝ≥0∞} (hC : 1 ≤ C)
    (hring : ∀ w ∈ J.image u, ∀ h : I → S → ℝ≥0∞,
      ∫⁻ y, ∏ i ∈ J.filter (fun i => u i = w), h i (chunk i y) ∂μ w ≤
        C * ∏ i ∈ J.filter (fun i => u i = w), ∫⁻ s, h i s ∂γ i) :
    ∫⁻ x, ∏ i ∈ J, g i x (chunk i (x (u i))) ∂Measure.pi μ ≤
      C ^ J.card * ∏ i ∈ J, ∫⁻ x, ∫⁻ s, g i x s ∂γ i ∂Measure.pi μ := by
  set U := J.image u with hU
  set F : (ι → X) → ℝ≥0∞ := fun x => ∏ i ∈ J, g i x (chunk i (x (u i)))
  set G : I → (ι → X) → ℝ≥0∞ := fun i x => ∫⁻ s, g i x s ∂γ i
  have hpt : ∀ x, (∫⋯∫⁻_U, F ∂μ) x ≤ C ^ J.card * ∏ i ∈ J, G i x := by
    intro x
    have h1 : ∀ y : U → X, F (Function.updateFinset x U y) =
        ∏ w : U, ∏ i ∈ J.filter (fun i => u i = w), g i x (chunk i (y w)) := by
      intro y
      have h2 : ∀ i ∈ J, g i (Function.updateFinset x U y) (chunk i (Function.updateFinset x U y (u i)))
          = g i x (chunk i (Function.updateFinset x U y (u i))) := fun i hi =>
        hg i hi _ _ _ fun k hk => by
          have : k ∉ U := fun hkU => by
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hkU
            exact hu j hj i hi hk
          simp [Function.updateFinset, this]
      change ∏ i ∈ J, _ = _
      rw [Finset.prod_congr rfl h2, ← Finset.prod_fiberwise_of_maps_to
        (fun i hi => Finset.mem_image_of_mem u hi : ∀ i ∈ J, u i ∈ U), ← Finset.prod_coe_sort U]
      refine Finset.prod_congr rfl fun w _ => Finset.prod_congr rfl fun i hi => ?_
      obtain ⟨-, hiw⟩ := Finset.mem_filter.1 hi
      rw [hiw]
      simp [Function.updateFinset]
    have h3 : ∀ w : U, On ({w} : Finset U) fun y : U → X =>
        ∏ i ∈ J.filter (fun i => u i = w), g i x (chunk i (y w)) := fun w y y' h => by
      simp only [h w (Finset.mem_singleton_self w)]
    calc (∫⋯∫⁻_U, F ∂μ) x
        = ∫⁻ y : U → X, ∏ w : U, ∏ i ∈ J.filter (fun i => u i = w), g i x (chunk i (y w))
            ∂Measure.pi fun w : U => μ w := lintegral_congr h1
      _ = ∏ w : U, ∫⁻ y : U → X, ∏ i ∈ J.filter (fun i => u i = w), g i x (chunk i (y w))
            ∂Measure.pi fun w : U => μ w :=
          prod_dep (fun w : U => μ w) Finset.univ (fun w => {w})
            (fun a _ b _ h => Finset.disjoint_singleton.2 h) _ fun w _ => h3 w
      _ ≤ ∏ w : U, C * ∏ i ∈ J.filter (fun i => u i = w), G i x := by
          refine Finset.prod_le_prod fun w _ => ?_
          refine le_trans (le_of_eq ?_) (hring w w.2 fun i s => g i x s)
          exact (measurePreserving_eval (fun w : U => μ w) w).lintegral_comp
            (f := fun y => ∏ i ∈ J.filter (fun i => u i = w), g i x (chunk i y))
            (measurable_of_countable _)
      _ = C ^ U.card * ∏ i ∈ J, G i x := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
            Finset.prod_coe_sort U fun w => ∏ i ∈ J.filter (fun i => u i = w), G i x,
            Finset.prod_fiberwise_of_maps_to fun i hi => Finset.mem_image_of_mem u hi]
      _ ≤ _ := mul_le_mul_left (pow_le_pow_right₀ hC Finset.card_image_le) _
  have hidem : ∫⋯∫⁻_U, F ∂μ = ∫⋯∫⁻_U, (∫⋯∫⁻_U, F ∂μ) ∂μ := by
    funext x
    have : ∀ y : U → X, (∫⋯∫⁻_U, F ∂μ) (Function.updateFinset x U y) = (∫⋯∫⁻_U, F ∂μ) x :=
      fun y => lmarginal_congr μ F fun i hi => by simp [Function.updateFinset, hi]
    change _ = ∫⁻ y : U → X, (∫⋯∫⁻_U, F ∂μ) (Function.updateFinset x U y) ∂Measure.pi fun w : U => μ w
    simp only [this, lintegral_const, measure_univ, mul_one]
  rw [lintegral_eq_of_lmarginal_eq (μ := μ) U (measurable_of_countable F) (measurable_of_countable _) hidem]
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [lintegral_const_mul _ (measurable_of_countable _)]
  congr 1
  exact prod_dep μ J B hd G fun i hi x y h => lintegral_congr fun s => hg i hi s x y h
end
end CriticalFK.P1399
