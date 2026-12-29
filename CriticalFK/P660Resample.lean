import CriticalFK.I01DefsFinite
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.ProductMeasure

/-! P660: one entry of a table of independent uniform numbers may be drawn again; null sets under one draw of a kernel. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P660

instance seedLaw_prob : IsProbabilityMeasure I01.seedLaw := ⟨by simp [I01.seedLaw]⟩

/-- All numbers of a fan: an address and an index. -/
abbrev Marks := List ℕ → ℕ → ℝ
def marksLaw : Measure Marks := Measure.infinitePi fun _ : List ℕ => Measure.infinitePi fun _ : ℕ => I01.seedLaw

instance : IsProbabilityMeasure marksLaw := by unfold marksLaw; infer_instance

section one
variable {ι X : Type} [DecidableEq ι] [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem measurable_update (i : ι) : Measurable fun p : (ι → X) × X => Function.update p.1 i p.2 := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h : j = i
  · subst h; simpa using measurable_snd
  · have e : (fun p : (ι → X) × X => Function.update p.1 i p.2 j) = fun p => p.1 j := by
      funext p; exact Function.update_of_ne h _ _
    rw [e]; exact (measurable_pi_apply j).comp measurable_fst

theorem resample_one (i : ι) : ((Measure.infinitePi fun _ : ι => μ).prod μ).map (fun p => Function.update p.1 i p.2) =
    Measure.infinitePi fun _ : ι => μ := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply (measurable_update i) (.pi s.countable_toSet fun j _ => ht j)]
  have e : (fun p : (ι → X) × X => Function.update p.1 i p.2) ⁻¹' Set.pi (↑s) t =
      (Set.pi (↑(s.erase i)) t) ×ˢ (if i ∈ s then t i else univ) := by
    ext ⟨f, x⟩
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, Finset.mem_erase]
    constructor
    · intro h
      refine ⟨fun j hj => by simpa [Function.update_of_ne hj.1] using h j hj.2, ?_⟩
      split_ifs with hi
      · simpa using h i hi
      · trivial
    · rintro ⟨h1, h2⟩ j hj
      by_cases hji : j = i
      · subst hji; rw [ite_eq_left hj] at h2; simpa using h2
      · rw [Function.update_of_ne hji]; exact h1 j ⟨hji, hj⟩
  rw [e, Measure.prod_prod, Measure.infinitePi_pi _ (fun j _ => ht j)]
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi, mul_comm, Finset.mul_prod_erase s (fun j => μ (t j)) hi]
  · rw [ite_eq_right hi, measure_univ, mul_one, Finset.erase_eq_of_notMem hi]
end one

/-- Put another value at one entry. -/
def put (m : Marks) (e : List ℕ × ℕ) (x : ℝ) : Marks := Function.update m e.1 (Function.update (m e.1) e.2 x)

theorem put_same (m : Marks) (e : List ℕ × ℕ) (x : ℝ) : put m e x e.1 e.2 = x := by simp [put]
theorem put_ne (m : Marks) {e : List ℕ × ℕ} (x : ℝ) {c : List ℕ} {k : ℕ} (h : (c, k) ≠ e) : put m e x c k = m c k := by
  by_cases hc : c = e.1
  · subst hc
    have : k ≠ e.2 := fun hk => h (by rw [hk])
    simp [put, Function.update_of_ne this]
  · simp [put, Function.update_of_ne hc]

theorem measurable_put (e : List ℕ × ℕ) : Measurable fun p : Marks × ℝ => put p.1 e p.2 := by
  unfold put
  have h1 : Measurable fun p : Marks × ℝ => Function.update (p.1 e.1) e.2 p.2 :=
    (measurable_update (X := ℝ) e.2).comp (f := fun p : Marks × ℝ => (p.1 e.1, p.2))
      (((measurable_pi_apply e.1).comp measurable_fst).prodMk measurable_snd)
  exact (measurable_update (X := ℕ → ℝ) e.1).comp (f := fun p : Marks × ℝ => (p.1, Function.update (p.1 e.1) e.2 p.2))
    (measurable_fst.prodMk h1)

theorem marks_null (e : List ℕ × ℕ) {S : Set Marks} (hS : MeasurableSet S)
    (h : ∀ m, I01.seedLaw {x | put m e x ∈ S} = 0) : marksLaw S = 0 := by
  have e1 := resample_one (Measure.infinitePi fun _ : ℕ => I01.seedLaw) e.1
  change (marksLaw.prod _).map _ = marksLaw at e1
  rw [← e1, Measure.map_apply (measurable_update e.1) hS, Measure.measure_prod_null (measurable_update e.1 hS)]
  refine Filter.Eventually.of_forall fun m => ?_
  change Measure.infinitePi (fun _ : ℕ => I01.seedLaw) {f | Function.update m e.1 f ∈ S} = (0 : ℝ≥0∞)
  have hu : Measurable fun f : ℕ → ℝ => Function.update m e.1 f :=
    (measurable_update (X := ℕ → ℝ) e.1).comp (f := fun f : ℕ → ℝ => (m, f)) measurable_prodMk_left
  have hS' : MeasurableSet {f : ℕ → ℝ | Function.update m e.1 f ∈ S} := hu hS
  rw [← resample_one I01.seedLaw e.2, Measure.map_apply (measurable_update e.2) hS',
    Measure.measure_prod_null (measurable_update e.2 hS')]
  refine Filter.Eventually.of_forall fun f => ?_
  have h0 := h (Function.update m e.1 f)
  have e2 : {x | put (Function.update m e.1 f) e x ∈ S} = {x | Function.update m e.1 (Function.update f e.2 x) ∈ S} := by
    ext x; simp [put]
  rw [e2] at h0
  change I01.seedLaw {x | Function.update m e.1 (Function.update f e.2 x) ∈ S} = (0 : ℝ≥0∞)
  exact h0

/-- **One draw.** `x`: the past; `node`: the next sample, drawn by `κ` from `ask node`. If `ask node` is the function `Q` of the past, a set
which is null for the kernel at `Q` is not met. -/
theorem one_draw {Z X Ω L : Type} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace L] [MeasurableEq L]
    {P : Measure Z} [IsProbabilityMeasure P] {κ : Kernel L Ω} [IsMarkovKernel κ] {x : Z → X} {node : Z → Ω} {ask : Ω → L}
    (hx : Measurable x) (hn : Measurable node) (ha : Measurable ask) {Q : X → L} (hQ : Measurable Q)
    (law : ∀ A B, MeasurableSet A → MeasurableSet B → P (x ⁻¹' A ∩ node ⁻¹' B) = ∫⁻ z in x ⁻¹' A, κ (ask (node z)) B ∂P)
    (fib : ∀ᵐ z ∂P, ∀ᵐ ω ∂κ (ask (node z)), ask ω = ask (node z))
    {G : Set X} (hG : MeasurableSet G) {S : Set (X × Ω)} (hS : MeasurableSet S)
    (h : ∀ᵐ z ∂P, x z ∈ G → κ (Q (x z)) {ω | (x z, ω) ∈ S} = 0) :
    ∀ᵐ z ∂P, x z ∈ G → ask (node z) = Q (x z) → (x z, node z) ∉ S := by
  let κ' : Kernel Z Ω := κ.comap (fun z => ask (node z)) (ha.comp hn)
  have : IsMarkovKernel κ' := by unfold κ'; infer_instance
  have m1 : Measurable fun p : Z × Ω => (x p.1, p.2) := (hx.comp measurable_fst).prodMk measurable_snd
  have e : P.map (fun z => (x z, node z)) = (P ⊗ₘ κ').map fun p => (x p.1, p.2) := by
    have : IsProbabilityMeasure (P.map fun z => (x z, node z)) :=
      (Measure.isProbabilityMeasure_map_iff (hx.prodMk hn).aemeasurable).2 inferInstance
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.map_apply (hx.prodMk hn) (hA.prod hB), Measure.map_apply m1 (hA.prod hB)]
    have e2 : (fun p : Z × Ω => (x p.1, p.2)) ⁻¹' A ×ˢ B = (x ⁻¹' A) ×ˢ B := rfl
    rw [e2, Measure.compProd_apply_prod (hx hA) hB]
    exact law A B hA hB
  have mS : MeasurableSet {q : X × Ω | q.1 ∈ G ∧ ask q.2 = Q q.1 ∧ q ∈ S} :=
    (measurable_fst hG).inter ((measurableSet_eq_fun (ha.comp measurable_snd) (hQ.comp measurable_fst)).inter hS)
  have key : ∀ᵐ q ∂P.map (fun z => (x z, node z)), q ∉ {q : X × Ω | q.1 ∈ G ∧ ask q.2 = Q q.1 ∧ q ∈ S} := by
    rw [e, ae_map_iff m1.aemeasurable mS.compl]
    refine (Measure.ae_compProd_iff (m1 mS.compl)).2 ?_
    filter_upwards [h, fib] with z hz hf
    by_cases hg : x z ∈ G
    · by_cases hq : ask (node z) = Q (x z)
      · have h0 := hz hg
        rw [← hq] at h0
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω hh using hω hh.2.2
      · filter_upwards [hf] with ω hω hh using hq (hω.symm.trans hh.2.1)
    · exact Filter.Eventually.of_forall fun ω hh => hg hh.1
  filter_upwards [ae_of_ae_map (hx.prodMk hn).aemeasurable key] with z hz hg hq hs using hz ⟨hg, hq, hs⟩

end CriticalFK.P660
#print axioms CriticalFK.P660.one_draw
#print axioms CriticalFK.P660.marks_null
