import CriticalFK.P1733Free

/-! P1733: for independent samples of the tree: all paths and the disks of finitely many different pieces are independent. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1733
open S48 S07 P660

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω}

theorem split_prob (hT : IsDiskTree T) : IsProbabilityMeasure (uniformSplitLaw 1) := by
  have := hT.1
  rw [← (P488.path_law hT).map_eq]; exact (Measure.isProbabilityMeasure_map_iff hT.2.2.1.aemeasurable).2 inferInstance

/-- One sample. -/
theorem one_sample (hT : IsDiskTree T) (J : Finset ℕ) {A : Set CornerPath} (hA : MeasurableSet A) {B : ℕ → Set LoopDisk} (hB : ∀ n, MeasurableSet (B n)) :
    T.law {ω | T.path ω ∈ A ∧ ∀ n ∈ J, T.disk (T.shift n ω) ∈ B n} = uniformSplitLaw 1 A * ∏ n ∈ J, unitLaw (B n) := by
  have hp := hT.1
  have hs : Measurable fun ω => fun n => T.shift n ω := Measurable.of_eval hT.2.2.2.1
  have mB : ∀ n, MeasurableSet (T.disk ⁻¹' B n) := fun n => hT.2.1 (hB n)
  have mS : MeasurableSet (Set.pi (J : Set ℕ) fun n => T.disk ⁻¹' B n) := .pi J.countable_toSet fun n _ => mB n
  have e : {ω | T.path ω ∈ A ∧ ∀ n ∈ J, T.disk (T.shift n ω) ∈ B n} =
      (fun ω => (T.path ω, fun n => T.shift n ω)) ⁻¹' (A ×ˢ Set.pi (J : Set ℕ) fun n => T.disk ⁻¹' B n) := by
    ext ω; simp [Set.mem_pi]
  rw [e, ← Measure.map_apply (hT.2.2.1.prodMk hs) (hA.prod mS), hT.2.2.2.2.2.2.1, Measure.prod_prod, Measure.infinitePi_pi _ fun n _ => mB n]
  congr 1
  refine Finset.prod_congr rfl fun n _ => ?_
  rw [← Measure.map_apply hT.2.1 (hB n), hT.2.2.2.2.2.1]

variable {ι ι' : Type} [Fintype ι] [Fintype ι']

theorem pieces_law (hT : IsDiskTree T) (p : ι' → ι) (n : ι' → ℕ) (hinj : ∀ b c, p b = p c → n b = n c → b = c) :
    (Measure.pi fun _ : ι => T.law).map (fun w => ((fun i => T.path (w i), fun b => T.disk (T.shift (n b) (w (p b)))) : (ι → CornerPath) × (ι' → LoopDisk))) =
      (Measure.pi fun _ : ι => uniformSplitLaw 1).prod (Measure.pi fun _ : ι' => unitLaw) := by
  have hp := hT.1
  have hu := unit_prob hT
  have hs := split_prob hT
  have m1 : Measurable fun w : ι → Ω => ((fun i => T.path (w i), fun b => T.disk (T.shift (n b) (w (p b)))) : (ι → CornerPath) × (ι' → LoopDisk)) :=
    (Measurable.of_eval fun i => hT.2.2.1.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun b => hT.2.1.comp ((hT.2.2.2.1 _).comp (measurable_pi_apply _)))
  symm
  refine Measure.prod_eq_generateFrom generateFrom_pi generateFrom_pi isPiSystem_pi isPiSystem_pi
    (Measure.FiniteSpanningSetsIn.pi fun _ => (uniformSplitLaw 1).toFiniteSpanningSetsIn)
    (Measure.FiniteSpanningSetsIn.pi fun _ => unitLaw.toFiniteSpanningSetsIn) ?_
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  have hs : ∀ i, MeasurableSet (s i) := fun i => hs i trivial
  have ht : ∀ i, MeasurableSet (t i) := fun i => ht i trivial
  rw [Measure.map_apply m1 ((MeasurableSet.univ_pi hs).prod (.univ_pi ht)), Measure.pi_pi, Measure.pi_pi]
  let B : ι → ℕ → Set LoopDisk := fun i k => if h : ∃ b, p b = i ∧ n b = k then t h.choose else univ
  have hBb : ∀ b, B (p b) (n b) = t b := fun b => by
    have h : ∃ c, p c = p b ∧ n c = n b := ⟨b, rfl, rfl⟩
    simp only [B]
    rw [dite_eq_left h, hinj _ _ h.choose_spec.1 h.choose_spec.2]
  have hB : ∀ i k, MeasurableSet (B i k) := fun i k => by
    simp only [B]; split_ifs with h
    · exact ht h.choose
    · exact .univ
  let J : ι → Finset ℕ := fun i => (Finset.univ.filter fun b => p b = i).image n
  have e : (fun w : ι → Ω => ((fun i => T.path (w i), fun b => T.disk (T.shift (n b) (w (p b)))) : (ι → CornerPath) × (ι' → LoopDisk))) ⁻¹'
      (Set.pi univ s ×ˢ Set.pi univ t) = Set.pi univ fun i => {ω | T.path ω ∈ s i ∧ ∀ k ∈ J i, T.disk (T.shift k ω) ∈ B i k} := by
    ext w
    simp only [mem_preimage, mem_prod, Set.mem_pi, mem_univ, true_implies, mem_ofPred_eq]
    constructor
    · refine fun h i => ⟨h.1 i, fun k hk => ?_⟩
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hk
      obtain rfl := (Finset.mem_filter.1 hb).2
      rw [hBb]; exact h.2 b
    · refine fun h => ⟨fun i => (h i).1, fun b => ?_⟩
      have := (h (p b)).2 (n b) (Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      rwa [hBb] at this
  rw [e, Measure.pi_pi]
  have e2 : ∀ i, T.law {ω | T.path ω ∈ s i ∧ ∀ k ∈ J i, T.disk (T.shift k ω) ∈ B i k} =
      uniformSplitLaw 1 (s i) * ∏ b ∈ Finset.univ.filter fun b => p b = i, unitLaw (t b) := fun i => by
    rw [one_sample hT (J i) (hs i) (hB i), Finset.prod_image fun b hb c hc h => hinj b c
      ((Finset.mem_filter.1 hb).2.trans (Finset.mem_filter.1 hc).2.symm) h]
    congr 1
    refine Finset.prod_congr rfl fun b hb => ?_
    obtain rfl := (Finset.mem_filter.1 hb).2
    rw [hBb]
  simp only [e2, Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_fiberwise _ _ _

end CriticalFK.P1733
