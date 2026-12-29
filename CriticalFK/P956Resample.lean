import CriticalFK.P348Seeds
import CriticalFK.P223Product

/-! P956: replacing selected coordinates of an independent family by the successive
entries of an independent list gives an independent family again. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P956

theorem ite_prob {X : Type*} [MeasurableSpace X] {p : Prop} {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (if p then μ else ν) := by
  split_ifs <;> infer_instance

/-- Coordinates read through a map which is injective where it is used. -/
theorem partial_reindex {ι κ X : Type*} [MeasurableSpace X] (P : ι → Measure X)
    [∀ i, IsProbabilityMeasure (P i)] (φ : κ → ι) (sel : Set κ) (hφ : InjOn φ sel) (c : X) :
    (Measure.infinitePi P).map (fun y q => if q ∈ sel then y (φ q) else c) =
      Measure.infinitePi (fun q => if q ∈ sel then P (φ q) else Measure.dirac c) := by
  have : ∀ q, IsProbabilityMeasure (if q ∈ sel then P (φ q) else Measure.dirac c) :=
    fun q => ite_prob
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hm : Measurable fun (y : ι → X) (q : κ) => if q ∈ sel then y (φ q) else c := by
    refine measurable_pi_iff.2 fun q => ?_
    by_cases hq : q ∈ sel
    · simpa only [ite_eq_left hq] using measurable_pi_apply (φ q)
    · simp only [ite_eq_right hq]; exact measurable_const
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  by_cases hc : ∀ q ∈ s, q ∉ sel → c ∈ t q
  · let F := s.filter (· ∈ sel)
    have hF : InjOn φ (F : Set κ) := fun a ha b hb h =>
      hφ (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2 h
    let t' : ι → Set X := fun i => if h : ∃ q ∈ F, φ q = i then t h.choose else univ
    have h1 : ∀ q ∈ F, t' (φ q) = t q := fun q hq => by
      have h : ∃ q' ∈ F, φ q' = φ q := ⟨q, hq, rfl⟩
      simp only [t', dite_eq_left h]
      rw [hF h.choose_spec.1 hq h.choose_spec.2]
    have h2 : (fun (y : ι → X) (q : κ) => if q ∈ sel then y (φ q) else c) ⁻¹'
        (s : Set κ).pi t = ((F.image φ : Finset ι) : Set ι).pi t' := by
      ext y
      simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image]
      constructor
      · rintro h i ⟨q, hq, rfl⟩
        rw [h1 q hq]
        have := h q (Finset.mem_filter.1 hq).1
        rwa [ite_eq_left (Finset.mem_filter.1 hq).2] at this
      · intro h q hq
        by_cases hs : q ∈ sel
        · have hq' : q ∈ F := Finset.mem_filter.2 ⟨hq, hs⟩
          rw [ite_eq_left hs, ← h1 q hq']
          exact h _ ⟨q, hq', rfl⟩
        · rw [ite_eq_right hs]; exact hc q hq hs
    have ht' : ∀ i ∈ F.image φ, MeasurableSet (t' i) := fun i _ => by
      simp only [t']; split_ifs
      · exact ht _
      · exact .univ
    rw [h2, Measure.infinitePi_pi _ ht', Finset.prod_image hF, Finset.prod_filter]
    refine Finset.prod_congr rfl fun q hq => ?_
    by_cases hs : q ∈ sel
    · rw [ite_eq_left hs, ite_eq_left hs, h1 q (Finset.mem_filter.2 ⟨hq, hs⟩)]
    · rw [ite_eq_right hs, ite_eq_right hs, Measure.dirac_apply' _ (ht q)]
      simp [hc q hq hs]
  · push Not at hc
    obtain ⟨q, hq, hs, hcq⟩ := hc
    rw [Finset.prod_eq_zero hq (by
      rw [ite_eq_right hs, Measure.dirac_apply' _ (ht q)]; simp [hcq])]
    convert measure_empty (μ := Measure.infinitePi P)
    refine eq_empty_of_forall_notMem fun y hy => hcq ?_
    have := hy q hq
    simpa only [ite_eq_right hs] using this

/-- Write entries of one independent list into the selected coordinates. The place `φ u q`
in the list and the selection may depend on the whole family `u`. -/
theorem resample {κ X Y : Type*} [Countable κ] [MeasurableSpace X] [MeasurableSpace Y]
    [Nonempty X] (ν : Measure X)
    [IsProbabilityMeasure ν] (μ : κ → Measure Y) [∀ q, IsProbabilityMeasure (μ q)]
    (T : κ → Set Y) (hT : ∀ q, MeasurableSet (T q)) (φ : (κ → Y) → κ → ℕ)
    (hφ : ∀ u, InjOn (φ u) {q | u q ∈ T q}) (g : κ → X → Y → Y)
    (hg : ∀ q, Measurable fun p : X × Y => g q p.1 p.2)
    (hy : Measurable fun (p : (ℕ → X) × (κ → Y)) q =>
      if p.2 q ∈ T q then g q (p.1 (φ p.2 q)) (p.2 q) else p.2 q) :
    ((Measure.infinitePi fun _ : ℕ => ν).prod (Measure.infinitePi μ)).map
        (fun p q => if p.2 q ∈ T q then g q (p.1 (φ p.2 q)) (p.2 q) else p.2 q) =
      Measure.infinitePi fun q => (ν.prod (μ q)).map
        (fun p => if p.2 ∈ T q then g q p.1 p.2 else p.2) := by
  have hc : ∀ q, Measurable fun p : X × Y => if p.2 ∈ T q then g q p.1 p.2 else p.2 := fun q =>
    Measurable.ite (measurable_snd (hT q)) (hg q) measurable_snd
  have hz : Measurable fun (p : (κ → X) × (κ → Y)) (q : κ) => (p.1 q, p.2 q) :=
    measurable_pi_iff.2 fun q => ((measurable_pi_apply q).comp measurable_fst).prodMk
      ((measurable_pi_apply q).comp measurable_snd)
  have hco : Measurable fun (z : κ → X × Y) (q : κ) =>
      if (z q).2 ∈ T q then g q (z q).1 (z q).2 else (z q).2 :=
    measurable_pi_iff.2 fun q => (hc q).comp (measurable_pi_apply q)
  rw [← Measure.infinitePi_map_pi _ (fun q => (hc q))]
  rw [← P223.infinitePi_zip, Measure.map_map hco hz]
  ext A hA
  rw [Measure.map_apply hy hA, Measure.map_apply (hco.comp hz) hA,
    Measure.prod_apply_symm (hy hA), Measure.prod_apply_symm ((hco.comp hz) hA)]
  refine lintegral_congr fun u => ?_
  let c : X := Classical.arbitrary X
  let sel : Set κ := {q | u q ∈ T q}
  let f : (κ → X) → κ → Y := fun s q => if u q ∈ T q then g q (s q) (u q) else u q
  have hf : Measurable f := measurable_pi_iff.2 fun q =>
    (hc q).comp (g := fun p : X × Y => if p.2 ∈ T q then g q p.1 p.2 else p.2)
      (f := fun s : κ → X => (s q, u q)) ((measurable_pi_apply q).prodMk measurable_const)
  have e1 := partial_reindex (fun _ : ℕ => ν) (φ u) sel (hφ u) c
  have e2 := partial_reindex (fun _ : κ => ν) id sel (injOn_id _) c
  have m1 : Measurable fun (y : ℕ → X) (q : κ) => if q ∈ sel then y (φ u q) else c := by
    refine measurable_pi_iff.2 fun q => ?_
    by_cases hq : q ∈ sel
    · simpa only [ite_eq_left hq] using measurable_pi_apply (φ u q)
    · simp only [ite_eq_right hq]; exact measurable_const
  have m2 : Measurable fun (y : κ → X) (q : κ) => if q ∈ sel then y (id q) else c := by
    refine measurable_pi_iff.2 fun q => ?_
    by_cases hq : q ∈ sel
    · simpa only [ite_eq_left hq] using measurable_pi_apply (id q)
    · simp only [ite_eq_right hq]; exact measurable_const
  have e := congrArg (fun m => m (f ⁻¹' A)) (e1.trans e2.symm)
  rw [Measure.map_apply m1 (hf hA), Measure.map_apply m2 (hf hA)] at e
  convert e using 2
  · ext s
    simp only [mem_preimage]
    refine iff_of_eq (congrArg (· ∈ A) (funext fun q => ?_))
    by_cases hq : u q ∈ T q
    · simp [f, sel, hq]
    · simp [f, hq]
  · ext s
    simp only [mem_preimage, Function.comp]
    refine iff_of_eq (congrArg (· ∈ A) (funext fun q => ?_))
    by_cases hq : u q ∈ T q
    · simp [f, sel, hq]
    · simp [f, hq]

/-- Replace a fixed set of coordinates by an independent copy. -/
theorem override_law {κ Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    [IsProbabilityMeasure μ] (L : Set κ) :
    ((Measure.infinitePi fun _ : κ => μ).prod (Measure.infinitePi fun _ : κ => μ)).map
      (fun p q => if q ∈ L then p.2 q else p.1 q) = Measure.infinitePi fun _ : κ => μ := by
  have hc : ∀ q, Measurable fun p : Y × Y => if q ∈ L then p.2 else p.1 := fun q => by
    by_cases h : q ∈ L
    · simpa only [ite_eq_left h] using measurable_snd
    · simpa only [ite_eq_right h] using measurable_fst
  have hz : Measurable fun (p : (κ → Y) × (κ → Y)) (q : κ) => (p.1 q, p.2 q) :=
    measurable_pi_iff.2 fun q => ((measurable_pi_apply q).comp measurable_fst).prodMk
      ((measurable_pi_apply q).comp measurable_snd)
  have hco : Measurable fun (z : κ → Y × Y) (q : κ) => if q ∈ L then (z q).2 else (z q).1 :=
    measurable_pi_iff.2 fun q => (hc q).comp (measurable_pi_apply q)
  have h := P223.infinitePi_zip (fun _ : κ => μ) (fun _ : κ => μ)
  have h2 := congrArg (fun m => m.map
    (fun (z : κ → Y × Y) (q : κ) => if q ∈ L then (z q).2 else (z q).1)) h
  rw [Measure.map_map hco hz, Measure.infinitePi_map_pi _ (fun q => (hc q))] at h2
  refine Eq.trans h2 (congrArg _ (funext fun q => ?_))
  by_cases h : q ∈ L
  · simp only [ite_eq_left h]; simp
  · simp only [ite_eq_right h]; simp

end CriticalFK.P956

#print axioms CriticalFK.P956.resample
#print axioms CriticalFK.P956.override_law
