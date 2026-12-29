import CriticalFK.P189Length
import CriticalFK.P495KernelSelection

/-! P495: quantifying over occurrences of a measurably varying loop collection. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open ST3 S09 S08

theorem measurableSet_exists_occurrence {A : Type*} [MeasurableSpace A]
    {Γ : A → LoopCollection} (hΓ : Measurable Γ) {R : Set (A × Loop)}
    (hR : MeasurableSet R) :
    MeasurableSet {a | ∃ i : Occurrence (Γ a), (a, occurrenceLoop i) ∈ R} := by
  let κ := P170.countingKernel.comap Γ hΓ
  have hm : Measurable (fun a => κ a {η | (a, η) ∈ R}) :=
    Kernel.measurable_kernel_prodMk_left (κ := κ) hR
  have he : {a | ∃ i : Occurrence (Γ a), (a, occurrenceLoop i) ∈ R} =
      {a | κ a {η | (a, η) ∈ R} = 0}ᶜ := by
    ext a
    change (∃ i : Occurrence (Γ a), (a, occurrenceLoop i) ∈ R) ↔
      ¬ loopCounting (Γ a) {η | (a, η) ∈ R} = 0
    rw [measure_eq_zero_iff_ae_notMem, P189.ae_counting]
    simp only [mem_ofPred_eq, not_forall, not_not]
  rw [he]
  exact (measurableSet_eq_fun hm measurable_const).compl

theorem measurableSet_forall_occurrence {A : Type*} [MeasurableSpace A]
    {Γ : A → LoopCollection} (hΓ : Measurable Γ) {R : Set (A × Loop)}
    (hR : MeasurableSet R) :
    MeasurableSet {a | ∀ i : Occurrence (Γ a), (a, occurrenceLoop i) ∈ R} := by
  have h := (measurableSet_exists_occurrence hΓ hR.compl).compl
  convert h using 1
  ext a
  simp only [mem_compl_iff, mem_ofPred_eq, not_exists, not_not]

theorem measurable_fin_cons {Y : Type*} [MeasurableSpace Y] (n : ℕ) :
    Measurable (fun p : Y × (Fin n → Y) => (Fin.cons p.1 p.2 : Fin (n + 1) → Y)) := by
  apply measurable_pi_lambda
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact measurable_fst
  · exact (measurable_pi_apply j).comp measurable_snd

theorem measurableSet_exists_occurrences (n : ℕ) {A : Type*} [MeasurableSpace A]
    {Γ : A → LoopCollection} (hΓ : Measurable Γ)
    {R : Set (A × (Fin n → Loop))} (hR : MeasurableSet R) :
    MeasurableSet {a | ∃ f : Fin n → Occurrence (Γ a),
      (a, fun i => occurrenceLoop (f i)) ∈ R} := by
  induction n generalizing A with
  | zero =>
    have he : {a | ∃ f : Fin 0 → Occurrence (Γ a),
        (a, fun i => occurrenceLoop (f i)) ∈ R} =
        (fun a => (a, Fin.elim0)) ⁻¹' R := by
      ext a
      constructor
      · rintro ⟨f, hf⟩
        change (a, Fin.elim0) ∈ R
        rwa [show (fun i => occurrenceLoop (f i)) = Fin.elim0 from
          funext (fun i => Fin.elim0 i)] at hf
      · intro h
        refine ⟨Fin.elim0, ?_⟩
        change (a, Fin.elim0) ∈ R at h
        convert h using 1
        exact Prod.ext rfl (funext (fun i => Fin.elim0 i))
    rw [he]
    exact hR.preimage (measurable_id.prodMk measurable_const)
  | succ n ih =>
    let T : Set ((A × Loop) × (Fin n → Loop)) :=
      {p | (p.1.1, Fin.cons p.1.2 p.2) ∈ R}
    have hT : MeasurableSet T := hR.preimage
      (measurable_fst.fst.prodMk ((measurable_fin_cons n).comp
        (measurable_fst.snd.prodMk measurable_snd)))
    have hm := ih (hΓ.comp measurable_fst) hT
    have hn := measurableSet_exists_occurrence hΓ hm
    convert hn using 1
    ext a
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨f 0, Fin.tail f, ?_⟩
      change (a, Fin.cons (occurrenceLoop (f 0))
        (fun i => occurrenceLoop (f i.succ))) ∈ R
      have he : Fin.cons (occurrenceLoop (f 0)) (fun i => occurrenceLoop (f i.succ)) =
          (fun i => occurrenceLoop (f i)) := by
        funext i
        exact Fin.cases rfl (fun j => rfl) i
      rwa [he]
    · rintro ⟨i, f, hf⟩
      refine ⟨Fin.cons i f, ?_⟩
      change (a, Fin.cons (occurrenceLoop i) (fun j => occurrenceLoop (f j))) ∈ R at hf
      have he : (fun j => occurrenceLoop ((Fin.cons i f : Fin (n + 1) → Occurrence (Γ a)) j)) =
          Fin.cons (occurrenceLoop i) (fun j => occurrenceLoop (f j)) := by
        funext j
        exact Fin.cases rfl (fun k => rfl) j
      rwa [he]

theorem measurableSet_exists_occurrences_finite {I A : Type*} [Finite I]
    [MeasurableSpace A] {Γ : A → LoopCollection} (hΓ : Measurable Γ)
    {R : Set (A × (I → Loop))} (hR : MeasurableSet R) :
    MeasurableSet {a | ∃ f : I → Occurrence (Γ a),
      (a, fun i => occurrenceLoop (f i)) ∈ R} := by
  letI := Fintype.ofFinite I
  let e := Fintype.equivFin I
  have hm : Measurable (fun p : A × (Fin (Fintype.card I) → Loop) =>
      (p.1, fun i => p.2 (e i))) :=
    measurable_fst.prodMk (measurable_pi_lambda fun i =>
      (measurable_pi_apply (e i)).comp measurable_snd)
  have h := measurableSet_exists_occurrences (Fintype.card I) hΓ (hR.preimage hm)
  convert h using 1
  ext a
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun i => f (e.symm i), ?_⟩
    simpa only [mem_preimage, e.symm_apply_apply] using hf
  · rintro ⟨f, hf⟩
    exact ⟨fun i => f (e i), hf⟩

#print axioms measurableSet_exists_occurrences_finite
end CriticalFK.P495
