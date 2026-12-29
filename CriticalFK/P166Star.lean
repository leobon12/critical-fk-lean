import CriticalFK.P166Step
import Mathlib.MeasureTheory.Constructions.Pi

/-! A sequence whose steps after the first one read only the first record: given the first
record the later ones are independent. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P166
open S08

variable {E : Type} [MeasurableSpace E]

lemma lintegral_pi_snoc {m : ℕ} (μ : Fin (m + 1) → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (Fin (m + 1) → E) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ c, f c ∂Measure.pi μ = ∫⁻ c, ∫⁻ y, f (Fin.snoc (α := fun _ => E) c y) ∂μ (Fin.last m)
      ∂Measure.pi fun j : Fin m => μ j.castSucc := by
  have h := measurePreserving_piFinSuccAbove (α := fun _ => E) μ (Fin.last m)
  have h2 := h.symm
  rw [← h2.lintegral_comp hf]
  have hg : Measurable fun p : E × (Fin m → E) =>
      f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => E) (Fin.last m)).symm p) :=
    hf.comp (MeasurableEquiv.measurable _)
  rw [lintegral_prod_symm' _ hg]
  simp only [Fin.succAbove_last]
  refine lintegral_congr fun c => lintegral_congr fun y => ?_
  congr 1
  exact Fin.insertNth_last' y c

lemma measurable_snoc (m : ℕ) : Measurable fun p : (Fin m → E) × E =>
    (Fin.snoc (α := fun _ => E) p.1 p.2 : Fin (m + 1) → E) := by
  refine Measurable.of_eval fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]; exact measurable_snd
  · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst

lemma lintegral_sequential (e : E) {K : ℕ → (ℕ → E) → Measure E} (hK : ∀ i, Measurable (K i))
    (h1 : ∀ i y, K i y univ ≤ 1) (d : ℕ) {f : (ℕ → E) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂sequentialLaw e K (d + 1) =
      ∫⁻ x, ∫⁻ y, f (Function.update x d y) ∂K d x ∂sequentialLaw e K d := by
  have hu := measurable_update_pair (E := E) d
  have hm : Measurable fun x => (K d x).map fun y => Function.update x d y :=
    P165.measurable_map_param (hK d) (h1 d) hu
  change ∫⁻ x, f x ∂(sequentialLaw e K d).bind _ = _
  rw [Measure.lintegral_bind hm.aemeasurable hf.aemeasurable]
  refine lintegral_congr fun x => ?_
  have hx : Measurable fun y => Function.update x d y := hu.comp measurable_prodMk_left
  rw [lintegral_map hf hx]

/-- Kernels of a star: the step `j+1` reads the record `0`. -/
def starKernel (K0 : Measure E) (Q : ℕ → E → Measure E) : ℕ → (ℕ → E) → Measure E
  | 0, _ => K0
  | j + 1, x => Q j (x 0)

theorem star_lintegral (e : E) {K0 : Measure E} [IsProbabilityMeasure K0] {Q : ℕ → E → Measure E}
    (hQ : ∀ j, Measurable (Q j)) (h1 : ∀ j w, IsProbabilityMeasure (Q j w)) (m : ℕ) :
    ∀ {f : E × (Fin m → E) → ℝ≥0∞}, Measurable f →
      ∫⁻ x, f (x 0, fun j => x (j + 1)) ∂sequentialLaw e (starKernel K0 Q) (m + 1) =
        ∫⁻ w, ∫⁻ c, f (w, c) ∂Measure.pi (fun j : Fin m => Q j w) ∂K0 := by
  have hK : ∀ i, Measurable (starKernel K0 Q i) := by
    intro i; cases i with
    | zero => exact measurable_const
    | succ j => exact (hQ j).comp (measurable_pi_apply 0)
  have hK1 : ∀ i y, starKernel K0 Q i y univ ≤ 1 := by
    intro i y; cases i with
    | zero => exact (measure_univ (μ := K0)).le
    | succ j => exact (h1 j (y 0)).measure_univ.le
  have hpair : ∀ m : ℕ, Measurable fun x : ℕ → E => (x 0, fun j : Fin m => x (j + 1)) := fun m =>
    (measurable_pi_apply 0).prodMk (Measurable.of_eval fun j => measurable_pi_apply _)
  induction m with
  | zero =>
    intro f hf
    have hfm : Measurable fun x : ℕ → E => f (x 0, fun j : Fin 0 => x (j + 1)) := hf.comp (hpair 0)
    rw [lintegral_sequential e hK hK1 0 hfm]
    change ∫⁻ x, _ ∂Measure.dirac _ = _
    have hc : ∀ x : ℕ → E, ∫⁻ y, f (Function.update x 0 y 0, fun j : Fin 0 => Function.update x 0 y (j + 1))
        ∂starKernel K0 Q 0 x = ∫⁻ w, ∫⁻ c, f (w, c) ∂Measure.pi (fun j : Fin 0 => Q j w) ∂K0 := by
      intro x
      refine lintegral_congr fun w => ?_
      have hfw : Measurable fun c : Fin 0 → E => f (w, c) := hf.comp measurable_prodMk_left
      rw [Function.update_self, Measure.pi_of_empty (fun j : Fin 0 => Q j w) (fun j => j.elim0),
        lintegral_dirac' _ hfw]
      congr 2; funext j; exact j.elim0
    simp only [hc]
    simp
  | succ m ih =>
    intro f hf
    have hfm : Measurable fun x : ℕ → E => f (x 0, fun j : Fin (m + 1) => x (j + 1)) :=
      hf.comp (hpair (m + 1))
    rw [lintegral_sequential e hK hK1 (m + 1) hfm]
    let F : E × (Fin m → E) → ℝ≥0∞ := fun p => ∫⁻ y, f (p.1, Fin.snoc (α := fun _ => E) p.2 y) ∂Q m p.1
    have hF : Measurable F := by
      let κ : ProbabilityTheory.Kernel (E × (Fin m → E)) E := ⟨fun p => Q m p.1, (hQ m).comp measurable_fst⟩
      have : ProbabilityTheory.IsMarkovKernel κ := ⟨fun p => h1 m p.1⟩
      have hg : Measurable fun p : (E × (Fin m → E)) × E => f (p.1.1, Fin.snoc (α := fun _ => E) p.1.2 p.2) :=
        hf.comp (measurable_fst.fst.prodMk ((measurable_snoc m).comp
          (measurable_fst.snd.prodMk measurable_snd)))
      exact hg.lintegral_kernel_prod_right' (κ := κ)
    have e1 : ∀ x : ℕ → E, ∫⁻ y, f (Function.update x (m + 1) y 0,
        fun j : Fin (m + 1) => Function.update x (m + 1) y (j + 1)) ∂starKernel K0 Q (m + 1) x = F (x 0, fun j : Fin m => x (j + 1)) := by
      intro x
      refine lintegral_congr fun y => ?_
      congr 2
      funext j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp
      · have : (j : ℕ) + 1 ≠ m + 1 := by have := j.2; omega
        simp [Function.update_of_ne this]
    rw [lintegral_congr e1, ih hF]
    refine lintegral_congr fun w => ?_
    have := fun j : Fin (m + 1) => h1 j w
    have hfw : Measurable fun c : Fin (m + 1) → E => f (w, c) := hf.comp measurable_prodMk_left
    rw [lintegral_pi_snoc (fun j : Fin (m + 1) => Q j w) hfw]
    rfl

/-- Image of a star. -/
theorem star_map {F A : Type} [MeasurableSpace F] [MeasurableSpace A] (e : E) {μ0 : Measure A}
    [IsProbabilityMeasure μ0] {ι : A → E} (hι : Measurable ι) {Q : ℕ → E → Measure E}
    (hQ : ∀ j, Measurable (Q j)) (h1 : ∀ j w, IsProbabilityMeasure (Q j w)) (m : ℕ)
    {Ψ : E × (Fin m → E) → F} (hΨ : Measurable Ψ) :
    (sequentialLaw e (starKernel (μ0.map ι) Q) (m + 1)).map (fun x => Ψ (x 0, fun j => x (j + 1))) =
      μ0.bind fun a => (Measure.pi fun j : Fin m => Q j (ι a)).map fun c => Ψ (ι a, c) := by
  have hpair : Measurable fun x : ℕ → E => (x 0, fun j : Fin m => x (j + 1)) :=
    (measurable_pi_apply 0).prodMk (Measurable.of_eval fun j => measurable_pi_apply _)
  have hpi : Measurable fun a => Measure.pi fun j : Fin m => Q j (ι a) :=
    P165.measurable_pi_param (fun j => (hQ j).comp hι) fun a j => by
      have := h1 j (ι a); exact prob_le_one
  have hm : Measurable fun a => (Measure.pi fun j : Fin m => Q j (ι a)).map fun c => Ψ (ι a, c) :=
    P165.measurable_map_param hpi (fun a => by have := fun j : Fin m => h1 j (ι a); exact prob_le_one)
      (Ψ := fun p : A × (Fin m → E) => Ψ (ι p.1, p.2))
      (hΨ.comp ((hι.comp measurable_fst).prodMk measurable_snd))
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hΨp : Measurable fun x : ℕ → E => Ψ (x 0, fun j : Fin m => x (j + 1)) := hΨ.comp hpair
  rw [lintegral_map hf hΨp, star_lintegral e hQ h1 m (f := fun p => f (Ψ p)) (hf.comp hΨ),
    Measure.lintegral_bind hm.aemeasurable hf.aemeasurable]
  have hin : Measurable fun w => ∫⁻ c, f (Ψ (w, c)) ∂Measure.pi (fun j : Fin m => Q j w) := by
    let κ : ProbabilityTheory.Kernel E (Fin m → E) := ⟨fun w => Measure.pi fun j : Fin m => Q j w,
      P165.measurable_pi_param (fun j => hQ j) fun a j => by have := h1 j a; exact prob_le_one⟩
    have : ProbabilityTheory.IsMarkovKernel κ :=
      ⟨fun w => by have := fun j : Fin m => h1 j w; change IsProbabilityMeasure (Measure.pi _); infer_instance⟩
    exact (hf.comp hΨ).lintegral_kernel_prod_right' (κ := κ)
  rw [lintegral_map hin hι]
  refine lintegral_congr fun a => ?_
  have ha : Measurable fun c : Fin m → E => Ψ (ι a, c) := hΨ.comp measurable_prodMk_left
  rw [lintegral_map hf ha]

end CriticalFK.P166
