import CriticalFK.P213Large
import CriticalFK.P213Meas
import CriticalFK.P213Tent

/-! P213: E6.2 and its conditional form, from the cover of `P213Large`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal
namespace CriticalFK.P213
open IGBlueprint IGBlueprint.Lib

theorem imageEnergy_eq {f : ℂ → ℂ} {U : Window} (hf : S10.JordanConformalMap f U) :
    S10.imageEnergy f = volume (points U) := by
  rw [← hf.2.2.2.1.image_eq, QuantumZipper.JS.volume_image_eq_lintegral_normSq_deriv (U := D) isOpen_ball hf.2.1
    (hf.2.2.2.2.2.mono subset_closure), S10.imageEnergy]
  refine lintegral_congr fun z => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem E6_2_core (h1 : CriticalFK.S10.U6_2e) (h2 : CriticalFK.S10.L6_5_identification) : CriticalFK.S10.E6_2 := by
  obtain ⟨A, hA, τ, Y, hτ, H⟩ := cover h1 h2
  refine ⟨A, hA, fun U f hf => ⟨imageEnergy_eq hf, fun c r hr => ?_⟩⟩
  obtain ⟨T₀, T, -, -, hT⟩ := H c r hr
  obtain ⟨h3, h4⟩ := hT U f hf
  exact (measure_mono fun h hh => h3 h hh).trans h4

theorem E6_2_conditional_core (h1 : CriticalFK.S10.U6_2e) (h2 : CriticalFK.S10.L6_5_identification) :
    CriticalFK.S10.E6_2_conditional := by
  obtain ⟨A, hA, τ, Y, hτ, H⟩ := cover h1 h2
  refine ⟨A, hA, fun Ω _ P hP U f _ hf hj c r hr E hE => ?_⟩
  obtain ⟨T₀, T, hT₀, hTm, hT⟩ := H c r hr
  set μ := gffLaw dWin (fun _ => c * S10.heightGap)
  have hd := fun ω => (hj ω).2.1
  have hi : ∀ ω, InjOn (f ω) D := fun ω => (hj ω).2.2.2.2.2.mono subset_closure
  have hmU : Measurable fun ω => volume (points (U ω)) := by
    have h3 := measurable_area hf hd hi (Q := D) isOpen_ball le_rfl
    have e : (fun ω => volume (points (U ω))) = fun ω => volume (f ω '' D) :=
      funext fun ω => by rw [(hj ω).2.2.2.1.image_eq]
    rw [e]; exact h3
  have hmV : ∀ p : Y.Idx, Measurable fun ω => volume (f ω '' Y.bx p) := fun p =>
    measurable_area hf hd hi (isOpen_box _ _) (box_subset (sc_pos hτ _))
  set B : Set (Ω × Fld dWin) := Prod.fst ⁻¹' E ∩
    (Prod.fst ⁻¹' {ω | ENNReal.ofReal (r ^ 2) ≤ ENNReal.ofReal A * volume (points (U ω))} ∪ (Prod.snd ⁻¹' T₀ ∪
      ⋃ p : Y.Idx, ⋃ j : ℕ, Prod.fst ⁻¹' {ω | thr r j < volume (f ω '' Y.bx p)} ∩ Prod.snd ⁻¹' T p j)) with hB
  have hBm : MeasurableSet B :=
    (measurable_fst hE).inter ((measurable_fst (measurableSet_le measurable_const (measurable_const.mul hmU))).union
      ((measurable_snd hT₀).union (MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun j =>
        (measurable_fst (measurableSet_lt measurable_const (hmV p))).inter (measurable_snd (hTm p j)))))
  have hsub : {x : Ω × Fld dWin | x.1 ∈ E ∧ S10.LargeCell (f x.1) r c x.2} ⊆ B := by
    rintro ⟨ω, h⟩ ⟨hω, hl⟩
    refine ⟨hω, ?_⟩
    rcases (hT (U ω) (f ω) (hj ω)).1 h hl with h3 | h3 | ⟨p, j, h3, h4⟩
    · exact Or.inl h3
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨p, j, h3, h4⟩))
  refine (measure_mono hsub).trans ?_
  rw [Measure.prod_apply hBm, ← lintegral_indicator hE]
  refine lintegral_mono fun ω => ?_
  by_cases hω : ω ∈ E
  · rw [indicator_of_mem hω]
    refine (measure_mono fun h hh => ?_).trans (hT (U ω) (f ω) (hj ω)).2
    rcases hh.2 with h3 | h3 | h3
    · exact Or.inl h3
    · exact Or.inr (Or.inl h3)
    · obtain ⟨p, j, h4, h5⟩ := mem_iUnion₂.1 h3
      exact Or.inr (Or.inr ⟨p, j, h4, h5⟩)
  · rw [indicator_of_notMem hω]
    refine le_of_eq ?_
    rw [show Prod.mk ω ⁻¹' B = ∅ from eq_empty_of_forall_notMem fun h hh => hω hh.1, measure_empty]

/-- **E6.2.** -/
theorem E6_2_of (h : CriticalFK.S10.L6_5_identification) : CriticalFK.S10.E6_2 := E6_2_core (U6_2e_of h) h

/-- **E6.2, conditional form.** -/
theorem E6_2_conditional_of (h : CriticalFK.S10.L6_5_identification) : CriticalFK.S10.E6_2_conditional :=
  E6_2_conditional_core (U6_2e_of h) h

end CriticalFK.P213
