import CriticalFK.P208WallIntensity
import CriticalFK.P208Pairs

noncomputable section
open MeasureTheory ProbabilityTheory Set
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10

/-- The full-loop locality clause is needed for walls entirely contained in
the patch. Root choices may be diffuse, so the proof uses a positive loop-code
fiber and retains the root and label when transferring the measure. -/
theorem resampled_containedWalls_of (hb : S10.U6_1b) (hh : S10.U6_1h) (hl : S10.L6_2)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (U : Window) {J : ℕ → Ω → AuxiliaryField} (hJ : CountableExtensions P U J)
    (p : Bool) :
    ∀ᵐ ω ∂P, ∀ m n : ℕ, ∀ W, Occurs (walls p (J m ω)) W →
      W.loop.trace ⊆ onSphere U →
        ∃ V, Occurs (walls p (J n ω)) V ∧ SameWall W V := by
  let := P12.loop_secondCountable
  let B : Window := ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩
  have hB : CoordinateBall B := ⟨0, 1, zero_lt_one, rfl⟩
  have hgood : ∀ᵐ ω ∂P, ∀ n : ℕ,
      ValidSystem p (walls p (J n ω)) ∧
      (∀ W, Occurs (walls p (J n ω)) W → loopCodeIntensity p (J n ω) {W.loop} ≠ 0) ∧
      ∀ᵐ W ∂loopIntensity p (J n ω),
        ∃ V, Occurs (walls p (J n ω)) V ∧ SameWall W V := by
    apply ae_all_iff.mpr
    intro n
    have h : ∀ᵐ j ∂auxiliaryLaw,
        ValidSystem p (walls p j) ∧
        (∀ W, Occurs (walls p j) W → loopCodeIntensity p j {W.loop} ≠ 0) ∧
        ∀ᵐ W ∂loopIntensity p j, ∃ V, Occurs (walls p j) V ∧ SameWall W V := by
      filter_upwards [(hh p).1.2.2, loopCodeIntensity_positive hb hh p,
        loopIntensity_matches_of hb hh p] with j hv hp hm
      exact ⟨hv, hp, hm⟩
    rw [← (hJ.1 n).2] at h
    exact ae_of_ae_map (hJ.1 n).1.aemeasurable h
  filter_upwards [hgood, (resampled_intensities_of hl U B hB hJ p).2] with ω hg he
  intro m n W hW hU
  let C : Set Wall := {V | V.loop.trace ⊆ onSphere U}
  let A : Set Wall := Wall.loop ⁻¹' {W.loop}
  have hA : MeasurableSet A := measurable_wallLoop (measurableSet_singleton _)
  have hAC : A ⊆ C := by
    intro V hV
    change V.loop = W.loop at hV
    change V.loop.trace ⊆ onSphere U
    rwa [hV]
  have hpos : ((loopIntensity p (J m ω)).restrict C) A ≠ 0 := by
    rw [Measure.restrict_apply hA, inter_eq_left.mpr hAC]
    have h := (hg m).2.1 W hW
    rwa [loopCodeIntensity, Kernel.map_apply _ measurable_wallLoop,
      Measure.map_apply measurable_wallLoop (measurableSet_singleton _)] at h
  have hs := ae_restrict_of_ae (s := C) (hg m).2.2
  have ht := ae_restrict_of_ae (s := C) (hg n).2.2
  rw [← he m n] at ht
  obtain ⟨V₀, hV₀, ⟨W', hW', hsameW⟩, V, hV, hsameV⟩ :=
    exists_mem_of_ae_of_measure_ne_zero hpos (hs.and ht)
  have hlo : V₀.loop = W.loop := hV₀
  have hsame := sameSystem_consistent (hg m).1 (sameSystem_refl _) hW' hW
    (hsameW.1.symm.trans hlo)
  exact ⟨V, hV, sameWall_trans (sameWall_symm (sameWall_trans hsameW hsame)) hsameV⟩

end CriticalFK.P208
