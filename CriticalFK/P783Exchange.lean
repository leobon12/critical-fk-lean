import CriticalFK.P46ChartReads
import CriticalFK.P49ResamplingAlgebra
import CriticalFK.P49NormalizeMeasurable
import CriticalFK.P54Resampling

/-! P783: after one resampling of the three marks, the old marks are three
independent area samples of the new state. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical ProbabilityTheory
namespace CriticalFK.P783
open ST2

abbrev Marks := Fin 3 → Sphere

/-- Three fresh area marks of a state, as a kernel. -/
def marksK : Kernel State Marks where
  toFun s := threeAreaMarks (s.2 : Measure Sphere)
  measurable' := by
    have h := (Measure.measurable_map (Prod.snd : State × Marks → Marks) measurable_snd).comp
      P49.threeMarkKernel_measurable
    convert h using 1
    funext s
    change _ = ((threeAreaMarks (s.2 : Measure Sphere)).map (fun p => (s, p))).map Prod.snd
    rw [Measure.map_map measurable_snd measurable_prodMk_left]
    exact Measure.map_id.symm

instance marksK_markov : IsMarkovKernel marksK :=
  ⟨fun s => P49.threeAreaMarks_probability (s.2 : Measure Sphere)⟩

/-- The three old marks seen in the new state. -/
def oldMarks (p : Marks) : Marks := fun i => (normalizingMap p).symm (standardMarks i)

theorem measurable_oldAt (z : Sphere) :
    Measurable (fun p : Marks => (normalizingMap p).symm z) :=
  P49.measurable_normalizingMap_inverse.comp (measurable_id.prodMk measurable_const)

theorem measurable_oldMarks : Measurable oldMarks :=
  Measurable.of_eval fun i => measurable_oldAt (standardMarks i)

theorem marks_measurable {A : Type*} [MeasurableSpace A] {Ψ : (State × A) × Marks → ℝ≥0∞}
    (h : Measurable Ψ) : Measurable (fun x : State × A => ∫⁻ q, Ψ (x, q) ∂marksK x.1) :=
  h.lintegral_kernel_prod_right' (κ := marksK.comap Prod.fst measurable_fst)

theorem marks_measurable' {Ψ : State × Marks → ℝ≥0∞}
    (h : Measurable Ψ) : Measurable (fun s : State => ∫⁻ q, Ψ (s, q) ∂marksK s) :=
  h.lintegral_kernel_prod_right' (κ := marksK)

theorem stationary_lintegral (hr : S01.U2_4_Resampling) {h : State → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ s, h s ∂(Pcrit : Measure State) =
      ∫⁻ s, ∫⁻ r, h (resampledState s r) ∂marksK s ∂(Pcrit : Measure State) := by
  have hm : Measurable (fun x : State × Marks => h (resampledState x.1 x.2)) :=
    hh.comp P46.measurable_resampledState
  conv_lhs => rw [← hr.stationary]
  rw [resampledLaw, lintegral_map hh P46.measurable_resampledState, stateAndMarks,
    Measure.lintegral_bind P49.threeMarkKernel_measurable.aemeasurable hm.aemeasurable]
  exact lintegral_congr fun s => lintegral_map hm measurable_prodMk_left

theorem marks_distinct (hr : S01.U2_4_Resampling) :
    ∀ᵐ s ∂(Pcrit : Measure State), ∀ᵐ p ∂marksK s, DistinctMarks p := by
  filter_upwards [P54.critical_no_atoms_of hr] with s hs
  exact threeAreaMarks_distinct s.2 hs

theorem oldMarks_moved {p r : Marks} (hp : DistinctMarks p) (hr : DistinctMarks r) :
    oldMarks (fun i => (normalizingMap p).symm (r i)) =
      fun i => (normalizingMap r).symm (p i) := by
  funext i
  have h := P49.normalizingMap_trans hp hr
  unfold oldMarks
  rw [← h, ← (normalizingMap_spec hp).2 i]
  simp

/-- **Exchange of the old and the new marks.** -/
theorem exchange (hr : S01.U2_4_Resampling) {Ψ : State × Marks → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ s, ∫⁻ p, Ψ (resampledState s p, oldMarks p) ∂marksK s ∂(Pcrit : Measure State) =
      ∫⁻ s, ∫⁻ q, Ψ (s, q) ∂marksK s ∂(Pcrit : Measure State) := by
  have hm1 : Measurable (fun x : State × Marks => Ψ (resampledState x.1 x.2, oldMarks x.2)) :=
    hΨ.comp (P46.measurable_resampledState.prodMk (measurable_oldMarks.comp measurable_snd))
  rw [stationary_lintegral hr (marks_measurable' hm1), stationary_lintegral hr (marks_measurable' hΨ)]
  refine lintegral_congr_ae ?_
  filter_upwards [marks_distinct hr] with s hs
  have hmap (r : Marks) {h : Marks → ℝ≥0∞} (hh : Measurable h) :
      ∫⁻ p, h p ∂marksK (resampledState s r) =
        ∫⁻ p, h (fun i => (normalizingMap r).symm (p i)) ∂marksK s := by
    change ∫⁻ p, h p ∂threeAreaMarks ((resampledState s r).2 : Measure Sphere) = _
    rw [P49.resampledState_area, P49.threeAreaMarks_map]
    exact lintegral_map hh (Measurable.of_eval fun i =>
      (normalizingMap r).symm.continuous.measurable.comp (measurable_pi_apply i))
  have hc : Measurable (fun x : Marks × Marks =>
      Ψ (resampledState s x.1, fun i => (normalizingMap x.1).symm (x.2 i))) :=
    hΨ.comp ((P46.measurable_resampledState.comp (measurable_const.prodMk measurable_fst)).prodMk
      (Measurable.of_eval fun i => P49.measurable_normalizingMap_inverse.comp
        (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))))
  calc
    _ = ∫⁻ r, ∫⁻ p, Ψ (resampledState s p, fun i => (normalizingMap p).symm (r i))
          ∂marksK s ∂marksK s := by
      refine lintegral_congr_ae ?_
      filter_upwards [hs] with r hrd
      rw [hmap r (h := fun p => Ψ (resampledState (resampledState s r) p, oldMarks p))
        (hm1.comp measurable_prodMk_left)]
      refine lintegral_congr_ae ?_
      filter_upwards [hs] with p hpd
      rw [P49.resampledState_comp s hrd hpd, oldMarks_moved hrd hpd]
    _ = ∫⁻ p, ∫⁻ r, Ψ (resampledState s p, fun i => (normalizingMap p).symm (r i))
          ∂marksK s ∂marksK s :=
      lintegral_lintegral_swap (hc.comp measurable_swap).aemeasurable
    _ = _ := lintegral_congr fun p => (hmap p (hΨ.comp measurable_prodMk_left)).symm

#print axioms exchange
end CriticalFK.P783
