import CriticalFK.P90Strip
import CriticalFK.S04DefsLimits
import MoT.Sk03JoinD
import MoT.S03S2F
import CriticalFK.P53BoundaryWeyl
import IGBlueprint.Lib.N76_1VagueReader

/-! P130: the chosen critical boundary measure is a measurable map of the field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P130
open CriticalFK.S04

theorem boundaryBelow_fin {γ : ℝ} (hγ : γ < 2) {U : Window} (I : Set ℝ) (h : Fld U) {k : Set ℝ} (hk : IsCompact k)
    (hkI : k ⊆ I) : boundaryBelow γ I h k < ⊤ := by
  have h1 : (ENNReal.ofReal (gap γ))⁻¹ < ⊤ := ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 (sub_pos.2 hγ))
  refine ENNReal.mul_lt_top h1 ?_
  unfold edgeLen
  split_ifs with H
  · exact H.choose_spec.2.1 k hk hkI
  · simp

theorem near_lt (n : ℕ) : S01.nearParameter n < 2 := by
  unfold S01.nearParameter
  have : (0 : ℝ) < n + 1 := by positivity
  first | linarith [one_div_pos.2 this] | (norm_num; positivity)

theorem limit_iff {U : Window} {I : Set ℝ} (a : ℕ → ℕ) (h : Fld U) (μ : Measure ℝ) :
    BoundarySequenceLimit I (fun n => S01.nearParameter (a n)) h μ ↔
      Lib.N76_1VagueLocal.LocalVague I (fun n => boundaryBelow (S01.nearParameter (a n)) I h) μ :=
  ⟨fun H => ⟨H.1, fun k hkI hk => H.2.1 k hk hkI, fun k hkI hk => Eventually.of_forall fun n =>
      boundaryBelow_fin (near_lt (a n)) I h hk hkI, H.2.2⟩,
    fun H => ⟨H.1, fun k hk hkI => H.2.1 k hkI hk, H.2.2.2⟩⟩

/-- The same proof as in P101. -/
theorem measurable_boundaryCritical {U : Window} {I : Set ℝ} (hI : FlatEdge U I) :
    Measurable (boundaryCritical U I) := by
  have hm := fun n => P53.measurable_boundaryBelow (S01.nearParameter (boundarySubsequence n)) hI
  have hint : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ I → ∀ n, Measurable fun h : Fld U =>
      ∫ z, f z ∂boundaryBelow (S01.nearParameter (boundarySubsequence n)) I h := fun f hf _ _ n =>
    (hf.measurable.stronglyMeasurable.integral_kernel
      (κ := (⟨_, hm n⟩ : Kernel (Fld U) ℝ))).measurable
  have e : boundaryCritical U I = fun h => if H : ∃ μ, Lib.N76_1VagueLocal.LocalVague I
      (fun n => boundaryBelow (S01.nearParameter (boundarySubsequence n)) I h) μ then H.choose else 0 := by
    funext h
    unfold boundaryCritical
    have e' : BoundarySequenceLimit I (fun n => S01.nearParameter (boundarySubsequence n)) h =
      Lib.N76_1VagueLocal.LocalVague I (fun n => boundaryBelow (S01.nearParameter (boundarySubsequence n)) I h) :=
      funext fun μ => propext (limit_iff _ h μ)
    simp only [e']
  rw [e]
  exact Lib.N76_1VagueReader.measurable_measure_choice hI.1 hm hint

end CriticalFK.P130
