import CriticalFK.P1069Slits
import CriticalFK.P209Single
import CriticalFK.P209Sphere
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

/-! P1069: a locally constant function off a compact set is replaced near the set by a smooth one. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric LQGMetric
open IGBlueprint hiding Wall
namespace CriticalFK.P1069

/-- `m` is locally constant off `w`. -/
def LocConst (w : Set ℂ) (m : ℂ → ℝ) : Prop := ∀ z ∉ w, m =ᶠ[𝓝 z] fun _ => m z

theorem LocConst.harmonic {w : Set ℂ} {m : ℂ → ℝ} (hm : LocConst w m) {f : ℂ → ℝ} {C : Set ℂ}
    (hC : ∀ z ∈ C, z ∉ w ∧ f =ᶠ[𝓝 z] m) : Harmonic C f := by
  intro z hz
  obtain ⟨h1, h2⟩ := hC z hz
  exact (InnerProductSpace.harmonicAt_congr_nhds (h2.trans (hm z h1))).2 (InnerProductSpace.harmonicAt_const _)

theorem exists_smooth_mean {w : Set ℂ} (hw : IsCompact w) {m : ℂ → ℝ} (hm : LocConst w m) {B : ℝ}
    (hB : ∀ z, |m z| ≤ B) {s : ℝ} (hs : 0 < s) :
    ∃ f : ℂ → ℝ, smooth f ∧ tsupport f ⊆ wᶜ ∧ Integrable (fun z => ‖fderiv ℝ f z‖ ^ 2) ∧ (∀ z, |f z| ≤ B) ∧
      ∀ z ∉ thickening s w, f =ᶠ[𝓝 z] m := by
  have hs2 : 0 < s / 2 := by linarith
  let V : Window := ⟨thickening s w, isOpen_thickening⟩
  have hc : IsCompact (cthickening (s / 2) w) := hw.cthickening
  obtain ⟨χ, h01, h1⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (D := V) hc
    (cthickening_subset_thickening' hs (by linarith) w)
  have hwK : ∀ z ∈ w, ∀ᶠ y in 𝓝 z, χ y = 1 := fun z hz => by
    filter_upwards [isOpen_thickening.mem_nhds (self_subset_thickening hs2 w hz)] with y hy
    exact h1 (thickening_subset_cthickening _ _ hy)
  let f : ℂ → ℝ := fun z => (1 - χ z) * m z
  have hf0 : ∀ z ∈ w, f =ᶠ[𝓝 z] fun _ => 0 := fun z hz => by
    filter_upwards [hwK z hz] with y hy
    show (1 - χ y) * m y = 0
    rw [hy]; ring
  have hfs : smooth f := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ w
    · exact contDiffAt_const.congr_of_eventuallyEq (hf0 z hz)
    · exact (contDiff_const.sub χ.contDiff).contDiffAt.mul (contDiffAt_const.congr_of_eventuallyEq (hm z hz))
  have hfm : ∀ z ∉ tsupport (χ : ℂ → ℝ), f =ᶠ[𝓝 z] m := fun z hz => by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with y hy
    show (1 - χ y) * m y = m y
    rw [hy]
    show (1 - (0 : ℝ)) * m y = m y
    ring
  have hwt : w ⊆ tsupport (χ : ℂ → ℝ) := fun z hz => subset_tsupport _ (by
    show χ z ≠ 0
    rw [(hwK z hz).self_of_nhds]; exact one_ne_zero)
  refine ⟨f, hfs, fun z hz hzw => (notMem_tsupport_iff_eventuallyEq.2 (hf0 z hzw)) hz, ?_, fun z => ?_, fun z hz =>
    hfm z fun h => hz (χ.tsupport_subset h)⟩
  · have hcd : Continuous fun z => ‖fderiv ℝ f z‖ ^ 2 :=
      ((hfs.continuous_fderiv (by simp)).norm.pow 2)
    refine hcd.integrable_of_hasCompactSupport (HasCompactSupport.intro χ.hasCompactSupport.isCompact fun z hz => ?_)
    have h2 : f =ᶠ[𝓝 z] fun _ => m z := (hfm z hz).trans (hm z fun h => hz (hwt h))
    rw [h2.fderiv_eq]
    simp
  · show |(1 - χ z) * m z| ≤ B
    rw [abs_mul, abs_of_nonneg (by linarith [(h01 z).2])]
    have h3 := hB z
    nlinarith [(h01 z).1, (h01 z).2, abs_nonneg (m z)]

#print axioms exists_smooth_mean
end CriticalFK.P1069
