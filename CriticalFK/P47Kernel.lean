import CriticalFK.S01StatementsLimit
import Mathlib.Probability.Kernel.WithDensity

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P47

/-- A common measurable exhaustion by finite pieces makes a random measure
an s-finite kernel, including at samples outside any probability-one event. -/
theorem kernel_sfinite_of_exhaustion {Ω X : Type} [MeasurableSpace Ω]
    [MeasurableSpace X] (M : Ω → Measure X) (hM : Measurable M)
    (D : ℕ → Set X) (hD : ∀ n, MeasurableSet (D n))
    (hd : Pairwise (Function.onFun Disjoint D))
    (h0 : ∀ ω, M ω (⋃ n, D n)ᶜ = 0)
    (hf : ∀ ω n, M ω (D n) < ⊤) :
    IsSFiniteKernel (⟨M, hM⟩ : Kernel Ω X) := by
  let κ₀ : Kernel Ω X := ⟨M, hM⟩
  let A : ℕ × ℕ → Set Ω := fun p => {ω | M ω (D p.1) ∈ Ico (p.2 : ℝ≥0∞) (p.2 + 1)}
  have hA : ∀ p, MeasurableSet (A p) := fun p =>
    (Measure.measurable_coe (hD p.1)).comp hM measurableSet_Ico
  let κ₁ : ℕ × ℕ → Kernel Ω X := fun p =>
    Kernel.piecewise (hA p) (κ₀.restrict (hD p.1)) 0
  have hκ : ∀ p, IsFiniteKernel (κ₁ p) := fun p => by
    refine ⟨⟨p.2 + 1, by finiteness, fun ω => ?_⟩⟩
    simp only [κ₁, Kernel.piecewise_apply]
    split_ifs with hh
    · rw [Kernel.restrict_apply, Measure.restrict_apply_univ]
      exact hh.2.le
    · simp
  have he : Kernel.sum κ₁ = κ₀ := by
    ext ω s hs
    rw [Kernel.sum_apply' _ _ hs, ENNReal.tsum_prod']
    have e1 : ∀ n, ∑' j, κ₁ (n, j) ω s = M ω (s ∩ D n) := fun n => by
      set c := M ω (D n)
      have hcf : c ≠ ⊤ := (hf ω n).ne
      have key : ∀ j : ℕ, ω ∈ A (n, j) ↔ j = ⌊c.toNNReal⌋₊ := fun j => by
        show c ∈ Ico (j : ℝ≥0∞) (j + 1) ↔ _
        rw [eq_comm, Nat.floor_eq_iff (zero_le)]
        conv_lhs => rw [← ENNReal.coe_toNNReal hcf]
        rw [mem_Ico]
        norm_cast
      rw [tsum_eq_single ⌊c.toNNReal⌋₊]
      · simp only [κ₁, Kernel.piecewise_apply, ite_eq_left ((key _).2 rfl)]
        rw [Kernel.restrict_apply, Measure.restrict_apply hs]
        rfl
      · intro j hj
        simp only [κ₁, Kernel.piecewise_apply,
          ite_eq_right (fun hh => hj ((key j).1 hh))]
        simp
    simp only [e1]
    rw [← measure_iUnion (fun a b hab => (hd hab).mono inter_subset_right inter_subset_right)
      (fun n => hs.inter (hD n)), ← inter_iUnion]
    change M ω (s ∩ ⋃ n, D n) = M ω s
    refine le_antisymm (measure_mono inter_subset_left) ?_
    calc M ω s ≤ M ω (s ∩ (⋃ n, D n) ∪ (⋃ n, D n)ᶜ) :=
          measure_mono (by intro x hx; by_cases h : x ∈ ⋃ n, D n <;> simp_all)
      _ ≤ M ω (s ∩ ⋃ n, D n) + M ω (⋃ n, D n)ᶜ := measure_union_le _ _
      _ = M ω (s ∩ ⋃ n, D n) := by rw [h0, add_zero]
  change IsSFiniteKernel κ₀
  rw [← he]
  letI := hκ
  infer_instance

open S01

theorem criticalChaos_local {U : Window} (h : Fld U) : LocalMeasure U (criticalChaos h) := by
  unfold criticalChaos
  split_ifs with H
  · exact H.choose_spec.1
  · exact ⟨by simp, fun _ _ _ => by simp⟩

def annulus (n : ℕ) : Set ℂ :=
  {z | ((n : ℝ) + 1)⁻¹ ≤ ‖z‖} ∩ Metric.closedBall 0 ((n : ℝ) + 1)

theorem annulus_compact (n : ℕ) : IsCompact (annulus n) :=
  (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_norm)

theorem annulus_subset (n : ℕ) : annulus n ⊆ points deletedPlane := by
  intro z hz
  change z ∈ interior ({0}ᶜ : Set ℂ)
  rw [isOpen_compl_singleton.interior_eq]
  change z ≠ 0
  intro h
  have hn : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
  simpa [h] using hn.trans_le hz.1

theorem annulus_union : (⋃ n, annulus n) = points deletedPlane := by
  apply Subset.antisymm (iUnion_subset annulus_subset)
  intro z hz
  change z ∈ interior ({0}ᶜ : Set ℂ) at hz
  rw [isOpen_compl_singleton.interior_eq] at hz
  change z ≠ 0 at hz
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
  obtain ⟨n, hn⟩ := exists_nat_gt (max ‖z‖ ‖z‖⁻¹)
  refine mem_iUnion.mpr ⟨n, ?_, ?_⟩
  · apply (inv_le_comm₀ (by positivity) hz').mpr
    exact (le_max_right _ _).trans (by linarith)
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact (le_max_left _ _).trans (by linarith)

theorem lateralKernel_sfinite (hm : Measurable lateralCritical) :
    IsSFiniteKernel (⟨lateralCritical, hm⟩ : Kernel ShapeSample ℂ) := by
  apply kernel_sfinite_of_exhaustion lateralCritical hm (disjointed annulus)
    (MeasurableSet.disjointed (fun n => (annulus_compact n).measurableSet))
    (disjoint_disjointed annulus)
  · intro ω
    rw [iUnion_disjointed, annulus_union]
    exact (criticalChaos_local _).1
  · intro ω n
    exact (measure_mono (disjointed_subset _ _)).trans_lt
      ((criticalChaos_local _).2 _ (annulus_compact n) (annulus_subset n))

end CriticalFK.P47
