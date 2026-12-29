import CriticalFK.F06Tubes
import CriticalFK.F06EmbeddedDisk

/-! # Disjoint chart disks inside prescribed vertex neighborhoods -/

namespace CriticalFK.F06

open Set Function Metric Topology Filter

theorem small_chart_disk {Y : Type*} [TopologicalSpace Y] {ψ : ℂ → Y}
    (hψ : Continuous ψ) {U : Set Y} (hU : IsOpen U) (hp : ψ 0 ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ψ '' closedBall 0 r ⊆ U := by
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1
    ((hU.preimage hψ).mem_nhds hp)
  exact ⟨r, hr, image_subset_iff.2 hsub⟩

/-- Each chart is centered at one of the finitely many distinct vertices. Its radius
can be chosen so that the closed vertex disks are disjoint and obey all prescribed
open constraints. -/
theorem finite_chart_disks {Y V : Type*} [TopologicalSpace Y] [T1Space Y]
    [NormalSpace Y] [Finite V] (ψ : V → ℂ → Y) (hψ : ∀ v, Continuous (ψ v))
    (hi : Injective (fun v => ψ v 0)) (O : V → Set Y)
    (hO : ∀ v, IsOpen (O v)) (hp : ∀ v, ψ v 0 ∈ O v) :
    ∃ r : V → ℝ, (∀ v, 0 < r v ∧ ψ v '' closedBall 0 (r v) ⊆ O v) ∧
      Pairwise (fun v w => Disjoint (ψ v '' closedBall 0 (r v))
        (ψ w '' closedBall 0 (r w))) := by
  classical
  obtain ⟨U, hU, hUU⟩ := finite_open_tubes (fun v => {ψ v 0}) O
    (fun _ => isClosed_singleton) hO (fun v => singleton_subset_iff.2 (hp v))
    isOpen_empty (fun v w hvw x hx => (hvw (hi (hx.1.symm.trans hx.2))).elim)
  choose r hr hsub using fun v => small_chart_disk (hψ v) (hU v).1
    ((hU v).2.1 rfl)
  refine ⟨r, fun v => ⟨hr v, (hsub v).trans (hU v).2.2⟩, ?_⟩
  intro v w hvw
  exact disjoint_left.2 fun x hx hy => hUU v w hvw ⟨hsub v hx,hsub w hy⟩

theorem embedded_closedBall_compl_nonempty {Y : Type*} {ψ : ℂ → Y}
    (hi : Injective ψ) {r : ℝ} (hr : 0 ≤ r) :
    (ψ '' closedBall 0 r)ᶜ.Nonempty := by
  refine ⟨ψ ((r+1 : ℝ) : ℂ), ?_⟩
  rintro ⟨z,hz,he⟩
  have hz' : z = ((r+1 : ℝ) : ℂ) := hi he
  rw [hz', mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hz
  linarith

end CriticalFK.F06
