import CriticalFK.P1098Interfaces
import CriticalFK.P1098Probe
import CriticalFK.P1098Witness

/-! Three independent obligations for the ordinary-side construction.
Gap2 is an implication using arbitrary data of the first interface, and
Gap3 uses arbitrary data of the second; neither needs another proof. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1098
open P1020

/-- Build OrdinarySide on a standard Borel joint field/chord carrier.
Use P25.std (P25Std.lean) at (0,2λ), height λ, orientation 1: weights 0,0.
P25.ker_char (P25JoKer.lean) and P25.mn_spec give the chord mean.
Then reveal the discarded side using Gaussian independence on disjoint
domains; the retained full mean is a distribution, not just the constant.
N7_3ActiveStep.full_ray_pocket_ext gives the incident right-side geometry. -/
def Gap1 : Prop := Nonempty OrdinarySide

/-- Given an OrdinarySide law, compose its conditional kernel with the
COMPLETE StepRecord, retaining chart and excess in the new record.
Disintegrate the standard Borel carrier given its field; normalize the
restricted input by the random chart, sign, and harmonic excess.
Use FullRecordOn.cond, characteristic-function uniqueness (P25Ker.lean),
and the full ordinary mean to prove the new full identity. Reveal all of
the field on failure (P801.fullRecord_reveal). Endpoint uses OrdinarySide.ray. -/
def Gap2 : Prop := ∀ (_C : OrdinarySide) (D : DiskSample) (S : StepRecord D),
  ∃ (E : Extension D) (N : PlanarSide E.disk),
    N.G = E.π ⁻¹' S.G ∧ Measurable[N.record, S.record] E.π

/-- Transport a PlanarSide to a fixed chart of its parent, preserving G.
Use P25.exists_chart (P25Chart.lean), pull back g minus the boundary
constant, and set B to the complement of the pulled-back open domain.
Adapt P25.condLaw/lset (P25TransferSet.lean): greenCov_subdomain_transport
and recorded exponential cancellation give the full conditional law.
Conformal transport preserves harmonicity, simple connectivity and contact. -/
def Gap3 : Prop := ∀ (D : DiskSample) (N : PlanarSide D),
  ∃ M : OpenSide D, M.G = N.G

/-- The exact P1020 target follows from the three independent interfaces
and the proved deterministic rational-probe selection. -/
theorem Gap3_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) : P1020.Gap3 := by
  intro D S hS
  obtain ⟨C⟩ := h1
  obtain ⟨E, N, hN, _⟩ := h2 C D S
  obtain ⟨M, hM⟩ := h3 E.disk N
  have hpos : 0 < E.disk.P M.G := by
    rw [hM]
    exact E.positive_success S N hN hS
  obtain ⟨L, hL⟩ := sideProbe_of_openSide E.disk M hpos
  exact ⟨E.disk, L, hL⟩

#print axioms Gap3_plan
end CriticalFK.P1098
