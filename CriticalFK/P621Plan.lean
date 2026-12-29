import CriticalFK.P621PairDefs

/-! P621: independent obligations for the marked-disk inverse and the pair law. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P621
open S49
open ST3 (LoopCollection)

/-- Construct a common Borel full set of canonical strip states.
Use MoT.S15O1.field_unique off the mark and MoT.S24N1D.top_rigid
(S24N1DA.lean). At zero drift use MoT.S04L2.ae_condPosLaw
(S04L2B.lean), not ae_top.
P607Charts supplies the disk charts; P91Unif supplies inverse labels.
Build an intrinsic Borel set, not separate sets for each perimeter.
The inverse itself is proved in P621Disk. -/
def Gap1 : Prop := Nonempty DiskChart

/-- The second strip end has independent uniform length coordinate.
Apply critical boundary marking (P430.disk_limit) to invariant observables,
using P430.exists_onBead (P430Geo.lean) and P601 chart/label covariance.
Include measurability of the code via P91's arc kernels and E1_chart.
This is a forward-law identity, independent of injectivity. -/
def Gap2 : Prop := ∀ l : ℝ, 0 < l →
  AEMeasurable diskCode (markedDisk 2 l) ∧
  (markedDisk 2 l).map diskCode = S08.phaseLaw.prod (discLaw 2 l)

/-- Sample two independent uniform fractions: the root and the other end.
Apply E5_disk after moveRoot; transport nested loops by the resulting disk
automorphism. P601.move_centered and E1_marks give root invariance;
S43.NestedDisk gives the independent decoration law. The area mark is
integrated out, giving areaWeightedDisk. -/
def Gap3 : Prop := E5_disk → E1_marks → S43.NestedDisk →
  ∃ K : Kernel Core SideSample, SideKernelSpec K

/-- Apply the two side kernels independently to a cut record.
Use PairLaw to identify the core marginal, E3_area for total area,
and Haar invariance on R/Z for fract(-(u1+u2)). This is solely kernel
composition and Fubini; no disk reconstruction or normalization. -/
def Gap4 : Prop := E3_area → ∀ K : Kernel Core SideSample, SideKernelSpec K →
  ∀ J, SphereCut J → PairLaw (1 / Real.pi ^ 2) J →
    ∃ L : Measure (Rec deletedPlane × RawPair), RawLift J L

/-- Restrict an unnormalized coupling to total area in [1,e] and scale.
Use P230.diskState_shift, MoT.S08J.chg_shift, and the finite-measure
scaling formulas to prove SideOf at the new area. Push the coupling
through (r,x) ↦ (r,normalizePair x); retain r to recover the scaling
coordinate and transfer the almost-everywhere relation. -/
def Gap5 : Prop := ∀ J L, RawLift J L →
  ∃ Q : Measure (Rec deletedPlane × S08.QuantumPair × (Bool → LoopCollection)),
    Q.map Prod.fst = J.restrict {r | areaOf r ∈ Icc 1 (Real.exp 1)} ∧
    Q.map Prod.snd = ((rawPairLaw (1 / Real.pi ^ 2)).restrict rawWindow).map normalizePair ∧
    ∀ᵐ x ∂Q, PairOf x.1 x.2.1 x.2.2

/-- Scale both disks using P230.criticalDisk_resc in P230Law.lean,
with P430.disk_limit supplying its L4_4_limit hypothesis.
The two area biases contribute l^4, cancelling l^-5 down to dl/l.
The [1,e] total-area window then has mass 1/2 in that coordinate.
Compare with S08.unitPairWeight and S49Checks.constant_value; decoration
and phase are untouched. -/
def Gap6 : Prop :=
  ((rawPairLaw (1 / Real.pi ^ 2)).restrict rawWindow).map normalizePair =
    S08.decoratedPairLaw (S08.homogeneousPairLaw 2 S08.criticalPalmConstant) nest

theorem E5_disk_plan (h1 : Gap1) (h2 : Gap2) : CriticalFK.S49.E5_disk :=
  disk_of_chart h1.some h2

theorem E5_pair_plan (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) (h6 : Gap6)
    (hd : CriticalFK.S49.E5_disk) (ha : CriticalFK.S49.E3_area)
    (hm : CriticalFK.S49.E1_marks) (hn : CriticalFK.S43.NestedDisk)
    (hp : CriticalFK.S08.P5_9e) : CriticalFK.S49.E5_pair := by
  intro J hJ hpair
  obtain ⟨K, hK⟩ := h3 hd hm hn
  obtain ⟨L, hL⟩ := h4 ha K hK J hJ hpair
  obtain ⟨Q, hQ1, hQ2, hQ3⟩ := h5 J L hL
  refine ⟨Q, hQ1, ?_, hQ3⟩
  rw [hQ2, h6, hp.1 2 S08.criticalPalmConstant (Or.inr rfl) (by
    unfold S08.criticalPalmConstant
    positivity)]

#print axioms E5_disk_plan
#print axioms E5_pair_plan
end CriticalFK.P621
