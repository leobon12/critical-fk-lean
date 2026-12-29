import CriticalFK.P706Walls
import CriticalFK.P203Walls
import CriticalFK.S43Statements
import IGBlueprint.Lib.N22_1AeMapSourceSigma

/-! Transfer of an unsigned enclosing loop through the actual preliminary coupling. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric IGBlueprint
open scoped Classical

namespace CriticalFK.P706
open S10
open ST3 (LoopCollection Occurrence occurrenceLoop)

/-- The component containing zero is a bounded disk and contains the stated ball. -/
def Encloses (Γ : LoopCollection) (r : ℝ) : Prop :=
  ∃ i : Occurrence Γ,
    pole ∉ closure (connectedComponentIn (occurrenceLoop i).traceᶜ (pt 0)) ∧
      pt '' closedBall (0 : ℂ) r ⊆ connectedComponentIn (occurrenceLoop i).traceᶜ (pt 0)

/-- The exact fractional-linear invariance supplied by S43. -/
def MobiusInvariant (ν : ProbabilityMeasure LoopCollection) : Prop :=
  ∀ a b c d : ℂ, a * d - b * c ≠ 0 → ∀ f : ST3.Sphere ≃ₜ ST3.Sphere,
    (∀ w : ℂ, c * w + d ≠ 0 → f (OnePoint.some w) =
      OnePoint.some ((a * w + b) / (c * w + d))) → ν.map (ST3.mapCollection f) = ν

theorem occurrence_wall {S : WallSystem} {Γ : LoopCollection} (he : Enumerates S Γ)
    (i : Occurrence Γ) : ∃ W, Occurs S W ∧ W.loop = occurrenceLoop i := by
  have hm : Γ.multiplicity i.val.1 ≠ 0 := Nat.ne_of_gt (Nat.zero_le i.val.2 |>.trans_lt i.property)
  have hne : {n | ∃ W, S n = some W ∧ W.loop = i.val.1.val}.Nonempty := by
    rw [← encard_ne_zero, ← he i.val.1]
    exact_mod_cast hm
  obtain ⟨n, W, hn, hW⟩ := hne
  exact ⟨W, ⟨n, hn⟩, hW⟩

theorem enclosure_wall {p : Bool} {S : WallSystem} {Γ : LoopCollection}
    (hv : ValidSystem p S) (he : Enumerates S Γ) {r : ℝ} (hr : 0 ≤ r)
    (h : Encloses Γ r) : ∃ W s, Occurs S W ∧ pole ∉ closure (W.side s) ∧
      pt '' closedBall (0 : ℂ) r ⊆ W.side s := by
  obtain ⟨i, hp, hi⟩ := h
  obtain ⟨W, hW, hWi⟩ := occurrence_wall he i
  have hvalid := (hv.1 W hW).1
  have h0 : pt 0 ∈ connectedComponentIn W.loop.traceᶜ (pt 0) := by
    rw [hWi]
    exact hi ⟨0, mem_closedBall_self hr, rfl⟩
  have hout : pt 0 ∈ W.loop.traceᶜ := connectedComponentIn_subset _ _ h0
  have hs := P209.wall_sides hvalid
  have heq : ∃ s : Side, connectedComponentIn W.loop.traceᶜ (pt 0) = W.side s := by
    rcases (hs.union ▸ hout : pt 0 ∈ W.left ∪ W.right) with hl | hr
    · exact ⟨.left, hs.compA hl⟩
    · exact ⟨.right, hs.symm.compA hr⟩
  obtain ⟨s, hside⟩ := heq
  rw [← hWi, hside] at hp hi
  exact ⟨W, s, hW, hp, hi⟩

/-- No particular enumeration or left-side root is assumed to be canonical. -/
theorem transfer_enclosure (hb : S10.U6_1b) (hh : S10.U6_1h)
    {ν : ProbabilityMeasure LoopCollection}
    (hlaw : (preliminaryLaw false).map (fun x : WallSample => unmarked x.2) =
      (ν : Measure LoopCollection))
    (henclose : ∀ m : ℕ, ∀ᵐ Γ ∂(ν : Measure LoopCollection), Encloses Γ m) :
    ∀ m : ℕ, ∀ᵐ J ∂auxiliaryLaw, ∃ W s,
      Occurs (walls false J) W ∧ pole ∉ closure (W.side s) ∧
        pt '' closedBall (0 : ℂ) m ⊆ W.side s := by
  intro m
  letI : IsProbabilityMeasure (preliminaryLaw false) := (hb false).1.1
  letI := P206.auxiliary_standardBorel
  letI := P206.wall_standardBorel
  letI : Nonempty WallSample := ⟨(reduceField commonPeriod 0, fun _ => none)⟩
  have hpre := ae_of_ae_map (hb false).1.2.2.2.1.aemeasurable
    (hlaw.symm ▸ henclose m)
  have hgood : ∀ᵐ x ∂preliminaryLaw false, ∃ W s,
      Occurs (walls false x.1) W ∧ pole ∉ closure (W.side s) ∧
        pt '' closedBall (0 : ℂ) m ⊆ W.side s := by
    filter_upwards [hpre, (hb false).1.2.2.1, (hh false).1.2.1] with x hx hv hs
    obtain ⟨W, s, hW, hp, hi⟩ := enclosure_wall hv.1 hv.2 (Nat.cast_nonneg m) hx
    obtain ⟨V, hV, hWV⟩ := hs.1 W hW
    rw [P208.sameWall_side hWV s] at hp hi
    exact ⟨V, s, hV, hp, hi⟩
  rw [← (hb false).1.2.1]
  exact Lib.N22_1.ae_map_pred_source_sigmaFinite measurable_fst hgood

/-- All measure-theoretic and wall-selection steps after the unsigned enclosure theorem. -/
theorem exhaustion_from_coupling (h6 : S10.P6_1)
    {ν : ProbabilityMeasure LoopCollection}
    (hlaw : (preliminaryLaw false).map (fun x : WallSample => unmarked x.2) =
      (ν : Measure LoopCollection))
    (henclose : ∀ m : ℕ, ∀ᵐ Γ ∂(ν : Measure LoopCollection), Encloses Γ m) :
    I01.WholeWallExhaustion :=
  exhaustion_of_ae_enclosure h6.2.1 (transfer_enclosure h6.1 h6.2.1 hlaw henclose)

#print axioms exhaustion_from_coupling
end CriticalFK.P706
