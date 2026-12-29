import CriticalFK.P495LoopTransport
import CriticalFK.P495ClosedLoops
import CriticalFK.P495PairLimits

/-! P495: a fixed disk tolerance transfers all loops eventually, uniformly in the boundary root. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P495
open S48 S09 S08 ST3

theorem loops_tolerance_along {r : CutRecord} (hr : RecordGood r) (side : Bool)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {x : ℕ → FiniteMarked}
    (hsize : ∀ j, (x j).1.1 = n j) {c : ℕ → P191.CutCode}
    (hnear : ∀ ε > 0, ∀ᶠ j in atTop, PairNear ε (n j) (c j) (recordPair r))
    (H : Sphere ≃ₜ Sphere)
    (hS : H '' closedDisc = closure (sideDomain r.1.2.2.1 (recordSide r side)))
    (b : Occurrence (r.2.2.2 side) ≃
      {i : Occurrence r.1.2.1 // occurrenceLoop i ≠ r.1.2.2.1 ∧
        (occurrenceLoop i).trace ⊆ closure (sideDomain r.1.2.2.1 (recordSide r side))})
    (hb : ∀ i, occurrenceLoop (b i).val = (occurrenceLoop i).map H ∧
      intrinsicLength r.1.1 (occurrenceLoop (b i).val) =
        r.2.1.1.1 * cutLength (sideDisk (recordPair r) side 0).1.1 (occurrenceLoop i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ j in atTop, ∀ (u : ℝ) (t : ST1.Flag (x j).1.1) (e), CutDarts (x j) t (c j) e →
      ∀ (F : Frame (codeDisk (c j) side)) (G : Source (x j).1 ≃ₜ Sphere)
        (η : SourceLoop (x j).1 → ParametrizedLoop), Collar (x j) (c j) e side F G η →
        LoopsNear δ ∅ F (sideDisk (recordPair r) side u) →
        SideLoopsNear ε (x j) r.1.2.1 r.1.2.2.1 (intrinsicLength r.1.1)
          (closure (sideDomain r.1.2.2.1 (recordSide r side))) (G.trans H) (postTour H η) := by
  have hs : 0 < r.2.1.1.1 := hr.valid.1.1
  obtain ⟨a, ha, hm⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous H.continuous) (ε / 2) (half_pos hε)
  let ρ := a / 2
  have hρ : 0 < ρ := half_pos ha
  obtain ⟨K, hK, hlen⟩ := lengths_bounded_on_large (sideDisk (recordPair r) side 0) hρ
  let δ := min (a / 8) (ε / (4 * (r.2.1.1.1 + 1)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδa : δ ≤ a / 8 := min_le_left _ _
  have hδe : δ ≤ ε / (4 * (r.2.1.1.1 + 1)) := min_le_right _ _
  have hse : r.2.1.1.1 * δ < ε := by
    have hd := (le_div_iff₀ (show 0 < 4 * (r.2.1.1.1 + 1) by positivity)).mp hδe
    nlinarith
  have hp := pair_perimeter_limit hnear side
  have hp' : Tendsto (fun j => (codeDisk (c j) side).1 / S03.B (n j) * δ +
      |(codeDisk (c j) side).1 / S03.B (n j) - r.2.1.1.1| * K)
      atTop (𝓝 (r.2.1.1.1 * δ)) := by
    simpa only [recordPair, sub_self, abs_zero, zero_mul, add_zero] using
      (hp.mul_const δ).add (((hp.sub_const r.2.1.1.1).abs).mul_const K)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hp'.eventually (gt_mem_nhds hse),
    (pair_perimeter_top hn hs hnear side).eventually (eventually_ge_atTop 1),
    hn.eventually (eventually_ge_atTop 2)] with j hj hk hnj u t e hcut F G η hc hloops
  apply collar_loops_transfer hcut hc H hS b (s := r.2.1.1.1)
    (y := sideDisk (recordPair r) side u) hb hδ hρ hε hloops hlen (by omega)
  · rw [hsize j]
    exact (P70.units_positive (n j) hnj).1
  · rwa [hsize j]
  · intro z w hzw
    exact hm (hzw.trans (by dsimp [ρ]; linarith))

#print axioms loops_tolerance_along
end CriticalFK.P495
