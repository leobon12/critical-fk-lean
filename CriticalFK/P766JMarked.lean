import CriticalFK.P766JPath
import CriticalFK.P769
import CriticalFK.P770Select

/-! P766: the marked jump disks for the path of the jumps (`JumpMarked`), copy of `P770.jumpRead_ae` and `P770.full_input`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P766.J
open S44 P469 P770
open S07 (branchPath branchJumpPayload branchJumpKernel IsJump sideJump signedInputLaw CornerPath)

/-- `P769.rooted_payload_of` with the times of the children from `JumpLengths`. -/
theorem payload_J (h1 : Q15_children) (h2 : JumpLengths) (h3 : Q15_roots) :
    ForSplits fun z => ∀ᵐ w ∂signedInputLaw z 0,
      ∀ s σ j v ch, IsChildOf w.1 (bR w) s (duoOf 0 w) σ j →
        cell s (duoOf 0 w) σ = some v → (bR w).exploration.offspring j = some ch →
        ∀ f : S05.D → ℝ≥0∞, S05.RootInvariant 2 f →
          branchJumpPayload (bR w) (ch.time, side7 s) f = f (rootedDisk v.duo.1 (decide (Even σ.length))) := by
  intro r hr
  filter_upwards [h1 0 r hr, h2 0 r hr, h3.1 0 r hr] with u hc hl hroot
  filter_upwards [hc, hl, hroot] with w hc hl hroot
  have hu : ∀ j k ch ch', (bR w).exploration.offspring j = some ch → (bR w).exploration.offspring k = some ch' → ch.time = ch'.time →
      ch.side = ch'.side → j = k := fun _ _ _ _ hj hk ht hs => child_time_side_injective (b := bR w) hc
    (fun s => (hl.2.1 s).1) (fun s => (hl.2.1 s).2.2) (fun s σ j ch h hj => (hl.2.2 s σ j ch h hj).1) hj hk ht hs
  intro s σ j v ch hc hv hj f hf
  rw [payload_of_unique hj ((toBool_side7 s).trans (child_side hc hj).symm)
    (fun k ch' hk ht hs => hu k j ch' ch hk hj ht hs) f]
  exact hroot s σ j v ch hc hv hj f hf

/-- What is read at a jump `(t, a)`: address of the bead, disk in it, size. -/
def JumpRead (w : DiskInput) : Prop :=
  ∀ t a, IsJump (branchPath (bR w)) (t, a) →
    ∃ σ v, addressAt (nestLens (ofSide7 a) (duoOf 0 w), (t : ℝ)) = some σ ∧
      cell (ofSide7 a) (duoOf 0 w) σ = some v ∧
      (∀ f : S05.D → ℝ≥0∞, S05.RootInvariant 2 f →
        branchJumpPayload (bR w) (t, a) f = f (rootedDisk v.duo.1 (decide (Even σ.length)))) ∧
      |sideJump (branchPath (bR w)) a t| =
        (cellLens (ofSide7 a) (nestLens (ofSide7 a) (duoOf 0 w)) σ).1 +
        (cellLens (ofSide7 a) (nestLens (ofSide7 a) (duoOf 0 w)) σ).2

theorem jumpRead_ae (hJ : JumpLengths) (hL : Q14_link) (hB : Q14_beads) (hF : Q14_family) (hScale : Q14_scale)
    (h12 : S42.Q12_pair) (hC : Q15_children) (hR : Q15_roots) :
    ForSplits fun z => ∀ᵐ w ∂signedInputLaw z 0, FitsNests (duoNests (duoOf 0 w)) (branchPath (bR w)) ∧ JumpRead w := by
  intro s hs
  filter_upwards [jump_law hJ hL hB hF hScale h12 s hs, cells_present_forSplits hL hB hF h12 hScale 0 s hs, payload_J hC hJ hR s hs,
    hC 0 s hs, hJ 0 s hs] with u hd hcell hpay hch hlen
  filter_upwards [hd.2.2, hcell, hpay, hch, hlen] with w hfits hcell hpay hch hlen
  refine ⟨hfits, fun t a hj => ?_⟩
  obtain ⟨a0, T, h0, hF, hS, hT, hlife, -⟩ := hfits
  obtain ⟨σ, p, hσ, hσp, hf⟩ := corner_jump_is_discovery (h0 a) (hF a) (hS a) (hT a) hlife hj
  have hb : (bead (ofSide7 a) (duoOf 0 w) σ).isSome := by
    cases hb : bead (ofSide7 a) (duoOf 0 w) σ with
    | none => simp [duoNests, nestLens, hσ, hb] at hσp
    | some v => rfl
  have hc := hcell (ofSide7 a) σ hσ hb
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hc
  obtain ⟨j, hj', -⟩ := hch.1 (ofSide7 a) σ hc
  have hj2 := hj'
  obtain ⟨v', ch, -, hoff, -⟩ := hj2
  have ht : ch.time = t := NNReal.coe_injective (((hlen.2.2 _ σ j ch hj' hoff).1).trans hf)
  refine ⟨σ, v, ?_, hv, fun f hfi => ?_, ?_⟩
  · rw [← hf]
    exact addressAt_discovery (hF a) (hT a) hσ hσp
  · have := hpay (ofSide7 a) σ j v ch hj' hv hoff f hfi
    rwa [ht, side7_ofSide7] at this
  · have := traces_jump_abs (hF a) (hT a) (ofSide7 a) hσ hσp
    rwa [trunkPath_jump, hf, Real.toNNReal_coe] at this

/-- The field samples, for one split. -/
theorem full_input {z : ℝ × ℝ} (hcell : RootedCellLaw 0 z) (hread : HasReader 0 z)
    (hjump : ∀ᵐ w ∂signedInputLaw z 0,
      FitsNests (duoNests (duoOf 0 w)) (branchPath (bR w)) ∧ JumpRead w) :
    S07.FullMarkedLaw (signedInputLaw z 0) bR := by
  obtain ⟨m, D, hm, hD, hr⟩ := hread
  intro n pick hp hi f hf hfi hf1 A hA hj
  let N : DiskInput → SideNests := fun w s => nestLens s (duoOf 0 w)
  have hN : AEMeasurable N (signedInputLaw z 0) := by
    refine ⟨fun w s => m w (side7 s),
      measurable_pi_iff.2 fun s => (measurable_pi_apply (side7 s)).comp hm, ?_⟩
    filter_upwards [hr] with w hw
    funext s
    rw [← hw.1]
    simp only [N, duoNests, ofSide7_side7]
  have hgood : ∀ᵐ w ∂signedInputLaw z 0,
      D (fun a => N w (ofSide7 a)) = branchPath (bR w) ∧ JumpRead w := by
    filter_upwards [hr, hjump] with w h1 h2
    exact ⟨h1.2.symm.trans (decodeNests_eq h2.1), h2.2⟩
  refine setLIntegral_eq_of_partition (ι := Fin n → Side × List ℕ)
    (B := fun addr => N ⁻¹' Cell D A pick addr)
    (fun addr => hN.nullMeasurableSet_preimage (measurableSet_cell hD hA hp addr))
    (fun a b hab => (cell_disjoint hab).preimage N) ?_ fun addr => ?_
  · refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [hgood] with w ⟨h1, h2⟩
    simp only [mem_preimage, mem_iUnion, Cell, mem_ofPred_eq, h1]
    refine ⟨fun h => ?_, fun ⟨_, h, _⟩ => h⟩
    choose σ v hσ _ _ _ using fun i => h2 _ _ (hj _ h i)
    exact ⟨fun i => (ofSide7 (pick _ i).2, σ i), h, fun i => ⟨rfl, hσ i⟩⟩
  · by_cases hne : (Cell D A pick addr).Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.1 hne]; simp
    obtain ⟨N0, hN0⟩ := hne
    obtain ⟨ha1, ha2⟩ := cell_addr hi hN0
    have hB := measurableSet_cell hD hA hp addr
    have hnull : NullMeasurableSet (N ⁻¹' Cell D A pick addr) (signedInputLaw z 0) :=
      hN.nullMeasurableSet_preimage hB
    have key := hcell n addr ha1 ha2 f hf hfi hf1 ((Cell D A pick addr).indicator 1)
      (measurable_one.indicator hB)
    rw [← lintegral_indicator₀ hnull, ← lintegral_indicator₀ hnull]
    refine Eq.trans (lintegral_congr_ae ?_) (key.trans (lintegral_congr_ae ?_))
    all_goals
      filter_upwards [hgood] with w ⟨h1, h2⟩
      by_cases hw : N w ∈ Cell D A pick addr
      swap
      · have hw' : (fun s => nestLens s (duoOf 0 w)) ∉ Cell D A pick addr := hw
        simp only [indicator_apply, mem_preimage, hw, hw', ite_false, zero_mul]
      have hw' : (fun s => nestLens s (duoOf 0 w)) ∈ Cell D A pick addr := hw
      simp only [indicator_apply, mem_preimage, hw, hw', ite_true, Pi.one_apply, one_mul]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hA' := hw.1
      have hsel := hw.2 i
      rw [h1] at hA' hsel
      obtain ⟨σ, v, hσ, hv, hpay, hsize⟩ := h2 _ _ (hj _ hA' i)
      rw [hsel.1] at hσ hv hsize
      obtain rfl : σ = (addr i).2 := Option.some.inj (hσ.symm.trans hsel.2)
      rw [hv]
      simp only [Option.elim_some]
    · exact hpay (f i) (hfi i)
    · unfold branchJumpKernel
      rw [hsize]

theorem jumpMarked_of (hJ : JumpLengths) (hL : Q14_link) (hB : Q14_beads) (hF : Q14_family) (hScale : Q14_scale)
    (h12 : S42.Q12_pair) (hCells : Q14_cells) (hC : Q15_children) (hR : Q15_roots) : JumpMarked := by
  intro s hs
  filter_upwards [P769.Gap6_of hL hB hF hScale h12 hCells hR 0 s hs, reader_forSplits hL hB hF h12 hScale 0 s hs,
    jumpRead_ae hJ hL hB hF hScale h12 hC hR s hs] with u hc hr hj
  exact full_input hc hr hj

end CriticalFK.P766.J

#print axioms CriticalFK.P766.J.jumpMarked_of
