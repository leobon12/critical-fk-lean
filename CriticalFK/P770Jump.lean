import CriticalFK.P469PerimeterLaw
import CriticalFK.P469CellPresent
import CriticalFK.P469Payload
import CriticalFK.P469Meas
import CriticalFK.P463Chord

/-! At every jump of the length path: the address, the disk and the size of the jump. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P770
open S44 P469
open S07 (branchPath branchJumpPayload IsJump sideJump signedInputLaw)

theorem side7_ofSide7 (a : S07.Side) : side7 (ofSide7 a) = a := by
  cases a <;> simp [side7, ofSide7, Side.select]

/-- What is read at a jump `(t, a)`: address of the bead, disk in it, size. -/
def JumpRead (c : ℝ) (w : DiskInput) : Prop :=
  ∀ t a, IsJump (branchPath (branchInField w.1 c w.2)) (t, a) →
    ∃ σ v, addressAt (nestLens (ofSide7 a) (duoOf c w), (t : ℝ)) = some σ ∧
      cell (ofSide7 a) (duoOf c w) σ = some v ∧
      (∀ f : S05.D → ℝ≥0∞, S05.RootInvariant 2 f →
        branchJumpPayload (branchInField w.1 c w.2) (t, a) f =
          f (rootedDisk v.duo.1 (decide (Even σ.length)))) ∧
      |sideJump (branchPath (branchInField w.1 c w.2)) a t| =
        (cellLens (ofSide7 a) (nestLens (ofSide7 a) (duoOf c w)) σ).1 +
        (cellLens (ofSide7 a) (nestLens (ofSide7 a) (duoOf c w)) σ).2

theorem jumpRead_ae (hL : Q14_link) (hB : Q14_beads) (hF : Q14_family) (hScale : Q14_scale)
    (h12 : S42.Q12_pair) (hC : Q15_children) (hR : Q15_roots) (hLen : Q15_lengths)
    (hPath : Q15_path) :
    ForSplits fun z => ∀ᵐ w ∂signedInputLaw z 0,
      FitsNests (duoNests (duoOf 0 w)) (branchPath (branchInField w.1 0 w.2)) ∧ JumpRead 0 w := by
  intro s hs
  filter_upwards [decoded_law_forSplits hL hB hF h12 hScale 0 s hs,
    cells_present_forSplits hL hB hF h12 hScale 0 s hs, rooted_payload_of hC hLen hR 0 s hs,
    hC 0 s hs, hLen 0 s hs, hPath s hs, ae_restrict_mem measurableSet_Ioo]
    with u hd hcell hpay hch hlen hp hu
  have hz : (s * u, s * (1 - u)) ∈ F04.positiveQuadrant :=
    ⟨mul_pos hs hu.1, mul_pos hs (sub_pos.2 hu.2)⟩
  obtain ⟨hm, he⟩ := P463.transport_law hz 0
  have hp2 := hp.2
  rw [← he] at hp2
  filter_upwards [hd.2.2, hcell, hpay, hch, hlen, ae_of_ae_map hm hp2]
    with w hd hcell hpay hch hlen hp
  have hreg : S07.CornerRegular (branchPath (branchInField w.1 0 w.2)) := hp.1
  have hfits : FitsNests (duoNests (duoOf 0 w)) (branchPath (branchInField w.1 0 w.2)) := by
    obtain ⟨a, T, h0, hF, hS, -, -, -⟩ := hd
    refine ⟨a, T, h0, hF, hS, fun a => ?_, ?_, hreg.2.2.2.2.2.1⟩
    · have := (hlen.2.1 (ofSide7 a)).2.2
      rwa [side7_ofSide7] at this
    · have h1 := congrArg (fun p : ℝ × (ℝ × ℝ) => p.2.2) (Option.some.inj
        ((show duoNests (duoOf 0 w) S07.Side.right [] =
          some (0, ((S41.len 2 .left (duoOf 0 w).1).toReal, (trunkLen .left (duoOf 0 w)).toReal))
          from rfl).symm.trans (h0 S07.Side.right)))
      exact hlen.1.trans (congrArg (fun t => ENNReal.ofReal (2 / Real.pi * t)) h1)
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
  have ht : ch.time = t :=
    NNReal.coe_injective (((hlen.2.2 _ σ j ch hj' hoff).1).trans hf)
  refine ⟨σ, v, ?_, hv, fun f hfi => ?_, ?_⟩
  · rw [← hf]
    exact addressAt_discovery (hF a) (hT a) hσ hσp
  · have := hpay (ofSide7 a) σ j v ch hj' hv hoff f hfi
    rwa [ht, side7_ofSide7] at this
  · have := traces_jump_abs (hF a) (hT a) (ofSide7 a) hσ hσp
    rwa [trunkPath_jump, hf, Real.toNNReal_coe] at this

end CriticalFK.P770

#print axioms CriticalFK.P770.jumpRead_ae
