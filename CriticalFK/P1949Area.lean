import CriticalFK.P1785Fresh
import CriticalFK.P1342Joined
import CriticalFK.P1292FiniteDefs
import CriticalFK.P967Disks

/-! P1949: the area of the root of a fresh entry is the area of query zero (`P1785.core` leaves it out). Exact at finite size. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1949
open I01 P559 P1785

def areN (n : Unit ⊕ S12.PrimaryNode) : ℝ≥0∞ := n.elim (fun _ => 0) fun v => v.2.2.2.2.2.1

theorem areN_continuous : Continuous areN := continuous_const.sumElim (by fun_prop)

theorem disk_area (G : S08.Filling) (hp : 0 < G.1) (s : Seeds) (P unit : ℝ) :
    areN (diskFreshTree G.2 s P unit []) = ENNReal.ofReal (unit * S03.diskVolume G.2) := by
  obtain ⟨J,hJ,-⟩ := P1342.joined_exists _ hp G.2
  unfold diskFreshTree
  simp only [hJ, descendCaller]
  rfl

section Finite
variable {c : FiniteChartCode} {b : Fin c.blocks} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem finite_area (hx : x.2.2.2 = false) (hr : c.Realized x P m) (r : LocalReading c b) {i : ℕ}
    (hpos : ¬ (blockDisks (actualBlockAtom c b x P m)).length ≤ i → 0 < (blockDiskAt (actualBlockAtom c b x P m) i).1.1)
    (hf : ((finiteChartCut c x P m).2.1 (some b) i).1 = true) :
    areN ((finiteChartCut c x P m).2.2 (some b) i []) = areN (payloadTree (actualBlockPair c b x P m r).2 i 0 []) := by
  rw [P1340.payload_zero]
  change (signedMode _ (((blockEntry c b x P m i).map (callerMode x.2.1)).getD freshMode)).1 = true at hf
  change areN ((((blockEntry c b x P m i).map (fun d => callerTree x.2.1 d P (pairAreaUnit P))).getD S12.emptyPrimary) []) = _
  have move : ∀ F G : S08.Filling, F = G → ∀ u, diskFreshTree F.2 u P (pairAreaUnit P) = diskFreshTree G.2 u P (pairAreaUnit P) := by
    rintro F G rfl u; rfl
  cases he : blockEntry c b x P m i with
  | none =>
    have h : diskFreshTree S03.pointDisk (actualBlockSeeds c b x P m i) P (pairAreaUnit P) = S12.emptyPrimary := by
      unfold diskFreshTree
      rw [P506.joinedDisk_zero]
    rw [move _ _ (P1340.entry_none hr he), h]
    rfl
  | some d =>
    have hd : d.fresh = true := by
      rw [he] at hf
      cases h : d.fresh with
      | true => rfl
      | false => simp [signedMode, callerMode, h] at hf
    obtain ⟨-, -, -, h4⟩ := P1340.entry_fresh hx hr he hd
    have hp : 0 < d.disk.filling.1 := by
      rw [← h4]
      refine hpos fun hi => ?_
      unfold blockEntry at he
      rw [ite_eq_left hi] at he; cases he
    rw [move _ _ h4, disk_area _ hp]
    rfl
end Finite

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode} {b : Fin c.blocks}

theorem area_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {F : LocalReaders} {L : BlockLimits Ω}
    (hp : IsBlockExtraction p F L) (hm : ∀ j, Measurable (finiteJointAt p F c j)) (i : ℕ) :
    ∀ᵐ z ∂allChartMeasure p c, ((L.cut c z).2.1 (some b) i).1 = true →
      areN ((L.cut c z).2.2 (some b) i []) = areN (payloadTree (L.actual c b z).2 i 0 []) := by
  let C : Set (BlockJoint c) := {y | (y.2.2.2.1 (some b) i).1 = false} ∪
    {y | areN (y.2.2.2.2 (some b) i []) = areN (payloadTree (y.2.1 b).2 i 0 [])}
  have hC : IsClosed C := by
    refine IsClosed.union ?_ (isClosed_eq (areN_continuous.comp (by fun_prop)) (areN_continuous.comp ?_))
    · have h : Continuous fun x : BlockJoint c => (x.2.2.2.1 (some b) i).1 := by fun_prop
      exact (isClosed_discrete {false}).preimage h
    · unfold payloadTree; fun_prop
  have h := closed_limit (C := fun _ => C) hp hm (fun _ => hC) (fun _ _ _ => le_rfl)
    fun bound => (fine_ae h1 h3 hp.1 c bound).mono fun z H => ⟨0, by
      filter_upwards [disk_pos (b := b) H.good H.dense H.neutral H.real i, H.real] with j hpos hr
      cases hmode : ((finiteJointAt p F c j z).2.2.2.1 (some b) i).1 with
      | false => exact .inl hmode
      | true => exact .inr (finite_area (H.bit j) hr (F j c b) hpos hmode)⟩
  filter_upwards [h] with z ⟨_, hz⟩ hmode
  refine hz.resolve_left fun h => ?_
  have h : ((L.cut c z).2.1 (some b) i).1 = false := h
  rw [hmode] at h; cases h

end CriticalFK.P1949
