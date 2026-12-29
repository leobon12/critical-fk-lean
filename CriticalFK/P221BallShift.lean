import CriticalFK.P221WallGate

/-! Full-wall sublevels in a separated side differ by the depth of its
base wall. The finiteness premise prevents the junk value `toNat ⊤` from
being used as an absolute origin. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

theorem fullWallBall_shift_in_side {d : DepthReader} (hd : IsGraphDepth d)
    {S : WallSystem} (hS : P220.Planar S) {root base : ℕ} {W : S10.Wall}
    (hbase : S base = some W) {s : Side} (hr : (wallTrace S root).Nonempty)
    (hrout : Disjoint (wallTrace S root) (W.side s))
    (hfin : d S root base < ⊤) (n : ℕ) :
    fullWallBall S root ((d S root base).toNat + n) ∩ W.side s =
      fullWallBall S base n ∩ W.side s := by
  rw [fullWallBall_eq_depth hd, fullWallBall_eq_depth hd]
  have hcast := ENat.natCast_toNat (ne_of_lt hfin)
  ext x
  constructor
  · rintro ⟨hx, hxU⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    rw [graphDepth_add_in_side hd hS hbase hr hrout ⟨x, hxi, hxU⟩,
      Nat.cast_add, hcast] at hi
    exact ⟨mem_iUnion₂.mpr ⟨i, (ENat.add_le_add_iff_left (ne_of_lt hfin)).mp hi, hxi⟩, hxU⟩
  · rintro ⟨hx, hxU⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    refine ⟨mem_iUnion₂.mpr ⟨i, ?_, hxi⟩, hxU⟩
    rw [graphDepth_add_in_side hd hS hbase hr hrout ⟨x, hxi, hxU⟩,
      Nat.cast_add, hcast]
    exact (ENat.add_le_add_iff_left (ne_of_lt hfin)).mpr hi

/-- The canonical base is either the comparison root itself or a wall
whose chosen side is disjoint from that root. Both cases have one formula. -/
theorem fullWallBall_shift_canonical {d : DepthReader} (hd : IsGraphDepth d)
    {S : WallSystem} (hS : P220.Planar S) {root base : ℕ} {W : S10.Wall}
    (hbase : S base = some W) {s : Side} (hr : (wallTrace S root).Nonempty)
    (hsep : base = root ∨ Disjoint (wallTrace S root) (W.side s))
    (hfin : d S root base < ⊤) (n : ℕ) :
    fullWallBall S root ((d S root base).toNat + n) ∩ W.side s =
      fullWallBall S base n ∩ W.side s := by
  rcases hsep with he | hsep
  · subst base
    simp [P220.graphDepth_self_zero hd S root hr]
  · exact fullWallBall_shift_in_side hd hS hbase hr hsep hfin n

end CriticalFK.P221
