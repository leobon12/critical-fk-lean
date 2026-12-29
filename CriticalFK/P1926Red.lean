import CriticalFK.P1926Limit

/-! P1926: the red root. A realized chart covers the triangles of the red disk, so it uses the address `[0]` as soon as this disk
has a triangle; at a good sample it has one from some size on. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1926
open I01 S08 S03 P1374 P1160 P1302 P1597 P865 P872 P873

/-- A chart which covers the sphere uses the red root, if the red disk has a triangle. -/
theorem red_used {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} (A : Adm x P (mosaicRequests c.key.requests) m)
    {ca} (hca : mosaicCaller x [0] = some ca) (hvol : diskVolume ca.disk.filling.2 ≠ 0) : [0] ∈ callers c := by
  obtain ⟨pair, hp⟩ := cut_of hca
  have hx : Exact ca.disk := (state_anti hca (Nat.zero_le 0) (P874.requestState_zero hca) (P874.requestState_zero hca)).1
  obtain ⟨t, ht⟩ := volume_flag hx hvol
  have hna : (.inl t : TutteSide (ST1.representative x.2.1.1.1)) ∈ nameDarts x [0] := by simpa [nameDarts, hca] using ht
  obtain ⟨i, r, hi, hcell⟩ := A.cover (centreOf x t)
  have hv := A.valid i r hi
  by_cases hr : IsCentral r
  · exfalso
    obtain ⟨u, v, rfl⟩ := hr
    exact (P874.central_split x hp).2.2.2 _ _ t hcell (in_roots hp hca hna)
  obtain ⟨cr, hcr⟩ := caller_of hv hr
  have hin : (.inl t : TutteSide (ST1.representative x.2.1.1.1)) ∈ nameDarts x r.address := by
    rcases centre_cases hv hr hcell with ⟨-, l', -, -, h⟩ | ⟨-, h⟩ | ⟨-, e1, -, h, -⟩
    · exact st_sub hcr _ (at_sub _ h)
    · exact st_sub hcr _ h
    · exact st_sub hcr _ (at_sub _ h)
  rcases under_root r.address with h | h
  · exfalso
    have h1 := (under_some h hcr).choose_spec.2 hin
    rw [(root_darts hp).1] at h1
    rw [(root_darts hp).2] at hna
    exact disjoint_left.mp (P874.central_split x hp).1 h1 hna
  · exact mem_callers.2 ⟨r, List.mem_of_getElem? hi, h⟩

/-- **The red root is used from some size on.** -/
theorem red_ev {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} (g : Base p ω)
    (hG : ∀ A, Good (val (p.limit ω) A)) (c : FiniteChartCode) :
    ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m → [0] ∈ callers c := by
  filter_upwards [(area_tendsto g hG [0]).eventually (lt_mem_nhds (hG [0]).area_pos), (P873.follows_root p ω).2] with j h1 h2 h3
  cases h : finiteCaller (p.finite j ω) [0] with
  | none => simp [P594.diskSize, h] at h1
  | some d =>
    refine red_used (P865.adm_of h3.1) (h2.trans h) fun h0 => ?_
    simp [P594.diskSize, h, h0] at h1

end CriticalFK.P1926
#print axioms CriticalFK.P1926.red_ev
