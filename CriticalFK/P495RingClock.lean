import CriticalFK.P495CollarFlags

/-! P495: ring flags follow the common clock of the full ring. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P495
open S48 S04 S09 ST3

def ringClock (c : P191.CutCode) (side : Bool) (i : Fin (c.1.1 + c.1.2)) : ℝ :=
  if side then -(i : ℝ) / (c.1.1 + c.1.2 : ℕ) else (i : ℝ) / (c.1.1 + c.1.2 : ℕ)

theorem ring_clock_modulus {y : LoopDisk} (hy : RegularDisk y) {α : ℝ} (hα : 0 < α) :
    ∃ β > 0, ∀ (u : ℝ) (c : P191.CutCode) (side : Bool) (i : Fin (c.1.1 + c.1.2)),
      0 < (codeDisk c side).1 →
      |(S03.wordRank c.2.1 i (!side) : ℝ) / (codeDisk c side).1 - (i : ℝ) / (c.1.1 + c.1.2 : ℕ)| < β →
      dist (OnePoint.some ((rerootDisk y u).label ((ringSlot c side i : ℝ) / (codeDisk c side).1)) : Sphere)
        (OnePoint.some ((rerootDisk y u).label (ringClock c side i))) < α := by
  obtain ⟨β, hβ, hb⟩ := reroot_label_modulus hy hα
  refine ⟨β, hβ, fun u c side i hk hi => ?_⟩
  change dist (OnePoint.some (S04.boundaryLabel _ _ _) : Sphere) _ < α
  rw [ringSlot_label _ _ c side i hk]
  apply hb
  cases side
  · exact hi
  · simpa only [ringClock, codeDisk, Bool.not_true, ↓reduceIte, neg_div, neg_sub_neg, abs_sub_comm] using hi

theorem ring_point_clock_near {y : LoopDisk} (hy : RegularDisk y) {a : ℝ} (ha : 0 < a) :
    ∃ δ > 0, ∃ K : ℕ, ∀ (u : ℝ) (x : FiniteMarked) (c : P191.CutCode) (e) (side : Bool),
      K ≤ (codeDisk c side).1 →
      ∀ (F : Frame (codeDisk c side)) (G : Source x.1 ≃ₜ Sphere)
        (η : SourceLoop x.1 → ParametrizedLoop), Collar x c e side F G η →
      BoundaryNear δ F (rerootDisk y u) →
      ∀ (i : Fin (c.1.1 + c.1.2)),
        |(S03.wordRank c.2.1 i (!side) : ℝ) / (codeDisk c side).1 - (i : ℝ) / (c.1.1 + c.1.2 : ℕ)| < δ →
        ∀ (v : ST1.Flag x.1.1) (b : Bool) (p : ST1.Triangle), e (.inl v) = .inr (i, b) →
          G (ST1.flagInclusion _ v p) ∈ closedDisc →
          dist (G (ST1.flagInclusion _ v p)) (OnePoint.some ((rerootDisk y u).label (ringClock c side i))) < a := by
  obtain ⟨β, hβ, hb⟩ := ring_clock_modulus hy (show 0 < a / 4 by positivity)
  obtain ⟨γ, hγ, hg⟩ := neighbor_label_near hy (show 0 < a / 4 by positivity)
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hγ))
  refine ⟨min β (a / 4), lt_min hβ (by positivity), max K 1, ?_⟩
  intro u x c e side hk F G η hc hbd i hi v b p he hp
  have hk' : 0 < (codeDisk c side).1 := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right K 1).trans hk)
  have hn : ∀ (i : Fin (c.1.1 + c.1.2)) (m : ℕ), m ≤ 2 →
      dist (OnePoint.some ((rerootDisk y u).label
        (((ringSlot c side i + (codeDisk c side).1 - 1 + m) % (codeDisk c side).1 : ℕ) /
          ((codeDisk c side).1 : ℝ))) : Sphere)
        (OnePoint.some ((rerootDisk y u).label ((ringSlot c side i : ℝ) / (codeDisk c side).1))) < a / 4 :=
    fun i m hm => hg u _ _ m hk' hm (hK _ ((le_max_left K 1).trans hk))
  have hd := collar_ring_point_near hc hbd hn he hp
  have hc' := hb u c side i hk' (hi.trans_le (min_le_left _ _))
  have ht := dist_triangle (G (ST1.flagInclusion _ v p))
    (OnePoint.some ((rerootDisk y u).label ((ringSlot c side i : ℝ) / (codeDisk c side).1)))
    (OnePoint.some ((rerootDisk y u).label (ringClock c side i)))
  have hm := min_le_right β (a / 4)
  linarith

#print axioms ring_point_clock_near
end CriticalFK.P495
