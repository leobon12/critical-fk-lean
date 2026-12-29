import CriticalFK.S48StatementsLevel
import CriticalFK.S48StatementsStep

/-! Assembly of the deterministic level statements and elementary weakening. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493
open S48

theorem spatial_empty_family {D : S08.Filling} {F : Frame D} {y : LoopDisk}
    {ε : ℝ} (h : SpatialNear ε ∅ F y) (K : Set (Set ℂ)) : SpatialNear ε K F y := by
  refine ⟨h.1, fun t => ?_, ?_⟩
  · exact (h.2.1 t).elim Or.inl (fun hc => (InsideOne.empty hc).elim)
  · obtain ⟨A, B, e, h0, h1, h2, h3⟩ := h.2.2
    exact ⟨A, B, e, h0, h1,
      fun i hi hs => (h2 i hi hs).elim Or.inl (fun hc => (InsideOne.empty hc).elim),
      fun j hj => (h3 j hj).elim Or.inl (fun hc => (InsideOne.empty hc).elim)⟩

theorem fullNear_near {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω}
    {d : ℕ} {ε : ℝ} {x : FDisk} {ω : Ω} (h : FullNear T d ε x ω) :
    Near T d ε x ω := by
  obtain ⟨F, hF, -, htree⟩ := h
  exact ⟨F, spatial_empty_family hF _, htree⟩

theorem disk_coupled (hD : DiskTheorem) {Ω : Type} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {T : TreeSpace Ω} (hT : IsDiskTree T) (d : ℕ) : Coupled T d := by
  intro ε hε
  filter_upwards [hD Ω T hT d ε hε] with k hk
  obtain ⟨Q, hQ, h1, h2, hbad⟩ := hk
  refine ⟨Q, hQ, h1, h2, le_trans (measure_mono ?_) hbad⟩
  intro z hz h
  exact hz (fullNear_near h)

theorem parent_spatial_frames (hM : LevelMap) (hL : LevelLifts)
    (hH : NearHomeomorphism) (hN : LevelNear)
    {Ω : Type} [MeasurableSpace Ω] (T : TreeSpace Ω) (ω : Ω) (L : LevelData)
    (hlev : Level T ω L) (hcons : Consistent T ω L)
    (F : ChildFrames L) (K : ℕ → Set (Set ℂ)) (hkids : KidsNear T ω L F K)
    (J : ∀ n, I01.JoinedDisk (L.x n).1.1 (L.x n).1.2)
    (hJ : ∀ n, (J n).Exact) (hp : ∀ n, 0 < L.size n) :
    ∃ H : ∀ n, Frame (L.x n).1,
      (∀ ε > 0, ∀ᶠ n in atTop, SpatialNear ε (liftFamily T ω K) (H n) (T.disk ω)) ∧
      ChildAgree T ω L (fun n => (H n).cap) F (fun n u => plane ((H n).place u)) := by
  obtain ⟨G, hG⟩ := hM Ω T ω L hlev hcons F K hkids J hJ
  have hlifts := hL Ω T ω L hlev F K hkids J hJ G hG
  obtain ⟨H, heq, hfollow⟩ := hH (fun n => (L.x n).1) J (T.disk ω)
    hlev.2.2.2.1.1 hlev.1 hp hJ G hG.1 hG.2.1 hlifts
  refine ⟨H, ?_⟩
  have heq' : (fun n => (H n).cap) = J := funext heq
  subst J
  exact hN Ω T ω L hlev F K hkids H G hG hfollow

theorem liftFamily_one {Ω : Type} [MeasurableSpace Ω] (T : TreeSpace Ω) (ω : Ω)
    {j : ℕ} (hj : (T.piece ω j).isSome) :
    liftFamily T ω (fun i => if i = j then {Metric.closedBall 0 1} else ∅) =
      {T.map ω j '' Metric.closedBall 0 1} := by
  ext K
  simp only [liftFamily, mem_setOf_eq, mem_singleton_iff]
  constructor
  · rintro ⟨i, hi, C, hC, rfl⟩
    split_ifs at hC with he
    · subst i
      simpa only [mem_singleton_iff.mp hC]
    · exact hC.elim
  · rintro rfl
    exact ⟨j, hj, Metric.closedBall 0 1, by simp, rfl⟩

#print axioms disk_coupled
#print axioms parent_spatial_frames
end CriticalFK.P493
