import CriticalFK.P2010Side
import CriticalFK.P2010Level

/-! P2010: the statement for the labels which is carried by the gluing (`CallerSeen`, countably many points of each cell), and the passage from the
source-rooted disk to the caller. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2010
open S48 S07 S08 S09 I01 S03 P660

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω}

theorem Seen.move {a : S07.Side} {ε δ x y l : ℝ} {q q' : ST3.Sphere} (H : Seen T ω a ε x y l q) (h : dist q' q < δ) : Seen T ω a (ε + δ) x y l q' := by
  have h0 : 0 < δ := dist_nonneg.trans_lt h
  obtain ⟨j, post, p, N, h1, h2, h3, h4, h5, h6⟩ := H
  refine ⟨j, post, p, N, h1, h2, by linarith, by linarith, h5, fun k hk hk' => ?_⟩
  obtain ⟨g1, g2⟩ := h6 k hk hk'
  exact ⟨by linarith, (dist_triangle _ q _).trans_lt (by linarith)⟩

instance triangle_nonempty : Nonempty ST1.Triangle := ⟨ST1.triangleCorner 0⟩

theorem spot_dense {D : Filling} (F : Frame D) (t : ST1.Flag (ST4.size F.cap.index)) (p : ST1.Triangle) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n, dist (F.place (spot F.cap t (TopologicalSpace.denseSeq _ n))) (F.place (spot F.cap t p)) < δ := by
  have h1 : Continuous (ST1.flagInclusion (ST1.representative F.cap.sample.1).1.val t) :=
    continuous_quot_mk.comp (continuous_const.prodMk continuous_id)
  have hc : Continuous fun p => F.place (spot F.cap t p) := F.place.continuous.comp h1
  exact (TopologicalSpace.denseRange_denseSeq ST1.Triangle).exists_mem_open (isOpen_ball.preimage hc) ⟨p, mem_ball_self hδ⟩

/-- Countably many points of the cell of a dart, dense in it. -/
def dot {D : Filling} (J : JoinedDisk D.1 D.2) (β : DiskDart D.2) (n : ℕ) : Cap J :=
  match J.darts.symm (.inl (.inl β)) with
  | .inl t => spot J t (TopologicalSpace.denseSeq _ n)
  | .inr q => sideOrigin (ST1.representative J.sample.1) (.inr q)

theorem dot_mem {D : Filling} (J : JoinedDisk D.1 D.2) (β : DiskDart D.2) (n : ℕ) : dot J β n ∈ dartCell J β := by
  unfold dot dartCell
  cases J.darts.symm (.inl (.inl β)) with
  | inl t => exact mem_range_self _
  | inr q => exact rfl

theorem dot_dense {D : Filling} (F : Frame D) (β : DiskDart D.2) {q : ST3.Sphere} (hq : q ∈ F.place '' dartCell F.cap β) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n, dist (F.place (dot F.cap β n)) q < δ := by
  obtain ⟨u, hu, rfl⟩ := hq
  unfold dartCell at hu
  unfold dot
  cases h : F.cap.darts.symm (.inl (.inl β)) with
  | inl t =>
    rw [h] at hu
    obtain ⟨p, rfl⟩ := hu
    exact spot_dense F t p hδ
  | inr q =>
    rw [h] at hu
    obtain rfl : u = _ := hu
    exact ⟨0, by simpa using hδ⟩

/-- **The labels of one caller**, at countably many points of the cells of its sides. -/
def CallerSeen (T : TreeSpace Ω) (ω : Ω) (ε : ℝ) {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) {D : Filling}
    (φ : DiskDart D.2 → TutteSide (ST1.representative x.1.1)) (F : Frame D) : Prop :=
  ∀ (i : ℕ) st (o : F14.Occurrence), stateOf x c i = some st → (i : ℝ) ≤ ((T.path ω).1.toReal - ε) * F05.peelingTime D.1 →
    o.Valid st.frame.lengths.left st.frame.lengths.right → ∃ β, (∀ s, sideNumber s = P1491.occNumber st.frame o → s = φ β) ∧
      ∃ n, Seen T ω (continuumSide o.side) ε (i / F05.peelingTime D.1) (o.height / D.1) (st.frame.lengths.get o.side / D.1) (F.place (dot F.cap β n))

theorem origin_mem {D : Filling} (J : JoinedDisk D.1 D.2) (β : DiskDart D.2) : origin J β ∈ dartCell J β := by
  unfold origin dartCell
  rcases J.darts.symm (.inl (.inl β)) with t | q
  · exact ⟨_, rfl⟩
  · rfl

/-- **From the source-rooted disk to the caller.** -/
theorem callerSeen_of {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)} (hc : P656.CallerValid c) {E : FDisk}
    {r : DiskDart E.1.2 ≃ DiskDart c.disk.filling.2} (hr : IsReroot E.1 c.disk.filling c.sourceIndex r) (hne : callerSteps x c ≠ [])
    {H : Frame E.1} {F : Frame c.disk.filling} (h0 : ∀ a, F.place '' dartCell F.cap (r a) = H.place '' dartCell H.cap a) {ε : ℝ} (hε : 0 < ε)
    (h : LevelSeen T ω (ε / 2) E (callerSplit x c) (callerSteps x c) H) : CallerSeen T ω ε x c c.disk.dart F := by
  intro i st o hi hle ho
  obtain ⟨hb, d, hd, hs⟩ := state_occ hc hr hne hi ho
  have hE : E.1.1 = c.disk.filling.1 := hr.1
  have hp : 0 ≤ F05.peelingTime (c.disk.filling.1 : ℝ) := by unfold F05.peelingTime; positivity
  have h1 := h i o d _ hd hb (by rw [hE]; exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) hp))
  rw [hE] at h1
  obtain ⟨n, hn⟩ := dot_dense F (r d) (h0 d ▸ mem_image_of_mem _ (origin_mem H.cap d)) (half_pos hε)
  refine ⟨r d, hs, n, ?_⟩
  have := h1.move hn
  rwa [add_halves] at this

end CriticalFK.P2010
