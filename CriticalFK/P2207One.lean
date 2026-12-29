import CriticalFK.P2192
import CriticalFK.P2193
import CriticalFK.P2037Fork
import CriticalFK.P2005Dense
import CriticalFK.P2042Firm
import CriticalFK.P2040Topo

/-! P2207, part 1: **one branch in the chart of its disk** (`Sound`): pieces are regions of the path, the trunk touches a piece when it is cut off, never enters one, meets no positive piece before
and no negative piece after its time. Deterministic. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2207
open S05 (rawCut quantumClock completeAt duration PinchDisk bornRegion birthTime targetComponent rationalPoint parentTrace)
open S07 S09 P2012
open P2037 (pieceB Solid)
open P2024 (shut)

/-- What is used of one branch. -/
structure Sound (p : CutSample) : Prop where
  good : P228.Good p
  fair : P2193.Fair (cutReadout 2 p)
  solid : Solid p
  small : ∀ ε : ℝ, 0 < ε → {n | ∃ c, (cutReadout 2 p).exploration.offspring n = some c ∧
    ∃ z ∈ c.chart '' Metric.ball 0 1, ∃ v ∈ c.chart '' Metric.ball 0 1, ε < dist z v}.Finite
  fills : P2005.Fills p

variable {p : CutSample}

/-- Lifetime and trunk. -/
abbrev lf (p : CutSample) : ℝ≥0∞ := (branchPath (cutReadout 2 p)).1
abbrev tr (p : CutSample) (t : ℝ≥0) : ℂ := (cutReadout 2 p).exploration.geometry.trunk t
abbrev jp (p : CutSample) (a : S07.Side) (t : ℝ≥0) : ℝ := sideJump (branchPath (cutReadout 2 p)) a t
abbrev pc (p : CutSample) (a : S07.Side) (t : ℝ≥0) : Set ℂ := pieceB (cutReadout 2 p) a t

/-- A jump and its disk. -/
structure At (p : CutSample) (a : S07.Side) (t : ℝ≥0) (n : ℕ) (d x : PinchDisk S05.D) : Prop where
  off : (cutReadout 2 p).exploration.offspring n = some d
  time : d.time = t
  side : toBool a = d.side
  set : pc p a t = d.chart '' Metric.ball 0 1
  pos : d.positive = true ↔ 0 < jp p a t
  jump : IsJump (branchPath (cutReadout 2 p)) (t, a)
  raw : rawCut 2 p.1 p.2 n = some x
  clock : (quantumClock 2 p.1 p.2 x.time).toNNReal = t
  born : pc p a t = bornRegion p.1 p.2 (rationalPoint n)

theorem At.of_off (S : Sound p) {n : ℕ} {d : PinchDisk S05.D} (hd : (cutReadout 2 p).exploration.offspring n = some d) :
    ∃ a x, At p a d.time n d x := by
  obtain ⟨a, h1, h2, -, h4, -⟩ := P228.jump_child S.good.matched hd
  obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 (show (rawCut 2 p.1 p.2 n).map (S05.pinchChild 2 p.1 p.2) = some d from hd)
  have k := P2037.pieceB_of S.good.matched hd h1.symm
  exact ⟨a, x, hd, rfl, h1, k, h4, h2, hx, by rw [← e]; rfl, k.trans (P468.pinchRun_image S.good.marks S.solid.fine.fair hd)⟩

theorem At.of_jump (S : Sound p) {a : S07.Side} {t : ℝ≥0} (hj : IsJump (branchPath (cutReadout 2 p)) (t, a)) : ∃ n d x, At p a t n d x := by
  obtain ⟨n, ⟨d, hd, rfl, h3⟩, -⟩ := S.good.matched.2 _ hj
  obtain ⟨b, x, h⟩ := At.of_off S hd
  obtain rfl : b = a := P2192.side_inj (h.side.trans h3)
  exact ⟨n, d, x, h⟩

theorem At.of_raw (S : Sound p) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 p.1 p.2 n = some x) :
    ∃ a t d, At p a t n d x := by
  have hd : (cutReadout 2 p).exploration.offspring n = some (S05.pinchChild 2 p.1 p.2 x) := by
    show (rawCut 2 p.1 p.2 n).map _ = _; rw [hx]; rfl
  obtain ⟨a, y, h⟩ := At.of_off S hd
  obtain rfl : y = x := Option.some.inj (h.raw.symm.trans hx)
  exact ⟨a, _, _, h⟩

theorem jump_of (_ : Sound p) {a : S07.Side} {t : ℝ≥0} (h0 : 0 < t) (h1 : (t : ℝ≥0∞) < lf p) (h : jp p a t ≠ 0) :
    IsJump (branchPath (cutReadout 2 p)) (t, a) := ⟨h0, h1, h⟩

namespace At
variable {a b : S07.Side} {t s : ℝ≥0} {n m : ℕ} {d x e y : PinchDisk S05.D}

theorem isOpen (S : Sound p) (A : At p a t n d x) : IsOpen (pc p a t) := by
  rw [A.born]; exact P2037.region_open S.good.tame A.raw

theorem conn (A : At p a t n d x) : IsPreconnected (pc p a t) := by
  rw [A.born]
  obtain ⟨-, m1, -⟩ := P149.rawCut_component_data A.raw
  exact P112.comp_conn (P149.bornRegion_component m1)

theorem nonempty (A : At p a t n d x) : (pc p a t).Nonempty := by
  rw [A.set]; exact (Metric.nonempty_ball.2 one_pos).image _

theorem sub (A : At p a t n d x) : pc p a t ⊆ Metric.ball 0 1 := by
  rw [A.born]; exact (P100.raw_iff.1 A.raw).1.sub

theorem shut_eq (A : At p a t n d x) : closure (pc p a t) = shut d := by rw [A.set]; rfl

theorem touch (S : Sound p) (A : At p a t n d x) : tr p t ∈ closure (pc p a t) := by
  obtain ⟨hC, y, hy, h1, -⟩ := P228.child_spec S.good A.off
  have h2 := (P228.root_and_avoid S.good A.off).1
  rw [A.time] at h2
  show (cutReadout 2 p).exploration.geometry.trunk t ∈ _
  rw [h2, ← h1, A.born, ← hC.img]
  exact mem_image_of_mem _ (mem_closedBall_zero_iff.2 (le_of_eq hy))

theorem avoid (S : Sound p) (A : At p a t n d x) (hs : (s : ℝ≥0∞) < lf p) : tr p s ∉ pc p a t := by
  rw [A.set]; exact P149.trunk_avoids_child S.good.marks S.good.tame S.good.start A.off (P2192.chart_ok S.good A.off) hs

theorem new (S : Sound p) (A : At p a t n d x) (h : 0 < jp p a t) (hs : s < t) : tr p s ∉ closure (pc p a t) := by
  rw [A.set]; exact (P228.root_and_avoid S.good A.off).2.1 (A.pos.2 h) s (by rwa [A.time])

theorem gone (S : Sound p) (A : At p a t n d x) (h : jp p a t < 0) (hs : t < s) (hl : (s : ℝ≥0∞) < lf p) : tr p s ∉ closure (pc p a t) := by
  rw [A.set]
  refine (P228.root_and_avoid S.good A.off).2.2 ?_ s (by rwa [A.time]) hl
  exact Bool.eq_false_iff.2 fun k => lt_asymm h (A.pos.1 k)

theorem index (A : At p a t n d x) (B : At p b s n e y) : a = b ∧ t = s := by
  obtain rfl : d = e := Option.some.inj (A.off.symm.trans B.off)
  exact ⟨P2192.side_inj (A.side.trans B.side.symm), A.time.symm.trans B.time⟩

theorem disj (A : At p a t n d x) (B : At p b s m e y) (h : ¬(a = b ∧ t = s)) : Disjoint (pc p a t) (pc p b s) := by
  have hn : n ≠ m := by rintro rfl; exact h (A.index B)
  rw [A.born, B.born]; exact P149.rawCut_regions_disjoint A.raw B.raw hn

end At

/-- **Pieces on different sides** have only finitely many common points. -/
theorem side_finite (S : Sound p) {a b : S07.Side} {s t : ℝ≥0} (hs : IsJump (branchPath (cutReadout 2 p)) (s, a))
    (ht : IsJump (branchPath (cutReadout 2 p)) (t, b)) (hab : a ≠ b) : (closure (pc p a s) ∩ closure (pc p b t)).Finite := by
  obtain ⟨n, d, x, A⟩ := At.of_jump S hs
  obtain ⟨m, e, y, B⟩ := At.of_jump S ht
  rw [A.shut_eq, B.shut_eq]
  exact (Set.toFinite _).subset (P2192.apart_of S.good S.fair.lab A.off B.off fun h => hab (P2192.side_inj (A.side.trans (h.trans B.side.symm))))

/-- What the branch has found up to the time u. -/
def hullB (p : CutSample) (u : ℝ≥0) : Set ℂ :=
  tr p '' Iic u ∪ ⋃ e ∈ {e : ℝ≥0 × S07.Side | 0 < e.1 ∧ e.1 ≤ u ∧ 0 < jp p e.2 e.1}, closure (pc p e.2 e.1)

theorem mem_trunk {u v : ℝ≥0} (h : v ≤ u) : tr p v ∈ hullB p u := Or.inl ⟨v, h, rfl⟩
theorem mem_loop {u v : ℝ≥0} {a : S07.Side} (h0 : 0 < v) (h : v ≤ u) (hj : 0 < jp p a v) {z : ℂ} (hz : z ∈ closure (pc p a v)) : z ∈ hullB p u :=
  Or.inr (mem_biUnion (x := (v, a)) ⟨h0, h, hj⟩ hz)

theorem trunk_cont (S : Sound p) : ContinuousOn (tr p) {t | (t : ℝ≥0∞) < lf p} := by
  refine (S.good.simple.1.mono fun t ht => ⟨zero_le, ((P142.lt_life S.good.regular).1 ht).le⟩).congr fun t ht => ?_
  exact (completedTrunk_before _ t ht).symm

/-- **What has been found is closed.** -/
theorem hull_closed (S : Sound p) {u : ℝ≥0} (hu : (u : ℝ≥0∞) < lf p) : IsClosed (hullB p u) := by
  have hT : IsCompact (tr p '' Iic u) := by
    have : Iic u = Icc 0 u := by ext v; simp
    rw [this]
    exact isCompact_Icc.image_of_continuousOn ((trunk_cont S).mono fun v hv => (ENNReal.coe_le_coe.2 hv.2).trans_lt hu)
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro z hz
  have hz1 : z ∉ tr p '' Iic u := fun h => hz (Or.inl h)
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hT.isClosed.isOpen_compl z hz1
  -- only finitely many large disks
  set F : Set ℕ := {n | ∃ c, (cutReadout 2 p).exploration.offspring n = some c ∧
    ∃ z ∈ c.chart '' Metric.ball 0 1, ∃ v ∈ c.chart '' Metric.ball 0 1, δ / 4 < dist z v} with hF
  have hFf : F.Finite := S.small _ (by positivity)
  let W : ℕ → Set ℂ := fun n => ⋃ e ∈ {e : ℝ≥0 × S07.Side | (0 < e.1 ∧ e.1 ≤ u ∧ 0 < jp p e.2 e.1) ∧ ∃ d x, At p e.2 e.1 n d x}, closure (pc p e.2 e.1)
  have hW : ∀ n, IsClosed (W n) := fun n => by
    have hs : {e : ℝ≥0 × S07.Side | (0 < e.1 ∧ e.1 ≤ u ∧ 0 < jp p e.2 e.1) ∧ ∃ d x, At p e.2 e.1 n d x}.Subsingleton := by
      rintro ⟨t, a⟩ ⟨-, d, x, A⟩ ⟨s, b⟩ ⟨-, e, y, B⟩
      obtain ⟨h1, h2⟩ := A.index B
      exact Prod.ext h2 h1
    exact hs.finite.isClosed_biUnion fun _ _ => isClosed_closure
  have hWs : ∀ n, W n ⊆ hullB p u := fun n w hw => by
    obtain ⟨e, he, h⟩ := mem_iUnion₂.1 hw
    exact mem_loop he.1.1 he.1.2.1 he.1.2.2 h
  obtain ⟨η, hη, hb'⟩ := Metric.isOpen_iff.1 (hFf.isClosed_biUnion fun n _ => hW n).isOpen_compl z fun h => by
    obtain ⟨n, -, h⟩ := mem_iUnion₂.1 h
    exact hz (hWs n h)
  refine ⟨min η (δ / 2), lt_min hη (by positivity), fun w hw h => ?_⟩
  have hw1 : dist w z < η := lt_of_lt_of_le hw (min_le_left _ _)
  have hw2 : dist w z < δ / 2 := lt_of_lt_of_le hw (min_le_right _ _)
  rcases h with h | h
  · exact hb (Metric.mem_ball.2 (by linarith)) h
  obtain ⟨⟨t, a⟩, ⟨h0, h1, h2⟩, h3⟩ := mem_iUnion₂.1 h
  dsimp only at h0 h1 h2 h3
  obtain ⟨n, d, x, A⟩ := At.of_jump S (jump_of S h0 ((ENNReal.coe_le_coe.2 h1).trans_lt hu) h2.ne')
  by_cases hn : n ∈ F
  · exact hb' hw1 (mem_biUnion hn (mem_biUnion (x := (t, a)) ⟨⟨h0, h1, h2⟩, d, x, A⟩ h3))
  · -- a small disk lies near the trunk
    have hdiam : ∀ z ∈ pc p a t, ∀ v ∈ pc p a t, dist z v ≤ δ / 4 := fun z hz v hv => by
      by_contra k
      rw [A.set] at hz hv
      exact hn ⟨d, A.off, z, hz, v, hv, not_le.1 k⟩
    obtain ⟨w', w1, w2⟩ := Metric.mem_closure_iff.1 h3 (δ / 8) (by positivity)
    obtain ⟨v', v1, v2⟩ := Metric.mem_closure_iff.1 (A.touch S) (δ / 8) (by positivity)
    have := hdiam w' w1 v' v1
    have h4 : dist (tr p t) z < δ := by
      calc dist (tr p t) z ≤ dist (tr p t) v' + dist v' w' + dist w' w + dist w z := by
            linarith [dist_triangle (tr p t) v' z, dist_triangle v' w' z, dist_triangle w' w z]
        _ < δ := by rw [dist_comm v' w', dist_comm w' w]; linarith
    exact hb h4 ⟨t, h1, rfl⟩

end CriticalFK.P2207
