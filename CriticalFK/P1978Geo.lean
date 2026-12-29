import CriticalFK.P1978Both
import CriticalFK.P1978Read

/-! P1978, deterministic: the finished nodes of the sweep of a side are exactly the sides of the walls next to it (`term_edge`, `edge_node`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P1978
open S10 P202 P209 P214 P223 P231

/-- What is used of the field. -/
structure Good (J : AuxiliaryField) : Prop where
  nice : P209.Nice J
  fair : P231.Fair J
  stop : ∀ W, Occurs (walls false J) W → ∀ s, P1902.WallStop J W s
  both : ∀ W, Occurs (walls false J) W → ∀ s, P1864.BothM (sideWindow W s) (lyr J W s) (W.datum s)
  read : ∀ W, Occurs (walls false J) W → ∀ s a, (swp J W s a).present = true → NodeRead (swp J W s a)

theorem ae_good (h6 : P6_1) : ∀ᵐ J ∂auxiliaryLaw, Good J := by
  have h1 : U6_1a := P201.U6_1a_new
  filter_upwards [P209.ae_nice h1 h6.1 h6.2.1 h6.2.2.2.1, P231.ae_fair h1 h6.1 h6.2.1, P1902.ae_wallStop h1 h6.1 h6.2.1 false,
    ae_bothSides h6, ae_nodeRead h6] with J a b c d e using ⟨a, b, c, d, e⟩

variable {J : AuxiliaryField} (G : Good J) {W X Y : Wall} {s t u : Side}
include G

theorem Good.valid {X : Wall} (hX : Occurs (walls false J) X) : X.Valid := valid_of (G.nice.valid false) hX

theorem mem_win (hX : Occurs (walls false J) X) {z : ℂ} : z ∈ points (sideWindow X t) ↔ pt z ∈ X.side t := by
  rw [P209.points_sideWindow (G.valid hX)]; rfl

theorem win_conn (hX : Occurs (walls false J) X) (t : Side) : IsPreconnected (points (sideWindow X t)) := by
  rcases P220.sideWindow_dirichlet (G.valid hX) (G.nice.noPole false X hX) t with h | h
  · exact (P201.dirichlet_iff1.1 h).1.isPreconnected
  · exact (P201.dirichlet_iff2.1 h).1.isPreconnected

theorem win_nonempty (hX : Occurs (walls false J) X) (t : Side) : (points (sideWindow X t)).Nonempty :=
  node_nonempty G.fair hX t (a := []) rfl

/-- Points of a loop are rim points of its sides in the plane. -/
theorem rim_pt (hX : Occurs (walls false J) X) (t : Side) {x : Sph} (hx : x ∈ X.loop.trace) :
    ∃ z : ℂ, pt z = x ∧ z ∈ frontier (points (sideWindow X t)) := by
  have hXv := G.valid hX
  cases x using OnePoint.rec with
  | infty => exact (G.nice.noPole false X hX hx).elim
  | coe z =>
    refine ⟨z, rfl, ?_⟩
    have hO : IsOpen (points (sideWindow X t)) := (sideWindow X t).isOpen
    rw [hO.frontier_eq]
    refine ⟨?_, fun h' => (P202.side_disj hXv t).le_bot ⟨(mem_win G hX).1 h', hx⟩⟩
    rw [_root_.mem_closure_iff]
    intro O hO hzO
    obtain ⟨_, ⟨w, hw, rfl⟩, hwX⟩ := _root_.mem_closure_iff.1 ((P209.sides hXv t).clA hx) (pt '' O)
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ hO) ⟨z, hzO, rfl⟩
    exact ⟨w, hw, (mem_win G hX).2 hwX⟩

/-- **One window, one side of one wall.** -/
theorem win_inj (hX : Occurs (walls false J) X) (hY : Occurs (walls false J) Y) (h : points (sideWindow X t) = points (sideWindow Y u)) :
    X = Y ∧ t = u := by
  have h1 := (P1864.side_sub G.nice hY hX).1 h.subset
  have h2 : X.loop = Y.loop := by
    by_contra hn
    exact (P1864.side_ne G.nice hY hX h1).2 hn h
  obtain rfl := P357.occ_eq (G.nice.valid false) hX hY h2
  refine ⟨rfl, ?_⟩
  rcases P209.side_cases u t with h3 | rfl
  · exact h3
  · obtain ⟨x, hx⟩ := (P209.sides (G.valid hX) u).connB.nonempty
    exact ((P209.sides (G.valid hX) u).disj.le_bot ⟨h1 hx, hx⟩).elim

/-- **A side with its rim on the layer and no point of the layer inside is an edge.** -/
theorem edge_of (hW : Occurs (walls false J) W) (hX : Occurs (walls false J) X) (hs : X.side t ⊆ W.side s)
    (hr : frontier (points (sideWindow X t)) ⊆ (lyr J W s).trace) (hd : Disjoint (points (sideWindow X t)) (lyr J W s).trace) :
    Edge (walls false J) W s X t := by
  have hS := G.nice.valid false
  have h2 : Disjoint X.loop.trace (hol (walls false J) W s) := by
    rw [disjoint_left]
    intro x hx hh
    obtain ⟨z, rfl, hz⟩ := rim_pt G hX t hx
    exact ((mem_trace G.nice hW s).1 (hr hz)).2 hh
  refine ⟨⟨hX, fun e => ?_, hs⟩, h2⟩
  obtain rfl := P357.occ_eq hS hX hW e
  have key : ∀ z, z ∈ points (sideWindow X t) → pt z ∈ hol (walls false J) X s := fun z hz => by
    by_contra hn
    exact disjoint_left.1 hd hz ((mem_trace G.nice hX s).2 ⟨subset_closure (hs ((mem_win G hX).1 hz)), hn⟩)
  have hts : t = s := by
    rcases P209.side_cases s t with h3 | rfl
    · exact h3
    · obtain ⟨x, hx⟩ := (P209.sides (G.valid hX) s).connB.nonempty
      exact ((P209.sides (G.valid hX) s).disj.le_bot ⟨hs hx, hx⟩).elim
  subst hts
  obtain ⟨z, hz⟩ := win_nonempty G hX t
  obtain ⟨V, v, hV, -⟩ := key z hz
  obtain ⟨Y, w, hY, -⟩ := exists_edge hS hX hV
  obtain ⟨x, hx⟩ := (trace_connected (G.valid hY.1.1)).nonempty
  have hxs := inn_trace hS hX hY.1 hx
  obtain ⟨y, rfl, -⟩ := rim_pt G hY.1.1 w hx
  exact hY.2.le_bot ⟨hx, key y ((mem_win G hX).2 hxs)⟩

/-- **A finished node is an edge.** -/
theorem term_edge (hW : Occurs (walls false J) W) {a : List ℕ} (hp : (swp J W s a).present = true) (hn : ¬Live (swp J W s a)) :
    ∃ X t, Edge (walls false J) W s X t ∧ (swp J W s a).domain = sideWindow X t := by
  obtain ⟨X, t, hX, hs, e⟩ := terminal_wall G.fair hW hp hn
  have ha : a ≠ [] := fun h => hn (h ▸ ⟨rfl, rfl⟩)
  refine ⟨X, t, edge_of G hW hX hs ?_ ?_, TopologicalSpace.Opens.ext e.symm⟩
  · rw [e, P1864.lyr_full]; exact P1864.rim_full G.fair hW ha hp
  · rw [e, P1864.lyr_full]; exact terminal_off_full G.fair hW hp hn

omit G in
/-- A finished node has even depth. -/
theorem end_even (hF : Fair J) (hW : Occurs (walls false J) W) {a : List ℕ} (hp : (swp J W s a).present = true) (hn : ¬Live (swp J W s a)) :
    Even a.length := by
  by_contra h; exact hn (odd_live hF hW s h hp)

/-- **An edge is a finished node.** -/
theorem edge_node (hW : Occurs (walls false J) W) (hX : Edge (walls false J) W s X t) :
    ∃ a, Even a.length ∧ (swp J W s a).present = true ∧ ¬Live (swp J W s a) ∧ (swp J W s a).domain = sideWindow X t := by
  have hS := G.nice.valid false
  have hXo := hX.1.1
  have hE : points (sideWindow X t) ⊆ points (sideWindow W s) := (P1864.side_sub G.nice hW hXo).2 hX.1.2.2
  obtain ⟨z, hz⟩ := win_nonempty G hXo t
  have step : ∀ n : ℕ, (∃ a, (swp J W s a).present = true ∧ ¬Live (swp J W s a) ∧ points (sideWindow X t) ⊆ points (swp J W s a).domain) ∨
      ∃ a, a.length = n ∧ Live (swp J W s a) ∧ points (sideWindow X t) ⊆ points (swp J W s a).domain := by
    intro n
    induction n with
    | zero => exact .inr ⟨[], rfl, ⟨rfl, rfl⟩, hE⟩
    | succ n ih =>
      rcases ih with h | ⟨a, ha, hl, hs⟩
      · exact .inl h
      have hd : Disjoint (points (sideWindow X t)) (lay (swp J W s a)).trace :=
        drawn_miss G.fair.good hW hXo (Ne.symm hX.1.2.1) hX.1.2.2 a hl
      obtain ⟨i, hi⟩ := P202.exists_cell (V := (swp J W s a).domain) (A := lay (swp J W s a)) ⟨hs hz, disjoint_left.1 hd hz⟩
      have hidx := P202.index_of_mem hi
      have hp : (swp J W s (a ++ [i])).present = true := by rw [swp_snoc]; exact decide_eq_true ⟨hl.1, hl.2, hidx⟩
      have hs' : points (sideWindow X t) ⊆ points (swp J W s (a ++ [i])).domain := by
        rw [swp_snoc]
        show points (sideWindow X t) ⊆ points (cell (swp J W s a).domain (lay (swp J W s a)) i)
        rw [P202.points_cell hidx] at hi ⊢
        rw [connectedComponentIn_eq hi]
        exact (win_conn G hXo t).subset_connectedComponentIn hz fun x hx => ⟨hs hx, disjoint_left.1 hd hx⟩
      by_cases hl' : Live (swp J W s (a ++ [i]))
      · exact .inr ⟨a ++ [i], by simp [ha], hl', hs'⟩
      · exact .inl ⟨_, hp, hl', hs'⟩
  obtain ⟨N, hN⟩ := P1902.bounded_length (G.stop W hW s) (sideWindow X t).isOpen ⟨z, hz⟩
  rcases step (N + 1) with ⟨a, hp, hn, hs⟩ | ⟨a, ha, hl, hs⟩
  swap
  · have := hN a hl.1 hs; omega
  refine ⟨a, end_even G.fair hW hp hn, hp, hn, ?_⟩
  obtain ⟨Y, u, hY, e⟩ := term_edge G hW hp hn
  rw [e] at hs ⊢
  refine TopologicalSpace.Opens.ext (Subset.antisymm (fun y hy => ?_) hs)
  by_contra hyX
  obtain ⟨x, hx, hxf⟩ := ball_frontier (win_conn G hY.1.1 u) ⟨z, hs hz, hz⟩ ⟨y, hy, hyX⟩
  -- the rim of X is off all pieces
  have hxt : pt x ∈ X.loop.trace := by
    have hO : IsOpen (points (sideWindow X t)) := (sideWindow X t).isOpen
    rw [hO.frontier_eq] at hxf
    have h1 : pt x ∈ closure (X.side t) := by
      have h2 : pt x ∈ pt '' closure (points (sideWindow X t)) := ⟨x, hxf.1, rfl⟩
      refine closure_mono ?_ (image_closure_subset_closure_image OnePoint.continuous_coe h2)
      rintro _ ⟨v, hv, rfl⟩
      exact (mem_win G hXo).1 hv
    rw [(P209.sides (G.valid hXo) t).closureA] at h1
    exact h1.resolve_left fun h => hxf.2 ((mem_win G hXo).2 h)
  exact hX.2.le_bot ⟨hxt, Y, u, hY.1, (mem_win G hY.1.1).1 hx⟩

end CriticalFK.P1978
#print axioms CriticalFK.P1978.edge_node
