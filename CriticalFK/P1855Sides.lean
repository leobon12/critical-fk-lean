import CriticalFK.P1855Branch
import CriticalFK.P1855Walls

/-! P1855: **callers of a good tour against the loops of J'** (deterministic): regions of callers of kind 0 are the sides of the loops off the central
loop (`region_side`, `side_region`); one region, one caller (`caller_one`); no caller crosses a loop (`no_cross`). -/
noncomputable section
open Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1855
open S10 S11 P223 P227 P231 K13 P1832 P1853 P1864

/-- A side contains the pole exactly if its plane part is not bounded. -/
theorem pole_side {V : Wall} (hV : V.Valid) (hp : pole ∉ V.loop.trace) (t : Side) : pole ∈ V.side t ↔ ¬Bornology.IsBounded (points (sideWindow V t)) := by
  have T := P209.sides hV t
  have key : ∀ {s}, IsOpen (V.side s) → pole ∈ V.side s → Bornology.IsBounded (pt ⁻¹' V.side s)ᶜ := fun ho hs =>
    ((OnePoint.isOpen_iff_of_mem hs).1 ho).2.isBounded
  rw [P209.points_sideWindow hV]
  constructor
  · intro h hb
    have h1 := hb.union (key T.openA h)
    rw [union_compl_self] at h1
    exact NoncompactSpace.noncompact_univ (X := ℂ) (Metric.isCompact_of_isClosed_isBounded isClosed_univ h1)
  · intro hb
    by_contra h
    have h1 : pole ∈ V.side t.opp := (T.union.ge hp).resolve_left h
    exact hb ((key T.openB h1).subset fun z hz hz' => T.disj.le_bot ⟨hz, hz'⟩)

/-- The region of a chart of a side. -/
theorem image_side {q : QuantumChart} {V : Wall} {t : Side} (h : P227.Tame q (sideWindow V t)) (hV : V.Valid) (hp : pole ∉ V.loop.trace) :
    q.embed '' IGBlueprint.D = V.side t := by
  ext x
  cases x using OnePoint.rec with
  | infty => exact (pole_iff h).trans (pole_side hV hp t).symm
  | coe z =>
    refine h.fits.mem_iff.trans ?_
    rw [P209.points_sideWindow hV]; rfl

variable {r : Tour}

/-- The central loop, as a wall of J'. -/
def centreOf (r : Tour) : Set Sph := wallTrace (comparisonWalls (signs r)) r.2.1.1.2.2.1

/-- The central ring is a wall of the first kind. -/
def Centred (r : Tour) : Prop := ∃ w, comparisonWalls (signs r) r.2.1.1.2.2.1 = some w ∧ WallParity false w

section
variable (h : Seen r)
include h

/-- Regions of kind 0 are sides. -/
theorem region_side {k : ℕ} (hk : Met r.2.1 k) (h0 : (caller r.2.1 k).kind = 0) : ∃ m V t,
    comparisonWalls (signs r) m = some V ∧ WallParity false V ∧ Occurs (walls false (signs r)) V ∧ V.Valid ∧ region r k = V.side t ∧
    (caller r.2.1 k).node = swp (signs r) V t [] ∧ (caller r.2.1 k).interiorSide = decide (t = .left) ∧
    (m = r.2.1.1.2.2.1 ∨ Disjoint (centreOf r) (V.side t)) ∧ Disjoint (centreOf r) (region r k) := by
  obtain ⟨m, V, t, h1, h2, h3, h4, h5, h6⟩ := slot_side h hk h0
  have hv := P202.valid_of (h.nice.valid false) h3
  have hT := h.tame k hk
  rw [slot_domain h4] at hT
  have e : region r k = V.side t := image_side hT hv (h.nice.noPole false V h3)
  refine ⟨m, V, t, h1, h2, h3, hv, e, h4, h5, h6, ?_⟩
  rw [e]
  rcases h6 with rfl | h6
  · unfold centreOf wallTrace
    rw [h1]; exact (P202.side_disj hv t).symm
  · exact h6

/-- Sides off the central loop are regions of kind 0. -/
theorem side_region {V : Wall} (hV : Occurs (walls false (signs r)) V) {t : Side} (hd : Disjoint (centreOf r) (V.side t)) :
    ∃ k, Met r.2.1 k ∧ (caller r.2.1 k).kind = 0 ∧ region r k = V.side t ∧ (caller r.2.1 k).node = swp (signs r) V t [] ∧
      (caller r.2.1 k).interiorSide = decide (t = .left) := by
  obtain ⟨m, h1, h2⟩ := comp_index h hV
  obtain ⟨k, k1, k2, k3, k4⟩ := side_slot h h1 h2 (.inr hd)
  have hT := h.tame k k1
  rw [slot_domain k2] at hT
  exact ⟨k, k1, k3, image_side hT (P202.valid_of (h.nice.valid false) hV) (h.nice.noPole false V hV), k2, k4⟩

/-- One wall and one side for a region. -/
theorem side_one {V W : Wall} {s t : Side} (hV : Occurs (walls false (signs r)) V) (hW : Occurs (walls false (signs r)) W) (e : V.side s = W.side t) :
    V = W ∧ s = t := by
  have hS := h.nice.valid false
  have hl : V.loop = W.loop := by
    by_contra hne
    obtain ⟨x, hx⟩ := (P209.simple_trace_nontrivial (P202.valid_of hS hV).1).nonempty
    have h1 : V.loop.trace = W.loop.trace := by
      have a := trace_of (P209.sides (P202.valid_of hS hV) s)
      have b := trace_of (P209.sides (P202.valid_of hS hW) t)
      rw [← a, ← b, e]
    exact disjoint_left.1 (hS.2.2.2 V W hV hW hne) hx (h1 ▸ hx)
  obtain rfl := P357.occ_eq hS hV hW hl
  refine ⟨rfl, ?_⟩
  rcases P209.side_cases s t with h1 | h1
  · exact h1.symm
  · have T := P209.sides (P202.valid_of hS hV) s
    obtain ⟨x, hx⟩ := T.connA.nonempty
    exact (T.disj.le_bot ⟨hx, h1 ▸ (e ▸ hx : x ∈ V.side t)⟩).elim

/-- **One region, one caller** of kind 0. -/
theorem caller_one {k j : ℕ} (hk : Met r.2.1 k) (h0 : (caller r.2.1 k).kind = 0) (hj : Met r.2.1 j) (j0 : (caller r.2.1 j).kind = 0)
    (e : region r k = region r j) : k = j := by
  obtain ⟨-, V, t, -, -, a1, -, a2, a3, a4, -⟩ := region_side h hk h0
  obtain ⟨-, W, s, -, -, b1, -, b2, b3, b4, -⟩ := region_side h hj j0
  obtain ⟨rfl, rfl⟩ := side_one h a1 b1 (a2.symm.trans (e.trans b2))
  have key : S11.SameCaller (caller r.2.1 k) (caller r.2.1 j) := ⟨by rw [a3, b3], by rw [a3, b3], h0.trans j0.symm, a4.trans b4.symm⟩
  have key' : S11.SameCaller (caller r.2.1 j) (caller r.2.1 k) := ⟨by rw [a3, b3], by rw [a3, b3], j0.trans h0.symm, b4.trans a4.symm⟩
  rcases lt_trichotomy k j with hl | hl | hl
  · exact absurd key (hj.1.2 k hl hk.1.1)
  · exact hl
  · exact absurd key' (hk.1.2 j hl hj.1.1)

theorem lead_zero {k : ℕ} (hk : Met r.2.1 k) (h0 : (caller r.2.1 k).kind = 0) : Lead r k := by
  unfold Lead
  rw [decide_eq_true h0]
  refine ⟨⟨hk, by simp [h0], rfl⟩, fun m hm ⟨a, b, c⟩ => ?_⟩
  exact hm.ne (caller_one h a (b.2 rfl) hk h0 c)

theorem centred_trace (hc : Centred r) : ∃ m W, walls false (signs r) m = some W ∧ W.loop.trace = centreOf r := by
  obtain ⟨w, h1, h2⟩ := hc
  obtain ⟨n, hn⟩ := occurs_of h.fair h1 h2
  exact ⟨n, w, hn, by unfold centreOf wallTrace; rw [h1]⟩

/-- **No caller crosses a loop.** -/
theorem no_cross (hc : Centred r) {k : ℕ} (hk : Met r.2.1 k) {V : Wall} (hV : Occurs (walls false (signs r)) V) {u : Side}
    (hd : Disjoint (centreOf r) (V.side u)) (hm : (region r k ∩ V.side u).Nonempty) : region r k ⊆ V.side u ∨ V.side u ⊆ region r k := by
  have hS := h.nice.valid false
  have hv := P202.valid_of hS hV
  obtain ⟨m, t, a, W, hC, e⟩ := P231.slot_at hk.1
  have oW : Occurs (walls false (signs r)) W := occurs_of h.fair hC.wall hC.parity
  have en : (caller r.2.1 k).node = swp (signs r) W t a := (congrArg UnroutedCaller.node e).trans (P223.node_eq hC.wall)
  obtain ⟨p, p1, p2, p3, -⟩ := side_slot h hC.wall hC.parity hC.root
  have hTp := h.tame p p1
  have hTk := h.tame k hk
  have hP : region r p = W.side t := by
    have := hTp; rw [slot_domain p2] at this
    exact image_side this (P202.valid_of hS oW) (h.nice.noPole false W oW)
  have hkp : region r k ⊆ region r p := region_sub hTk hTp (by rw [en, p2]; exact swp_le _ _ _ _)
  obtain ⟨j, j1, j3, jR, j2, -⟩ := side_region h hV hd
  have hTj := h.tame j j1
  have hR : Rooted (walls false (signs r)) (centreOf r) := ⟨hS, centred_trace h hc⟩
  have fl : ∀ {i}, Met r.2.1 i → (caller r.2.1 i).kind = 0 → ∃ n s, Flank (walls false (signs r)) (centreOf r) (region r i) n s := fun hi h0 => by
    obtain ⟨-, X, s, -, -, ⟨n, x1⟩, -, x2, -, -, -, x3⟩ := region_side h hi h0
    exact ⟨n, s, X, x1, x2.symm, x3⟩
  obtain ⟨n1, s1, f1⟩ := fl p1 p3
  obtain ⟨n2, s2, f2⟩ := fl j1 j3
  rw [← jR] at hm ⊢
  rcases f2.nested hR f1 (hm.mono fun x hx => ⟨hx.2, hkp hx.1⟩) with g | g
  swap
  · exact .inl (hkp.trans g)
  by_cases hE : region r p ⊆ region r j
  · exact .inl (hkp.trans hE)
  right
  -- the loop is strictly inside the side
  have hin : InD (signs r) (caller r.2.1 p).node.domain V u := by
    have c1 := domain_sub hTj hTp g
    rw [slot_domain j2] at c1
    refine ⟨hV, c1, fun e1 => hE (region_sub hTp hTj ?_)⟩
    rw [slot_domain j2, e1]
  by_cases ha : a = []
  · subst ha
    exact region_sub hTj hTk (by rw [en, ← p2]; exact domain_sub hTj hTp g)
  have hrim := rim_full h.fair oW (s := t) ha (by rw [← en]; exact hC.present ▸ congrArg HalfNode.present (congrArg UnroutedCaller.node e))
  have hoff := (plate_met h p1).1.off V u hin
  have hoff' : ∀ z ∈ points (sideWindow V u), z ∉ frontier (points (swp (signs r) W t a).domain) := fun z hz h1 => by
    refine hoff z hz ?_
    unfold P1864.nodeLayer
    rw [p2]; exact hrim h1
  have hconn : IsPreconnected (points (sideWindow V u)) := by
    rcases P220.sideWindow_dirichlet hv (h.nice.noPole false V hV) u with h | h
    · exact (P201.dirichlet_iff1.1 h).1.isPreconnected
    · exact (P201.dirichlet_iff2.1 h).1.isPreconnected
  -- a common point in the plane
  have ho1 : IsOpen (region r k) := by
    obtain ⟨⟨R, -, hu⟩, -⟩ := hTk.fits
    have : region r k = R := embed_image hu
    rw [this]; exact hu.2.1.1
  have ho2 : IsOpen (region r j) := by rw [jR]; exact P209.side_open hv u
  obtain ⟨_, hz, ⟨z, rfl⟩⟩ := _root_.mem_closure_iff.1 ((OnePoint.denseRange_coe (X := ℂ)) hm.some) _ (ho1.inter ho2) hm.some_mem
  have z1 : z ∈ points (swp (signs r) W t a).domain := by rw [← en]; exact hTk.fits.mem_iff.1 hz.1
  have z2 : z ∈ points (sideWindow V u) := by rw [← slot_domain j2]; exact hTj.fits.mem_iff.1 hz.2
  refine region_sub hTj hTk ?_
  rw [slot_domain j2, en]
  intro w hw
  by_contra hn
  have hDo : IsOpen (points (swp (signs r) W t a).domain) := (swp (signs r) W t a).domain.isOpen
  have hcl : ∀ y ∈ points (sideWindow V u), y ∉ points (swp (signs r) W t a).domain → y ∈ (closure (points (swp (signs r) W t a).domain))ᶜ :=
    fun y hy h1 h2 => hoff' y hy (by rw [hDo.frontier_eq]; exact ⟨h2, h1⟩)
  obtain ⟨y, -, hy1, hy2⟩ := hconn _ _ hDo isClosed_closure.isOpen_compl (fun y hy => (em _).imp id (hcl y hy)) ⟨z, z2, z1⟩ ⟨w, hw, hcl w hw hn⟩
  exact hy2 (subset_closure hy1)
end

end CriticalFK.P1855
