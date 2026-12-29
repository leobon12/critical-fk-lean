import CriticalFK.P2072Disk
import CriticalFK.P1901
import CriticalFK.P1896Slots

/-! P2072, the addresses. A return which lies between a node and one of its returns two steps below is this return (`nest_addr`). A caller which is not
active has the region of a side of a loop (`wall_caller`); so a piece at a jump which is not positive has an active caller (`active_piece`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P2072
open S10 S11 P214 P223 P202 P227 P231 K13 P1832 P1862 P1901
open P1853 (baseOf)

/-- **Between a node and its return there is no other active node.** -/
theorem nest_addr {J : AuxiliaryField} (hJ : Fair J) {W V R : Wall} (hW : Occurs (walls false J) W) (hV : Occurs (walls false J) V)
    (hR : Occurs (walls false J) R) {s t : Side} (rW : W = R ∨ Disjoint R.loop.trace (W.side s)) (rV : V = R ∨ Disjoint R.loop.trace (V.side t))
    {a b : List ℕ} {i j : ℕ} (hn : (swp J W s (a ++ [i, j])).present = true) (hb : (swp J V t b).present = true)
    (ea : Even a.length) (eb : Even b.length)
    (h1 : points (swp J W s (a ++ [i, j])).domain ⊆ points (swp J V t b).domain)
    (h2 : points (swp J V t b).domain ⊆ points (swp J W s a).domain) (hne : points (swp J V t b).domain ≠ points (swp J W s a).domain) :
    points (swp J V t b).domain ⊆ points (swp J W s (a ++ [i, j])).domain := by
  have hS := hJ.good.valid false
  have vW := valid_of hS hW
  have vV := valid_of hS hV
  obtain ⟨z, hz⟩ := node_nonempty hJ hW s hn
  have hzW : pt z ∈ W.side s := by
    have h := swp_le J W s _ hz
    rwa [P209.points_sideWindow vW] at h
  have hzV : pt z ∈ V.side t := by
    have h := swp_le J V t _ (h1 hz)
    rwa [P209.points_sideWindow vV] at h
  have hcon : ∀ {X : Wall}, Occurs (walls false J) X → ∀ u, IsPreconnected (points (sideWindow X u)) := fun {X} hX u => by
    rcases P220.sideWindow_dirichlet (valid_of hS hX) (hJ.good.ok X hX).1 u with h | h
    · exact (P201.dirichlet_iff1.1 h).1.isPreconnected
    · exact (P201.dirichlet_iff2.1 h).1.isPreconnected
  have hap : (swp J W s a).present = true := by
    have h := hn
    rw [swp_append] at h
    exact (fold_child h).1.1
  by_cases hl : W.loop = V.loop
  · obtain ⟨k₁, w₁⟩ := id hW
    obtain ⟨k₂, w₂⟩ := id hV
    have e := hS.2.1 _ _ _ _ w₁ w₂ hl
    have eW : W = V := by rw [e] at w₁; exact Option.some_injective _ (w₁.symm.trans w₂)
    subst eW
    have es : s = t := by
      rcases P209.side_cases s t with h | h
      · exact h.symm
      · rw [h] at hzV; exact ((P209.sides vW s).disj.le_bot ⟨hzW, hzV⟩).elim
    subst es
    rcases fold_prefix a b _ hap hb z (h2 (h1 hz)) (h1 hz) with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · rcases fold_prefix (a ++ [i, j]) (a ++ l) _ hn hb z hz (h1 hz) with ⟨l', h⟩ | h
      · rw [← h, swp_append (a ++ [i, j]) l']
        exact fold_domain_le l' _
      · have hlen : (a ++ [i, j]).length ≤ (a ++ l).length := by
          match l, eb, hne with
          | [], _, hne => simp at hne
          | [x], eb, _ => simp [ea, parity_simps] at eb
          | x :: y :: l, _, _ => simp
        rw [h.eq_of_length_le hlen]
    · refine absurd (Subset.antisymm h2 ?_) hne
      rw [swp_append b l]
      exact fold_domain_le l _
  · rcases nested hS hW hV hR hl rW rV ⟨_, hzW, hzV⟩ with h | h
    · have hle : points (sideWindow V t) ⊆ points (sideWindow W s) := by
        rw [P209.points_sideWindow vV, P209.points_sideWindow vW]; exact preimage_mono h
      exact (swp_le J V t b).trans (fold_conn (hcon hV t) _ _ hn hle (drawn_miss hJ.good hW hV hl h) ⟨z, swp_le J V t _ (h1 hz), hz⟩)
    · have hle : points (sideWindow W s) ⊆ points (sideWindow V t) := by
        rw [P209.points_sideWindow vV, P209.points_sideWindow vW]; exact preimage_mono h
      exact absurd (Subset.antisymm h2 ((swp_le J W s a).trans
        (fold_conn (hcon hW s) _ _ hb hle (drawn_miss hJ.good hV hW (Ne.symm hl) h) ⟨z, swp_le J W s _ hz, h1 hz⟩))) hne

variable {r : Tour}

/-! Regions and domains. -/

theorem region_mem (F : Facts r) {n : ℕ} (hn : Met r.2.1 n) {z : ℂ} : pt z ∈ region r n ↔ z ∈ points (caller r.2.1 n).node.domain :=
  (F.fits n hn).mem_iff

theorem region_open (F : Facts r) {n : ℕ} (hn : Met r.2.1 n) : IsOpen (region r n) := by
  obtain ⟨⟨R, -, hu⟩, -⟩ := F.fits n hn
  have : region r n = R := embed_image hu
  rw [this]; exact hu.2.1.1

theorem region_conn (r : Tour) (n : ℕ) : IsConnected (region r n) := by
  rw [region_eq]
  exact ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩).image _ (quantum r.2.1 n).continuous_embed.continuousOn

/-- The region is known from the domain. -/
theorem region_mono (F : Facts r) (T : ∀ n, Met r.2.1 n → Tame (quantum r.2.1 n) (caller r.2.1 n).node.domain) {n m : ℕ} (hn : Met r.2.1 n)
    (hm : Met r.2.1 m) (h : points (caller r.2.1 n).node.domain ⊆ points (caller r.2.1 m).node.domain) : region r n ⊆ region r m := by
  intro x hx
  cases x using OnePoint.rec with
  | coe z => exact (region_mem F hm).2 (h ((region_mem F hn).1 hx))
  | infty =>
    have h1 : (OnePoint.infty : Sph) ∈ closure (region r m) := by
      rw [_root_.mem_closure_iff]
      intro O hO hxO
      obtain ⟨_, hz, ⟨z, rfl⟩⟩ := _root_.mem_closure_iff.1 ((OnePoint.denseRange_coe (X := ℂ)) OnePoint.infty) _ (hO.inter (region_open F hn)) ⟨hxO, hx⟩
      exact ⟨_, hz.1, (region_mem F hm).2 (h ((region_mem F hn).1 hz.2))⟩
    have h2 : closure (region r m) = (quantum r.2.1 m).embed '' cB := closure_image _
    rw [h2] at h1
    obtain ⟨z, hz, e⟩ := h1
    rw [cB_eq, mem_closedBall_zero_iff] at hz
    rcases hz.lt_or_eq with h3 | h3
    · exact ⟨z, mem_D.2 h3, e⟩
    · exact absurd e ((T m hm).rim z h3)

theorem dom_mono (F : Facts r) {n m : ℕ} (hn : Met r.2.1 n) (hm : Met r.2.1 m) (h : region r n ⊆ region r m) :
    points (caller r.2.1 n).node.domain ⊆ points (caller r.2.1 m).node.domain := fun _ hz =>
  (region_mem F hm).1 (h ((region_mem F hn).2 hz))

theorem rooted (G : Good r) : P1896.Rooted ((baseOf r.2).scalar 0) ((baseOf r.2).roots 0) := by
  obtain ⟨W, h1, h2, -⟩ := G.shown.central
  exact ⟨W, h1, h2⟩

/-- **One number for a region.** -/
theorem number (G : Good r) (F : Facts r) {n m : ℕ} (hn : Met r.2.1 n) (hm : Met r.2.1 m) (h : region r n = region r m)
    (hk : (caller r.2.1 n).kind = (caller r.2.1 m).kind) : n = m :=
  P1896.slot_unique (b := baseOf r.2) (s := 0) F.fair (rooted G) hn.1 hm.1
    (TopologicalSpace.Opens.ext (Subset.antisymm (dom_mono F hn hm h.subset) (dom_mono F hm hn h.symm.subset))) hk

/-- A caller of kind 0 is active. -/
theorem live_zero (F : Facts r) {n : ℕ} (hn : Met r.2.1 n) (hk : (caller r.2.1 n).kind = 0) : Live (caller r.2.1 n).node := by
  obtain ⟨t, a, V, hC, e⟩ := F.own n hn
  rw [e, P231.caller_kind] at hk
  have : a = [] := by
    by_contra h0
    rw [ite_eq_right h0] at hk
    split_ifs at hk <;> exact absurd hk (by decide)
  subst this
  rw [e, P231.caller_node hC.wall]; exact ⟨rfl, rfl⟩

/-- **A caller which is not active has the domain of a side of a loop.** (From the proof of `P1901.off`.) -/
theorem wall_caller (F : Facts r) {n : ℕ} (hn : Met r.2.1 n) (hl : ¬ Live (caller r.2.1 n).node) :
    ∃ k, Met r.2.1 k ∧ (caller r.2.1 k).kind = 0 ∧ (caller r.2.1 k).node.domain = (caller r.2.1 n).node.domain := by
  obtain ⟨t, a, V, hC, e⟩ := F.own n hn
  have oV := P231.occurs_of F.fair hC.wall hC.parity
  have hp := hC.present
  have hnode : (caller r.2.1 n).node = swp (signs r) V t a := by rw [e, P231.caller_node hC.wall]
  rw [P231.caller_node hC.wall] at hp
  rw [hnode] at hl
  obtain ⟨Y, v, hY, hYs, hYE⟩ := P231.terminal_wall F.fair oV hp hl
  obtain ⟨m, hm⟩ := id hY
  have hw : comparisonWalls (signs r) (2 * m + 1) = some Y := (P220.comparisonWalls_odd _ _).trans hm
  have hV := P202.valid_of (F.fair.good.valid false) oV
  have hroot : Disjoint (wallTrace (comparisonWalls (signs r)) ((baseOf r.2).roots 0)) (Y.side v) := by
    rcases hC.root with h0 | h0
    · have : wallTrace (comparisonWalls (signs r)) ((baseOf r.2).roots 0) = V.loop.trace := by
        rw [← h0]; simp only [wallTrace, hC.wall]
      rw [this]; exact ((P202.side_disj hV t).mono_left hYs).symm
    · exact h0.mono_right hYs
  have hw0 : comparisonWalls ((baseOf r.2).scalar 0) (2 * m + 1) = some Y := hw
  have hD : CallerAt K13.depth ((baseOf r.2).scalar 0) ((baseOf r.2).roots 0) (2 * m + 1) v [] Y :=
    ⟨hw, ((F.fair.good.valid false).1 _ hY).2.1, Or.inr hroot, by rw [P231.caller_node hw0]; rfl⟩
  obtain ⟨k, hk, hs1, -, hs3, -⟩ := P231.exists_slot hD
  have hkind : (caller r.2.1 k).kind = 0 := hs3.symm.trans rfl
  refine ⟨k, ⟨hk, by rw [hkind]; decide⟩, hkind, ?_⟩
  refine Eq.trans hs1.symm ?_
  rw [P231.caller_node hw0, hnode]
  exact TopologicalSpace.Opens.ext hYE

/-- **The caller of a piece which is cut off at a jump which is not positive is active.** -/
theorem active_piece (G : Good r) (F : Facts r) (T : ∀ n, Met r.2.1 n → Tame (quantum r.2.1 n) (caller r.2.1 n).node.domain) {n m : ℕ}
    (hn : Met r.2.1 n) (hm : Met r.2.1 m) {b : Bool} (hb : region r n ⊆ region r (rootCaller r.2.1 b)) {j : ℕ} {e : NNReal × S07.Side}
    {k : S05.PinchDisk S05.D} (hP : Piece (marks r n) (height r n) (filling r n) j e k)
    (hneg : ¬ 0 < S07.sideJump (S07.branchPath (br (marks r n) (height r n) (filling r n) j)) e.2 e.1)
    (hreg : region r m = (quantum r.2.1 n).embed '' S10.childDomain k) : Live (caller r.2.1 m).node := by
  by_contra hl
  obtain ⟨l, hl1, hl2, hl3⟩ := wall_caller F hm hl
  have he : region r l = region r m := Subset.antisymm (region_mono F T hl1 hm (by rw [hl3])) (region_mono F T hm hl1 (by rw [hl3]))
  have hs := (G.pieces n hn).sub _ _ _ hP
  have hin := inj G hn
  have hsub : region r l ⊆ region r n := by rw [he, hreg]; exact image_mono hs.1
  have hne : region r l ≠ region r n := by
    rw [he, hreg, region_eq]
    exact fun h => hs.2 ((hin.image_eq_image_iff hs.1 subset_rfl).1 h)
  have hoff : Off r l := by
    refine ⟨hl1, hl2, fun hi => ?_⟩
    obtain ⟨b', hb', -⟩ := central_caller G (roots G) hl1 hl2 hi
    have hT := root_two G (roots G)
    have h4 : b' = b := by
      by_contra hbb
      have h5 := hsub.trans hb
      rw [hb'] at h5
      cases b <;> cases b' <;> simp only [not_true_eq_false, reduceCtorEq, not_false_eq_true] at hbb
      · obtain ⟨z, hz⟩ := hT.connA.nonempty; exact disjoint_left.1 hT.disj hz (h5 hz)
      · obtain ⟨z, hz⟩ := hT.connB.nonempty; exact disjoint_left.1 hT.disj (h5 hz) hz
    subst h4
    exact hne (hsub.antisymm (by rw [hb']; exact hb))
  obtain ⟨i, hi, hI⟩ := G.layer n hn _ (off_inner G hoff) hsub hne
  have hkept := G.kept n hn i hi _ _ _ hP
  have hc : points (S10.cell dWin (S10.fullLayer dWin (height r n) (filling r n)) i) ⊆ Metric.ball 0 1 :=
    ((P214.cell_subset _ _ _).trans sdiff_subset).trans P212.pD.subset
  have h1 : S10.childDomain k ⊆ points (S10.cell dWin (S10.fullLayer dWin (height r n) (filling r n)) i) := by
    refine (hin.image_subset_image_iff hs.1 hc).1 ?_
    rw [← hreg, ← he]; exact hI
  obtain ⟨z, hz⟩ : (S10.childDomain k).Nonempty := by
    have := (region_conn r m).nonempty
    rw [hreg] at this; exact this.of_image
  exact hneg (hkept.2 (h1.antisymm (hkept.1.resolve_right fun hd => disjoint_left.1 hd (h1 hz) hz)))

end CriticalFK.P2072
#print axioms CriticalFK.P2072.nest_addr
#print axioms CriticalFK.P2072.active_piece
