import CriticalFK.P1864
import CriticalFK.P1855Like
import CriticalFK.P207Stopped

/-! P1855: **`BranchLocal`**, the local form of `P1832.Gap7` (`CriticalFK.P1864`): only the loops INSIDE the caller are compared, and the bits at the
outermost ones. Also: what a caller of kind 0 is (`slot_side`), and regions against domains (`region_sub`). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1855
open S10 S11 P223 P227 P231 K13 P1832 P1853 P1864
open S04 (DiskAut autMap)

/-- Regions are ordered like domains. -/
theorem region_sub {q q' : QuantumChart} {D D' : Window} (h : P227.Tame q D) (h' : P227.Tame q' D') (hs : points D ⊆ points D') :
    q.embed '' IGBlueprint.D ⊆ q'.embed '' IGBlueprint.D := by
  intro x hx
  cases x using OnePoint.rec with
  | infty => exact (pole_iff h').2 fun hb => (pole_iff h).1 hx (hb.subset hs)
  | coe z => exact h'.fits.mem_iff.2 (hs (h.fits.mem_iff.1 hx))

/-- The plane part of a region. -/
theorem domain_sub {q q' : QuantumChart} {D D' : Window} (h : P227.Tame q D) (h' : P227.Tame q' D')
    (hs : q.embed '' IGBlueprint.D ⊆ q'.embed '' IGBlueprint.D) : points D ⊆ points D' :=
  fun _ hz => h'.fits.mem_iff.1 (hs (h.fits.mem_iff.2 hz))

section
variable {r r' : Tour}

/-- A caller of kind 0 is a side of a wall which does not contain the central one. -/
theorem slot_side (h : Seen r) {k : ℕ} (hk : Met r.2.1 k) (h0 : (caller r.2.1 k).kind = 0) : ∃ m V t,
    comparisonWalls (signs r) m = some V ∧ WallParity false V ∧ Occurs (walls false (signs r)) V ∧
    (caller r.2.1 k).node = swp (signs r) V t [] ∧ (caller r.2.1 k).interiorSide = decide (t = .left) ∧
    (m = r.2.1.1.2.2.1 ∨ Disjoint (wallTrace (comparisonWalls (signs r)) r.2.1.1.2.2.1) (V.side t)) := by
  obtain ⟨m, t, a, V, h1, h2, h3, h4, h5⟩ := hk.1.1
  have h4 : caller r.2.1 k = callerFrom K13.depth (signs r) r.2.1.1.2.2.1 m t a := h4
  have ha : a = [] := by
    by_contra ha
    rw [h4, caller_kind, ite_eq_right ha] at h0
    split_ifs at h0 <;> simp_all
  subst ha
  refine ⟨m, V, t, h1, h2, occurs_of h.fair h1 h2, ?_, by rw [h4]; rfl, h3⟩
  rw [h4]; exact P223.node_eq h1

theorem slot_domain {V : Wall} {t : Side} {N : HalfNode} (e : N = swp (signs r) V t []) : N.domain = sideWindow V t := by rw [e]; rfl

section
variable (h : Seen r) (h' : Seen r')
include h h'

/-- The sides inside a common caller are the same. -/
theorem inD_local {n n' : ℕ} (hL : Like r r' n n') {V : Wall} {u : Side} (hV : InD (signs r) (caller r.2.1 n).node.domain V u) :
    ∃ V' u' k k', InD (signs r') (caller r'.2.1 n').node.domain V' u' ∧ points (sideWindow V' u') = points (sideWindow V u) ∧
      SameCaller r r' k k' ∧ (caller r.2.1 k).kind = 0 ∧ region r k ⊂ region r n ∧ (caller r.2.1 k).node.domain = sideWindow V u ∧
      (caller r.2.1 k).interiorSide = decide (u = .left) ∧ (caller r'.2.1 k').interiorSide = decide (u' = .left) := by
  obtain ⟨hn, hn', hR, -⟩ := hL.same
  have hR : region r n = region r' n' := hR
  obtain ⟨k, k1, k2, k3, k4⟩ := (plate_met h hn).2 V u hV
  have hs : region r k ⊂ region r n := by
    refine ⟨region_sub (h.tame k k1) (h.tame n hn) (by rw [k2]; exact hV.2.1), fun h1 => hV.2.2 ?_⟩
    have := domain_sub (h.tame n hn) (h.tame k k1) h1
    rw [k2] at this
    exact Subset.antisymm hV.2.1 this
  have hm : region r k ∈ smaller r' (region r n) := by rw [← hL.loops]; exact ⟨hs, k, k1, k3, rfl⟩
  obtain ⟨-, k', j1, j3, jR⟩ := hm
  obtain ⟨-, V', u', -, -, w3, w4, w5, -⟩ := slot_side h' j1 j3
  have hd := slot_domain w4
  have e1 : points (sideWindow V' u') = points (sideWindow V u) := by
    rw [← hd, ← k2]
    exact Subset.antisymm (domain_sub (h'.tame k' j1) (h.tame k k1) jR.subset) (domain_sub (h.tame k k1) (h'.tame k' j1) jR.symm.subset)
  have e2 : points (caller r'.2.1 n').node.domain = points (caller r.2.1 n).node.domain :=
    Subset.antisymm (domain_sub (h'.tame n' hn') (h.tame n hn) hR.symm.subset) (domain_sub (h.tame n hn) (h'.tame n' hn') hR.subset)
  exact ⟨V', u', k, k', ⟨w3, by rw [e1, e2]; exact hV.2.1, by rw [e1, e2]; exact hV.2.2⟩, e1, ⟨k1, j1, jR.symm, ⟨fun _ => j3, fun _ => k3⟩⟩, k3, hs, k2, k4, w5⟩

/-- **The plates of a common caller are equal up to the constant**, from what is inside. -/
theorem plates_local {n n' : ℕ} (hL : Like r r' n n') (hL' : Like r' r n' n) (hD : (caller r'.2.1 n').node.domain = (caller r.2.1 n).node.domain) :
    ∀ z ∈ points (caller r.2.1 n).node.domain, (z ∈ (nodeLayer r n).trace ↔ z ∈ (nodeLayer r' n').trace) ∧
      (z ∉ (nodeLayer r n).trace →
        layerMean (caller r.2.1 n).node.domain (nodeLayer r n) z - (caller r.2.1 n).node.mean * heightGap =
        layerMean (caller r'.2.1 n').node.domain (nodeLayer r' n') z - (caller r'.2.1 n').node.mean * heightGap) := by
  have hn := hL.same.1
  have hn' := hL.same.2.1
  obtain ⟨p, -⟩ := plate_met h hn
  obtain ⟨p', -⟩ := plate_met h' hn'
  intro z hz
  have hz' : z ∈ points (caller r'.2.1 n').node.domain := by rw [hD]; exact hz
  have fwd : z ∉ (nodeLayer r n).trace → z ∉ (nodeLayer r' n').trace := fun h0 => by
    obtain ⟨V, u, a, b, -⟩ := p.val z hz h0
    obtain ⟨V', u', -, -, a', b', -⟩ := inD_local h h' hL a
    exact p'.off V' u' a' z (b' ▸ b)
  have bwd : z ∉ (nodeLayer r' n').trace → z ∉ (nodeLayer r n).trace := fun h0 => by
    obtain ⟨V, u, a, b, -⟩ := p'.val z hz' h0
    obtain ⟨V', u', -, -, a', b', -⟩ := inD_local h' h hL' a
    exact p.off V' u' a' z (b' ▸ b)
  refine ⟨⟨fun h1 => by_contra fun h2 => bwd h2 h1, fun h1 => by_contra fun h2 => fwd h2 h1⟩, fun h0 => ?_⟩
  obtain ⟨V, u, a, b, m, l⟩ := p.val z hz h0
  obtain ⟨V₁, u₁, a₁, b₁, m₁, l₁⟩ := p'.val z hz' (fwd h0)
  obtain ⟨V', u', k, k', a', b', hc, k0, ks, kd, k4, j4⟩ := inD_local h h' hL a
  have hs : points (sideWindow V u) = points (sideWindow V₁ u₁) := by
    refine Subset.antisymm ?_ ?_
    · rw [← b']; exact m₁ V' u' a' (b' ▸ b)
    · obtain ⟨V'', u'', -, -, a'', b'', -⟩ := inD_local h' h hL' a₁
      rw [← b'']; exact m V'' u'' a'' (b'' ▸ b₁)
  have hu := hL.bits k k' hc k0 ks fun Q hQm hQ => by
    obtain ⟨hQR, j, j1, j0, jQ⟩ := hQm
    obtain ⟨-, V₂, u₂, -, -, w3, w4, -⟩ := slot_side h j1 j0
    have hd := slot_domain w4
    have i1 : region r j ⊆ region r n := jQ ▸ hQR.1
    have c1 := domain_sub (h.tame j j1) (h.tame n hn) i1
    have c2 := domain_sub (h.tame k hc.1) (h.tame j j1) (hQ.1.trans jQ.symm.subset)
    rw [hd] at c1 c2
    rw [kd] at c2
    have c3 := m V₂ u₂ ⟨w3, c1, fun e => hQR.2 (jQ ▸ region_sub (h.tame n hn) (h.tame j j1) (by rw [hd]; exact e.symm.subset))⟩ (c2 b)
    exact hQ.2 (jQ ▸ region_sub (h.tame j j1) (h.tame k hc.1) (by rw [hd, kd]; exact c3))
  rw [k4, j4] at hu
  -- the side u' of V' is the side u₁ of V₁
  have hV : V' = V₁ ∧ u' = u₁ := by
    have w1 := P202.valid_of (h'.nice.valid false) a'.1
    have g1 : V'.side u' ⊆ V₁.side u₁ := (side_sub h'.nice a₁.1 a'.1).1 (b'.trans hs).subset
    have g2 : V'.loop = V₁.loop := by
      by_contra hne
      exact (side_ne h'.nice a₁.1 a'.1 g1).2 hne (b'.trans hs)
    have g3 := P357.occ_eq (h'.nice.valid false) a'.1 a₁.1 g2
    subst g3
    refine ⟨rfl, ?_⟩
    rcases P209.side_cases u' u₁ with e | e
    · exact e.symm
    · obtain ⟨x, hx⟩ := (P209.sides w1 u').connA.nonempty
      exact ((P209.sides w1 u').disj.le_bot ⟨hx, e ▸ g1 hx⟩).elim
  have hu : u = u₁ := by
    rw [hV.2] at hu
    cases u <;> cases u₁ <;> first | rfl | exact absurd hu (by decide)
  rw [l, l₁, hu]
  unfold lift2; ring
end

theorem Like.sym {n n' : ℕ} (h : Like r r' n n') : Like r' r n' n := by
  have e : region r n = region r' n' := h.same.2.2.1
  refine ⟨SameCaller.sym h.same, ?_, ?_, fun k k' hc h0 hs hm => ?_⟩
  · rw [← e]; exact h.field.symm
  · rw [← e]; exact h.loops.symm
  · have ek : region r' k = region r k' := hc.2.2.1
    refine (h.bits k' k (SameCaller.sym hc) (hc.2.2.2.1 h0) (by rw [← ek, e]; exact hs) fun Q hQ => ?_).symm
    rw [← ek]
    exact hm Q (by rw [← e, ← h.loops]; exact hQ)

/-- **The cells of a common caller**, from what is inside (`P1864.cells_same`). -/
theorem cells_local (h : Seen r) (h' : Seen r') {n n' : ℕ} (hL : Like r r' n n') (i : NoIso (diskLayer r n)) (i' : NoIso (diskLayer r' n'))
    {a : DiskAut} (ha : ChartsVia a (quantum r.2.1 n).embed (quantum r'.2.1 n').embed) :
    P475.push (autMap a) (Show ((caller r'.2.1 n').node.mean * heightGap) (unitScalar K13.depth (P1853.baseOf r'.2) 0 n')) =
      Show ((caller r.2.1 n).node.mean * heightGap) (unitScalar K13.depth (P1853.baseOf r.2) 0 n) := by
  have hn := hL.same.1
  have hn' := hL.same.2.1
  have t := h.tame n hn
  have t' := h'.tame n' hn'
  have hR : region r n = region r' n' := hL.same.2.2.1
  have hD : (caller r'.2.1 n').node.domain = (caller r.2.1 n).node.domain :=
    TopologicalSpace.Opens.ext (Subset.antisymm (domain_sub t' t hR.symm.subset) (domain_sub t t' hR.subset))
  have key : ∀ w ∈ points dWin, (quantum r'.2.1 n').embed w ≠ pole →
      P1864.Twin (diskLayer r n) (diskLayer r' n') a ((caller r.2.1 n).node.mean * heightGap) ((caller r'.2.1 n').node.mean * heightGap) w := by
    intro w hw hp
    have hw' : w ∈ IGBlueprint.D := by rwa [P212.pD] at hw
    have w1 : w ∈ points (offPole (quantum r'.2.1 n')) := mem_offPole.2 ⟨hw', hp⟩
    have w2 := (aut_off ha).maps w1
    have w3 := coord_via ha (P88.mem_disk.1 hw).le
    obtain ⟨p1, p2⟩ := h.full n hn _ w2
    obtain ⟨p1', p2'⟩ := h'.full n' hn' _ w1
    obtain ⟨s1, s2⟩ := plates_local h h' hL (Like.sym hL) hD _ ((coord_into t.fits).maps w2)
    rw [w3] at p1' p2'
    refine ⟨p1'.trans (s1.symm.trans p1.symm), fun h0 => ?_⟩
    rw [p2', p2]
    exact (s2 fun h1 => h0 (p1'.2 (s1.1 h1))).symm
  refine show_twin fun z hz => fill i i' hz ?_
  have hz' : z ∈ IGBlueprint.D := by rwa [P212.pD] at hz
  have h1 : ∀ᶠ w in 𝓝[≠] z, w ∈ points dWin := mem_nhdsWithin_of_mem_nhds (dWin.isOpen.mem_nhds hz)
  have h2 : ∀ᶠ w in 𝓝[≠] z, (quantum r'.2.1 n').embed w ≠ pole := by
    by_cases hp : (quantum r'.2.1 n').embed z = pole
    · filter_upwards [h1, self_mem_nhdsWithin] with w hw hne h0
      rw [P212.pD] at hw
      exact hne (t'.fits.2 (D_cB hw) (D_cB hz') (h0.trans hp.symm))
    · exact ((quantum r'.2.1 n').continuous_embed.continuousAt.eventually_ne hp).filter_mono nhdsWithin_le_nhds
  filter_upwards [h1, h2] with w a b using key w a b

/-- The change of chart, from the field on the region. -/
theorem change_local {n n' : ℕ} (hr : r.2.1.1.2.1 = realField r.1) (hr' : r'.2.1.1.2.1 = realField r'.1)
    (v : S11.ValidQuantumChart K13.depth (alone r.2.1).1 0 n) (v' : S11.ValidQuantumChart K13.depth (alone r'.2.1).1 0 n')
    (hR : region r n = region r' n')
    (e : restrictField (onRegion (region r n)) (realField r.1) = restrictField (onRegion (region r n)) (realField r'.1)) :
    ∃ A : DiskAut, ChartsVia A (quantum r.2.1 n).embed (quantum r'.2.1 n').embed ∧
      S05.unitField 2 (quantum r'.2.1 n').disk = MoT.chg 2 dWin (autMap A) (S05.unitField 2 (quantum r.2.1 n).disk) := by
  have f := fits_of v
  have f' := fits_of v'
  have hD := domain_eq v v' hR
  have hW : (caller r.2.1 n).node.domain ≤ onRegion (region r n) := fun z hz =>
    interior_maximal (fun w hw => (f.mem_iff (z := w)).2 hw) (caller r.2.1 n).node.domain.isOpen hz
  rw [← hD] at f'
  obtain ⟨A, hA⟩ := exists_relative f' f
  have hL : restrictField (caller r.2.1 n).node.domain r'.2.1.1.2.1 = restrictField (caller r.2.1 n).node.domain r.2.1.1.2.1 := by
    rw [hr, hr', ← P207.restrictField_trans hW le_top, ← P207.restrictField_trans hW le_top, e]
  refine ⟨A, hA, ?_⟩
  have := reading_eq f f' hA 2 le_top le_top (c := 0) (L := r.2.1.1.2.1) (L' := r'.2.1.1.2.1)
    (by rw [Q_two]; exact v.2.2) (by rw [Q_two]; exact v'.2.2) (by rw [IGBlueprint.Lib.N25_2Pin.shift_zero, hL])
  rwa [IGBlueprint.Lib.N25_2Pin.shift_zero] at this

/-- Good pairs show the same branches (`P1864.branch_good`). -/
theorem branch_local {N : ℝ → Set (Fld dWin)}
    (hN : ∀ c c', ∀ J ∈ N c, ∀ J' ∈ N c', Show c J = Show c' J' → S44.crit (S44.chordField c 1 (-1) J) = S44.crit (S44.chordField c' 1 (-1) J'))
    (g : Good N r) (g' : Good N r') {n n' : ℕ} (hL : Like r r' n n') (he : SameEnds r r' n n') (k : ℕ) : SameBranch r r' n n' k := by
  have hn := hL.same.1
  have hn' := hL.same.2.1
  have hR : region r n = region r' n' := hL.same.2.2.1
  have v := g.shows.charts n hn
  have v' := g'.shows.charts n' hn'
  obtain ⟨a, ha, hu⟩ := change_local g.shows.real g'.shows.real v v' hR hL.field
  have hcells := cells_local g.seen g'.seen hL (g.iso n hn) (g'.iso n' hn') ha
  have G := g.nodes n k hn (he.2 k).1
  have G' := g'.nodes n' k hn' (he.2 k).2.1
  obtain ⟨m, k1, k2⟩ := similar_of_show hN G G' (g.near n k hn G) (g'.near n' k hn' G') (mark_change v ha he.1.1 he.1.2.1 he.1.2.2)
    (mark_change v ha (he.2 k).1 (he.2 k).2.1 (he.2 k).2.2) hu hcells
  exact branch_similar G G' k1 k2 (f := (quantum r.2.1 n).embed) (f' := (quantum r'.2.1 n').embed) ha.2.2
end

/-- **`BranchLocal`.** -/
theorem BranchLocal_of (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hJ : CriticalFK.S44.R_jumpNodes)
    (hl : CriticalFK.S44.Q13_layer) (hs : CriticalFK.S43.U6_1a_signs) : BranchLocal := by
  intro Λ q hΛp hΛ hq
  have h1 : S10.U6_1a := P201.U6_1a_new
  have H : P1761.WallInputs := ⟨h1, hs, hC, P202.U6_1c_disk_of h1, P200.U6_1c_removal_of, h6⟩
  obtain ⟨N, n1, n2, n3⟩ := exists_det hl ref_marks
  have hF := field_ae hC h6 (ae_fair h1 h6.1 h6.2.1) hΛ hq
  refine ⟨{r | Good N r}, ?_, fun r g r' g' n n' hL he k => branch_local n3 g g' hL he k⟩
  filter_upwards [seen_ae hC h6 hΛ hq, hq.shown, P1889.exploration_walls H h9 inferInstance hΛ hq,
    disks_ae (R := fun m k => NoIso (fullLayer dWin m k)) (fun z => no_iso z) hq hF, nodes_good hJ hq hF, near_good n1 n2 hq hF] with r a b c d e f
  refine ⟨a, b, ?_, d, e, f⟩
  obtain ⟨w, hw, hP⟩ := c
  have e1 : P1832.loops r.1 = unmarked w.2 := hP.loops
  rw [e1, P801.unmarked_eq_of_sameLoops hP.good.valid (hP.good.nice.valid false) (P208.sameSystem_sameLoops hP.good.same), hw]
  rfl

end CriticalFK.P1855
#print axioms CriticalFK.P1855.BranchLocal_of
