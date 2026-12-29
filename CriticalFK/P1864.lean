import CriticalFK.P1832Plan
import CriticalFK.P1864Fill
import CriticalFK.P1864Good
import CriticalFK.P1889Blue

/-! P1864: `P1832.Gap7`. Two tours with one real field, one collection of loops and the same bits on the sides of loops show the same
branches at common callers with common ends. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1864
open S10 S11 P223 P227 P231 K13 P1832 P1853
open S04 (DiskAut autMap)

/-- The good tours; N is the set of fields where the cells determine the exploration. -/
structure Good (N : ℝ → Set (Fld dWin)) (r : Tour) : Prop where
  seen : Seen r
  shows : Realizes r.1 r.2
  loops : P1832.loops r.1 = unmarked (walls false (signs r))
  iso : ∀ n, Met r.2.1 n → NoIso (diskLayer r n)
  nodes : ∀ n k, Met r.2.1 n → target r.2.1 n k ∈ S04.boundaryCircle →
    GoodNode ((caller r.2.1 n).node.mean * heightGap) (((quantum r.2.1 n).disk, source r.2.1 n), target r.2.1 n k)
      (S11.unitScalar depth (baseOf r.2) 0 n)
  near : ∀ n k, Met r.2.1 n →
    GoodNode ((caller r.2.1 n).node.mean * heightGap) (((quantum r.2.1 n).disk, source r.2.1 n), target r.2.1 n k)
        (S11.unitScalar depth (baseOf r.2) 0 n) →
      NearGood N ((caller r.2.1 n).node.mean * heightGap) (source r.2.1 n) (target r.2.1 n k) (S11.unitScalar depth (baseOf r.2) 0 n)

/-- **The cells of a common caller.** -/
theorem cells_same {r r' : Tour} (h : Seen r) (h' : Seen r') (i : ∀ n, Met r.2.1 n → NoIso (diskLayer r n)) (i' : ∀ n, Met r'.2.1 n → NoIso (diskLayer r' n))
    (e : unmarked (walls false (signs r)) = unmarked (walls false (signs r'))) (hS : SameSides r r') {n n' : ℕ} (hn : Met r.2.1 n) (hn' : Met r'.2.1 n')
    (hD : (caller r'.2.1 n').node.domain = (caller r.2.1 n).node.domain) {a : DiskAut} (ha : ChartsVia a (quantum r.2.1 n).embed (quantum r'.2.1 n').embed) :
    P475.push (autMap a) (Show ((caller r'.2.1 n').node.mean * heightGap) (unitScalar depth (baseOf r'.2) 0 n')) =
      Show ((caller r.2.1 n).node.mean * heightGap) (unitScalar depth (baseOf r.2) 0 n) := by
  have t := h.tame n hn
  have t' := h'.tame n' hn'
  have key : ∀ w ∈ points dWin, (quantum r'.2.1 n').embed w ≠ pole →
      Twin (diskLayer r n) (diskLayer r' n') a ((caller r.2.1 n).node.mean * heightGap) ((caller r'.2.1 n').node.mean * heightGap) w := by
    intro w hw hp
    have hw' : w ∈ IGBlueprint.D := by rwa [P212.pD] at hw
    have w1 : w ∈ points (offPole (quantum r'.2.1 n')) := mem_offPole.2 ⟨hw', hp⟩
    have w2 := (aut_off ha).maps w1
    have w3 := coord_via ha (P88.mem_disk.1 hw).le
    obtain ⟨p1, p2⟩ := h.full n hn _ w2
    obtain ⟨p1', p2'⟩ := h'.full n' hn' _ w1
    obtain ⟨s1, s2⟩ := plates_same h h' e hS hn hn' hD _ ((coord_into t.fits).maps w2)
    rw [w3] at p1' p2'
    refine ⟨p1'.trans (s1.symm.trans p1.symm), fun h0 => ?_⟩
    rw [p2', p2]
    exact (s2 fun h1 => h0 (p1'.2 (s1.1 h1))).symm
  refine show_twin fun z hz => fill (i n hn) (i' n' hn') hz ?_
  have hz' : z ∈ IGBlueprint.D := by rwa [P212.pD] at hz
  have h1 : ∀ᶠ w in 𝓝[≠] z, w ∈ points dWin := mem_nhdsWithin_of_mem_nhds (dWin.isOpen.mem_nhds hz)
  have h2 : ∀ᶠ w in 𝓝[≠] z, (quantum r'.2.1 n').embed w ≠ pole := by
    by_cases hp : (quantum r'.2.1 n').embed z = pole
    · filter_upwards [h1, self_mem_nhdsWithin] with w hw hne h0
      rw [P212.pD] at hw
      exact hne (t'.fits.2 (D_cB hw) (D_cB hz') (h0.trans hp.symm))
    · exact ((quantum r'.2.1 n').continuous_embed.continuousAt.eventually_ne hp).filter_mono nhdsWithin_le_nhds
  filter_upwards [h1, h2] with w a b using key w a b

/-- **Good pairs show the same branches.** -/
theorem branch_good {N : ℝ → Set (Fld dWin)}
    (hN : ∀ c c', ∀ J ∈ N c, ∀ J' ∈ N c', Show c J = Show c' J' → S44.crit (S44.chordField c 1 (-1) J) = S44.crit (S44.chordField c' 1 (-1) J'))
    {r r' : Tour} (g : Good N r) (g' : Good N r') (hv : SameView r r') (hS : SameSides r r') {n n' : ℕ} (hc : SameCaller r r' n n')
    (he : SameEnds r r' n n') (k : ℕ) : SameBranch r r' n n' k := by
  obtain ⟨hn, hn', hr, -⟩ := hc
  have v := g.shows.charts n hn
  have v' := g'.shows.charts n' hn'
  obtain ⟨a, ha, hu⟩ := exists_change v v' hr (by rw [g.shows.real, g'.shows.real, hv.1])
  have hcells := cells_same g.seen g'.seen g.iso g'.iso (by rw [← g.loops, ← g'.loops, hv.2]) hS hn hn' (domain_eq v v' hr).symm ha
  have G := g.nodes n k hn (he.2 k).1
  have G' := g'.nodes n' k hn' (he.2 k).2.1
  obtain ⟨m, k1, k2⟩ := similar_of_show hN G G' (g.near n k hn G) (g'.near n' k hn' G') (mark_change v ha he.1.1 he.1.2.1 he.1.2.2)
    (mark_change v ha (he.2 k).1 (he.2 k).2.1 (he.2 k).2.2) hu hcells
  exact branch_similar G G' k1 k2 (f := (quantum r.2.1 n).embed) (f' := (quantum r'.2.1 n').embed) ha.2.2

/-- **`P1832.Gap7`.** -/
theorem Gap7_of (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hJ : CriticalFK.S44.R_jumpNodes)
    (hl : CriticalFK.S44.Q13_layer) (hs : CriticalFK.S43.U6_1a_signs) : CriticalFK.P1832.Gap7 := by
  intro Λ q hΛp hΛ hq
  have h1 : S10.U6_1a := P201.U6_1a_new
  have H : P1761.WallInputs := ⟨h1, hs, hC, P202.U6_1c_disk_of h1, P200.U6_1c_removal_of, h6⟩
  obtain ⟨N, n1, n2, n3⟩ := exists_det hl ref_marks
  have hF := field_ae hC h6 (ae_fair h1 h6.1 h6.2.1) hΛ hq
  refine ⟨{r | Good N r}, ?_, fun r g r' g' hv hS n n' hc he k => branch_good n3 g g' hv hS hc he k⟩
  filter_upwards [seen_ae hC h6 hΛ hq, hq.shown, P1889.exploration_walls H h9 inferInstance hΛ hq,
    disks_ae (R := fun m k => NoIso (fullLayer dWin m k)) (fun z => no_iso z) hq hF, nodes_good hJ hq hF, near_good n1 n2 hq hF] with r a b c d e f
  refine ⟨a, b, ?_, d, e, f⟩
  obtain ⟨w, hw, hP⟩ := c
  have e1 : P1832.loops r.1 = unmarked w.2 := hP.loops
  rw [e1, P801.unmarked_eq_of_sameLoops hP.good.valid (hP.good.nice.valid false) (P208.sameSystem_sameLoops hP.good.same), hw]
  rfl

end CriticalFK.P1864
#print axioms CriticalFK.P1864.Gap7_of
