import CriticalFK.P1855Words

/-! P1855: **the cells of a good tour are nested like the addresses** (`nest_of`, deterministic). A cell below a lies in the closed cell of a, because
closed cells are cores (limits of the late descendants); two children of one visit are cut off by one branch, so they are disjoint. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1855
open S10 S11 P223 P227 P231 K13 P1832 P1864
open P1863 (GoodTour seen component_spec)

variable {r : Tour} {V : S12.Address → Visit}

/-! ### Cores below cores -/

theorem encode_cons_le (i : ℕ) (e : S12.Address) : Encodable.encode e ≤ Encodable.encode (i :: e) := by
  rw [Encodable.encode_list_cons]
  exact (Nat.right_le_pair _ _).trans (Nat.le_succ _)

theorem below_kid (a : S12.Address) (i : ℕ) (e : S12.Address) : below' (kid a i) e = below' a (i :: e) := by
  have h1 : ∀ {b : S12.Address}, b ≠ [] → ∀ c, below' b c = b ++ c := fun hb c => by simp [below', hb]
  by_cases ha : a = []
  · subst ha
    have : kid [] i = [i + 1] := by simp [kid, below']
    rw [this, h1 (by simp)]
    simp [below']
  · rw [h1 (kid_ne a i).1, h1 ha, kid_of ha, List.append_assoc]; rfl

theorem core_kid (v : Input) (a : S12.Address) (i : ℕ) : K13.core v (kid a i) ⊆ K13.core v a := by
  refine image_mono (iInter_mono fun n => closure_mono ?_)
  refine iUnion₂_subset fun e ⟨h1, h2⟩ => ?_
  rw [below_kid] at h2 ⊢
  exact subset_biUnion_of_mem (u := fun e => placed v (below' a e)) (show i :: e ∈ {e : S12.Address | n ≤ Encodable.encode e ∧
    (nodeAt v (below' a e)).isSome = true} from ⟨h1.trans (encode_cons_le i e), h2⟩)

/-! ### Pieces of one branch -/

/-- An open part of the disk is open on the sphere. -/
theorem embed_open {n : ℕ} (hf : P223.Fits (quantum r.2.1 n) (caller r.2.1 n).node.domain) {A : Set ℂ} (hA : IsOpen A) (hs : A ⊆ Metric.ball 0 1) :
    IsOpen ((quantum r.2.1 n).embed '' A) := by
  obtain ⟨⟨R, -, hu⟩, hi⟩ := hf
  have h1 : (quantum r.2.1 n).embed '' IGBlueprint.D = R := embed_image hu
  have h2 : (quantum r.2.1 n).embed '' A = R \ (quantum r.2.1 n).embed '' (cB \ A) := by
    have hs' : A ⊆ IGBlueprint.D := hs
    rw [← h1]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨z, hs' hz, rfl⟩, ?_⟩
      rintro ⟨w, ⟨hw, hw'⟩, e⟩
      exact hw' (hi hw (D_cB (hs' hz)) e ▸ hz)
    · rintro ⟨⟨z, hz, rfl⟩, hn⟩
      by_contra h
      exact hn ⟨z, ⟨D_cB hz, fun h' => h ⟨z, h', rfl⟩⟩, rfl⟩
  have hc : IsCompact (cB \ A) := by rw [cB_eq]; exact IsCompact.diff (isCompact_closedBall (0:ℂ) 1) hA
  rw [h2]
  exact hu.2.1.1.sdiff (hc.image (quantum r.2.1 n).continuous_embed).isClosed

/-- A piece which is cut off is open; the pieces at two jumps are disjoint. -/
theorem piece_open {c : S07.CutSample} (h : P1863.Fair c) {n : ℕ} {x : S05.PinchDisk S05.D} (hx : (S07.cutReadout 2 c).exploration.offspring n = some x) :
    x.chart '' Metric.ball 0 1 = S05.bornRegion c.1 c.2 (rationalPoint n) ∧ IsOpen (x.chart '' Metric.ball 0 1) := by
  have him : x.chart '' Metric.ball 0 1 = S05.bornRegion c.1 c.2 (rationalPoint n) := P468.pinchRun_image h.marks (P100.fair h.gen) hx
  refine ⟨him, ?_⟩
  rw [him]
  obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 (show (S05.rawCut 2 c.1 c.2 n).map (S05.pinchChild 2 c.1 c.2) = some x from hx)
  exact P112.comp_open (P104.trace_closed h.gen.tame _) (P149.bornRegion_component (P149.rawCut_component_data hy).2.1)

theorem piece_apart {c : S07.CutSample} (h : P1863.Fair c) {n m : ℕ} {x y : S05.PinchDisk S05.D}
    (hx : (S07.cutReadout 2 c).exploration.offspring n = some x) (hy : (S07.cutReadout 2 c).exploration.offspring m = some y) (hnm : n ≠ m) :
    Disjoint (x.chart '' Metric.ball 0 1) (y.chart '' Metric.ball 0 1) := by
  rw [(piece_open h hx).1, (piece_open h hy).1]
  obtain ⟨x', hx', -⟩ := Option.map_eq_some_iff.1 (show (S05.rawCut 2 c.1 c.2 n).map (S05.pinchChild 2 c.1 c.2) = some x from hx)
  obtain ⟨y', hy', -⟩ := Option.map_eq_some_iff.1 (show (S05.rawCut 2 c.1 c.2 m).map (S05.pinchChild 2 c.1 c.2) = some y from hy)
  exact P149.rawCut_regions_disjoint hx' hy' hnm

/-! ### Tours -/

theorem enters_region {W : Visit} {n : ℕ} {p u : Bool} {z : Sph} (h : W.Enters r.2.1 n p u z) : cell r W = region r n := by
  rw [enters_cell h, h.caller]

/-- The cell of a child is the piece which its jump cuts off. -/
theorem child_cell {X W : Visit} {j : ℝ≥0 × S07.Side} (hc : Child r.2.1 X j W) (hm : Met r.2.1 X.caller) :
    Met r.2.1 W.caller ∧ ∃ x, S07.jumpComponent (X.branch r.2.1) j.1 j.2 = some x ∧
      cell r W = (quantum r.2.1 X.caller).embed '' (x.chart '' Metric.ball 0 1) := by
  obtain ⟨x, hx, hW⟩ := hc
  dsimp only at hW
  split_ifs at hW with h1 h2
  · obtain ⟨n, hn, hE⟩ := hW
    exact ⟨hE.caller ▸ hn.1.1, x, hx, (enters_region hE).trans hn.1.2.2⟩
  · rw [hW]; exact ⟨hm, x, hx, rfl⟩
  · obtain ⟨n, hn, hE⟩ := hW
    exact ⟨hE.caller ▸ hn.1.1, x, hx, (enters_region hE).trans hn.1.2.2⟩

theorem visit_met (h : IsTour r.2 V) : ∀ a, Met r.2.1 (V a).caller := by
  refine address_cases _ ?_ ?_ fun a i ih => ?_
  · rw [h.blue.caller]; exact (h.roots true).1
  · rw [h.red.caller]; exact (h.roots false).1
  · obtain ⟨j, -, hc⟩ := h.children a i
    exact (child_cell hc ih).1

theorem root_apart (x : Sphered) : Disjoint (rootSide x true) (rootSide x false) := by
  unfold rootSide
  by_cases h : K13.markBlue x.1
  · rw [ite_eq_left (by simp [h]), ite_eq_right (by simp [h])]; exact disjoint_sdiff_self_right
  · rw [ite_eq_right (by simp [h]), ite_eq_left (by simp [h])]; exact disjoint_sdiff_self_left

/-- **Cells are nested.** -/
theorem nest_of (hs : Seen r) (hg : GoodTour r) (hR : ∀ b, Met r.2.1 (rootCaller r.2.1 b) ∧ (caller r.2.1 (rootCaller r.2.1 b)).kind = 0 ∧
      region r (rootCaller r.2.1 b) = rootSide r.1.2.1 b) (hV : IsTour r.2 V) (hc : ∀ a, K13.core r.1 a = closure (cell r (V a))) : Nest r V := by
  have hm := visit_met hV
  have fit : ∀ {n}, Met r.2.1 n → P223.Fits (quantum r.2.1 n) (caller r.2.1 n).node.domain := fun hn => (hs.tame _ hn).fits
  have ro : ∀ {n}, Met r.2.1 n → IsOpen (region r n) := fun hn => embed_open (fit hn) Metric.isOpen_ball Subset.rfl
  have ball : ∀ {n k i x}, Met r.2.1 n → (branchOf r.2.1 n k).exploration.offspring i = some x → x.chart '' Metric.ball 0 1 ⊆ Metric.ball 0 1 :=
    fun hn hx => ((hg.fair _ _ hn).cut.point _ _ hx).2.1
  refine ⟨?_, fun a i => ?_, fun a i j hij => ?_, ?_, fun b => lead_zero hs (hR b).1 (hR b).2.1⟩
  · refine address_cases _ ?_ ?_ fun a i ih => ?_
    · rw [enters_region hV.blue]; exact ro (hV.roots true).1
    · rw [enters_region hV.red]; exact ro (hV.roots false).1
    · obtain ⟨j, -, hj⟩ := hV.children a i
      obtain ⟨-, x, hx, e⟩ := child_cell hj (hm a)
      obtain ⟨n, hn, -⟩ := P1863.component_spec hx
      rw [e]
      exact embed_open (fit (hm a)) (piece_open (hg.fair _ (V a).goal (hm a)) hn).2 (ball (hm a) hn)
  · have h1 := core_kid r.1 a i
    rw [hc, hc] at h1
    exact subset_closure.trans h1
  · obtain ⟨j1, c1, h1⟩ := hV.children a i
    obtain ⟨j2, c2, h2⟩ := hV.children a j
    obtain ⟨-, x, hx, e1⟩ := child_cell h1 (hm a)
    obtain ⟨-, y, hy, e2⟩ := child_cell h2 (hm a)
    have hne : j1 ≠ j2 := fun e => by
      subst e
      exact hij (by exact_mod_cast c1.2.1.symm.trans c2.2.1)
    obtain ⟨n, n1, n2, n3⟩ := P1864.component_spec hx
    obtain ⟨m, m1, m2, m3⟩ := P1864.component_spec hy
    have hnm : n ≠ m := fun e => by
      subst e
      obtain rfl : x = y := Option.some.inj (n1.symm.trans m1)
      refine hne (Prod.ext (n2.symm.trans m2) ?_)
      have h3 := n3.symm.trans m3
      cases h4 : j1.2 <;> cases h5 : j2.2 <;> simp_all [S07.toBool]
    have hd := piece_apart (hg.fair _ (V a).goal (hm a)) n1 m1 hnm
    rw [e1, e2]
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    have hcB : ∀ {A : Set ℂ}, A ⊆ Metric.ball 0 1 → A ⊆ cB := fun h z hz => D_cB (h hz)
    have := (fit (hm a)).2 (hcB (ball (hm a) m1) hw) (hcB (ball (hm a) n1) hz) e
    exact disjoint_left.1 hd hz (this ▸ hw)
  · rw [enters_region hV.blue, enters_region hV.red, (hR true).2.2, (hR false).2.2]
    exact root_apart _

end CriticalFK.P1855
