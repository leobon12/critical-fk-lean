import CriticalFK.P211Prop
import CriticalFK.P212Image
import CriticalFK.P212Literature
import CriticalFK.S10DefsCapture

/-! P212: the second half-layer near a compact set is found by finitely many level lines and the loops which
they meet; deterministic part. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint Metric
open scoped Classical
namespace CriticalFK.P212
open S10 P211

/-- The half-cells of a node are a null family. -/
def Null (N : HalfNode) : Prop := ∀ ε > 0,
  {i | CellIndex N.domain (HL N) i ∧ ε ≤ diam (closure (points (cell N.domain (HL N) i)))}.Finite

/-- What is used of the first two generations. -/
structure Gen (N : HalfNode) : Prop where
  bdd : Bornology.IsBounded (points N.domain)
  nice : Nice N
  null : Null N
  child : ∀ j, CellIndex N.domain (HL N) j → Nice (ch N j) ∧ Null (ch N j)
  grand : ∀ j i, CellIndex N.domain (HL N) j → CellIndex (ch N j).domain (HL (ch N j)) i →
    Nice (ch (ch N j) i)

/-- A half-cell of each sign at every interior point of the half-layer. -/
theorem side_cell {N : HalfNode} (hb : Bornology.IsBounded (points N.domain)) (hl : Link N) (hn : Null N)
    (b : Bool) {z : ℂ} (hz : z ∈ points N.domain) (hzA : z ∈ (HL N).trace) :
    ∃ i, CellIndex N.domain (HL N) i ∧ (ch N i).mean = N.mean + sg b ∧ z ∈ closure (points (ch N i).domain) := by
  obtain ⟨r, hr, hrz⟩ := Metric.isOpen_iff.1 N.domain.isOpen z hz
  set S := {i | CellIndex N.domain (HL N) i ∧ r / 2 ≤ diam (closure (points (cell N.domain (HL N) i)))} with hS
  have hSf : S.Finite := hn (r / 2) (by positivity)
  by_contra hc
  push Not at hc
  have hE : IsClosed (⋃ i ∈ S ∩ {i | (ch N i).mean = N.mean + sg b}, closure (points (ch N i).domain)) :=
    (hSf.subset inter_subset_left).isClosed_biUnion fun i _ => isClosed_closure
  have hzE : z ∉ ⋃ i ∈ S ∩ {i | (ch N i).mean = N.mean + sg b}, closure (points (ch N i).domain) := by
    simp only [mem_iUnion, not_exists]
    exact fun i hi h => hc i hi.1.1 hi.2 h
  obtain ⟨n, h1, h2⟩ := P201.exists_bl (isOpen_ball.inter hE.isOpen_compl)
    ⟨mem_ball_self (show 0 < r / 2 by positivity), hzE⟩
  obtain ⟨i, k, l, hi, hm, ⟨m, hm1, hm2⟩, -, hk, -⟩ :=
    hl b n (fun w hw => hrz (ball_subset_ball (by linarith) (h2 hw).1)) ⟨z, hzA, h1⟩
  obtain ⟨u, hu, hu'⟩ := not_subset.1 hk
  have huc : u ∈ closure (points (ch N i).domain) := closure_mono inter_subset_left hu
  have hbd : Bornology.IsBounded (closure (points (ch N i).domain)) :=
    (hb.subset (P202.cell_le' _ _ _)).closure
  have h3 : dist (rationalPoint m) u ≤ diam (closure (points (ch N i).domain)) :=
    dist_le_diam_of_mem hbd (subset_closure hm1) huc
  have h4 : r ≤ dist u z := by
    by_contra h; exact hu' (hrz (mem_ball.2 (not_le.1 h)))
  have h5 : dist (rationalPoint m) z < r / 2 := (h2 hm2).1
  have h6 := dist_triangle_left u z (rationalPoint m)
  refine (h2 hm2).2 (mem_iUnion₂.2 ⟨i, ⟨⟨hi, ?_⟩, hm⟩, subset_closure hm1⟩)
  show r / 2 ≤ diam (closure (points (ch N i).domain))
  linarith

/-- A half-cell reaches the frontier. -/
theorem touch_cell {N : HalfNode} (hr : Reach N) {i : ℕ} (hi : CellIndex N.domain (HL N) i) :
    ∃ w ∈ closure (points (ch N i).domain), w ∈ frontier (points N.domain) := by
  obtain ⟨w, hw, hw'⟩ := not_subset.1 (hr i hi)
  exact ⟨w, hw, mem_fr.2 ⟨closure_mono (P202.cell_le' _ _ _) hw, hw'⟩⟩

theorem child_mean {N : HalfNode} (h : Two N) {j : ℕ} (hj : CellIndex N.domain (HL N) j) :
    (ch N j).mean = N.mean - 1 ∨ (ch N j).mean = N.mean + 1 := label_div (h.A.lab j hj)

variable {h : Fld dWin} {c : ℝ}

/-- The second drawn layer. -/
theorem drawn_two (hT : Two (rootNode dWin c h)) : drawnHalfLayers dWin c h 2 =
    closure (frontier D ∪ ((halfLayer dWin c h).trace ∪ ⋃ j, ⋃ (_ : CellIndex dWin (halfLayer dWin c h) j),
      (HL (ch (rootNode dWin c h) j)).trace)) := by
  have hroot : (sweepNode dWin c h []).present = true ∧ (sweepNode dWin c h []).active = true := ⟨rfl, rfl⟩
  have hlive : ∀ j, CellIndex dWin (halfLayer dWin c h) j →
      (sweepNode dWin c h [j]).present = true ∧ (sweepNode dWin c h [j]).active = true := fun j hj => by
    have hm : (sweepNode dWin c h [j]).mean = c - 1 ∨ (sweepNode dWin c h [j]).mean = c + 1 := child_mean hT hj
    exact ⟨decide_eq_true ⟨rfl, rfl, hj⟩, decide_eq_true ⟨⟨rfl, rfl, hj⟩,
      fun e => by change (sweepNode dWin c h [j]).mean = _ at e; rcases hm with h | h <;> linarith,
      fun e => by change (sweepNode dWin c h [j]).mean = _ at e; rcases hm with h | h <;> linarith⟩⟩
  unfold drawnHalfLayers
  rw [pD]
  congr 2
  ext z
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨a, ha, hl, hz⟩
    match a, ha with
    | [], _ => exact Or.inl hz
    | [j], _ => exact Or.inr ⟨j, (of_decide_eq_true hl.1 : _ ∧ _ ∧ _).2.2, hz⟩
  · rintro (hz | ⟨j, hj, hz⟩)
    · exact ⟨[], by simp, hroot, hz⟩
    · exact ⟨[j], by simp, hlive j hj, hz⟩

/-- The set found by one line: the points of the line and the rims of the loops which it meets. -/
def found (c : ℝ) (h : Fld dWin) (p : Curve) : Set ℂ :=
  {z | pt z ∈ p.trace} ∪ ⋃ n ∈ metLoops dWin (fullLayer dWin c h) p.trace,
    frontier (points (cell dWin (fullLayer dWin c h) n))

section main
variable (G : Gen (rootNode dWin c h))
include G

theorem Gen.two : ∀ j, CellIndex dWin (halfLayer dWin c h) j → Two (ch (rootNode dWin c h) j) ∧
    ∀ i, CellIndex (ch (rootNode dWin c h) j).domain (HL (ch (rootNode dWin c h) j)) i →
      Two (ch (ch (rootNode dWin c h) j) i) :=
  fun j hj => ⟨(G.child j hj).1.1, fun i hi => (G.grand j i hj hi).1⟩

theorem Gen.two' : ∀ j, CellIndex dWin (halfLayer dWin c h) j → Two (ch (rootNode dWin c h) j) ∧
    ∀ i, CellIndex (ch (rootNode dWin c h) j).domain (HL (ch (rootNode dWin c h) j)) i →
      (ch (ch (rootNode dWin c h) j) i).mean = c → Two (ch (ch (rootNode dWin c h) j) i) :=
  fun j hj => ⟨(G.child j hj).1.1, fun i hi _ => (G.grand j i hj hi).1⟩

/-- The rim of a loop which has a point on the half-layer lies in the second drawn layer. -/
theorem rim_drawn {n : ℕ} (hn : CellIndex dWin (fullLayer dWin c h) n) {w : ℂ}
    (hw : w ∈ frontier (points (cell dWin (fullLayer dWin c h) n))) (hwA : w ∈ (halfLayer dWin c h).trace) :
    ∃ j i, CellIndex dWin (halfLayer dWin c h) j ∧
      CellIndex (ch (rootNode dWin c h) j).domain (HL (ch (rootNode dWin c h) j)) i ∧
      cell dWin (fullLayer dWin c h) n = (ch (ch (rootNode dWin c h) j) i).domain := by
  obtain ⟨j, i, hj, hi, hs⟩ := locate G.nice.5 (N := rootNode dWin c h) hn
  refine ⟨j, i, hj, hi, ?_⟩
  by_cases hm : (ch (ch (rootNode dWin c h) j) i).mean = c
  · exfalso
    obtain ⟨m, hm1, hm2⟩ := in_ret G.nice.5 G.two' hj hi hm hn hs
    have h1 := (G.grand j i hj hi).2 m hm1
    have hm3 : cell dWin (fullLayer dWin c h) n = _ := hm2
    rw [hm3] at hw
    have h2 := P214.cell_subset _ _ _ (P202.cell_le' _ _ _ (h1 (frontier_subset_closure hw)))
    exact h2.2 hwA
  · exact in_term G.nice.5 G.two' hj hi hm hn hs

/-- What a line on the half-layer finds lies in the second drawn layer. -/
theorem found_drawn {p : Curve} (hp : ∀ z ∈ D, pt z ∈ p.trace → z ∈ (halfLayer dWin c h).trace)
    (hin : p.trace ⊆ closure disc) : found c h p ⊆ drawnHalfLayers dWin c h 2 := by
  rw [drawn_two G.nice.1]
  rintro z (hz | hz)
  · by_cases hzD : z ∈ D
    · exact subset_closure (Or.inr (Or.inl (hp z hzD hz)))
    · refine subset_closure (Or.inl ?_)
      have h1 := hin hz
      rw [Lib.N77_4Narrow.pt_closedBall_eq] at h1
      obtain ⟨w, hw, e⟩ := h1
      rw [← P202.pt_inj e] at hzD ⊢
      rw [frontier_D, mem_sphere]
      exact le_antisymm hw (not_lt.1 hzD)
  · obtain ⟨n, ⟨hn, _, ⟨w, hw, rfl⟩, hwp⟩, hz⟩ := mem_iUnion₂.1 hz
    have hwD : w ∈ D := pD ▸ G.nice.2 n hn (frontier_subset_closure hw)
    obtain ⟨j, i, hj, hi, e⟩ := rim_drawn G hn hw (hp w hwD hwp)
    rw [e] at hz
    exact subset_closure (Or.inr (Or.inr (mem_iUnion₂.2 ⟨j, hj,
      frontier_cell (G.child j hj).1.1.A.frontier i hz⟩)))

/-- Lines which cover the half-layer near compact sets find the second layer near compact sets. -/
theorem drawn_found {p : ℕ → Curve}
    (hp : ∀ L : Set ℂ, IsCompact L → L ⊆ D → ∃ M : ℕ, ∀ z ∈ L, z ∈ (halfLayer dWin c h).trace →
      ∃ k < M, pt z ∈ (p k).trace) {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ M : ℕ, drawnHalfLayers dWin c h 2 ∩ K ⊆ closure (frontier D ∪ ⋃ k ∈ Finset.range M, found c h (p k)) := by
  obtain ⟨δ', hδ', hsub⟩ := hK.exists_cthickening_subset_open isOpen_ball hKD
  set δ := δ' / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hfr : ∀ {z : ℂ} {j : ℕ}, z ∈ D → z ∈ frontier (points (ch (rootNode dWin c h) j).domain) →
      z ∈ (halfLayer dWin c h).trace := fun {z j} _ hz => frontier_cell G.nice.1.A.frontier j hz
  -- a terminal cell which touches the half-layer on the line `k` is met by it
  have key : ∀ {j i : ℕ}, CellIndex dWin (halfLayer dWin c h) j →
      CellIndex (ch (rootNode dWin c h) j).domain (HL (ch (rootNode dWin c h) j)) i →
      (ch (ch (rootNode dWin c h) j) i).mean ≠ c → ∃ w ∈ D, w ∈ (halfLayer dWin c h).trace ∧
        w ∈ closure (points (ch (ch (rootNode dWin c h) j) i).domain) ∧ ∀ k, pt w ∈ (p k).trace →
          frontier (points (ch (ch (rootNode dWin c h) j) i).domain) ⊆ found c h (p k) := by
    intro j i hj hi hm
    obtain ⟨w, hw, hw'⟩ := touch_cell (G.child j hj).1.3 hi
    obtain ⟨n, hn, e⟩ := term_cell G.nice.5 G.two' hj hi hm
    have e' : (ch (ch (rootNode dWin c h) j) i).domain = cell dWin (fullLayer dWin c h) n := e
    have hwD : w ∈ D := pD ▸ G.nice.2 n hn (e ▸ hw)
    refine ⟨w, hwD, hfr hwD hw', hw, fun k hk z hz => Or.inr (mem_iUnion₂.2 ⟨n, ⟨hn, pt w, ⟨w, ?_, rfl⟩, hk⟩, e' ▸ hz⟩)⟩
    rw [← e', mem_fr]
    exact ⟨hw, fun h => (mem_fr.1 hw').2 (P202.cell_le' _ _ _ h)⟩
  -- the big terminal cells
  let B : Set (ℕ × ℕ) := {q | CellIndex dWin (halfLayer dWin c h) q.1 ∧
    CellIndex (ch (rootNode dWin c h) q.1).domain (HL (ch (rootNode dWin c h) q.1)) q.2 ∧
    (ch (ch (rootNode dWin c h) q.1) q.2).mean ≠ c ∧
    δ ≤ diam (closure (points (ch (ch (rootNode dWin c h) q.1) q.2).domain))}
  have hB : B.Finite := by
    have h1 := G.null δ hδ0
    refine (h1.biUnion (t := fun j => (fun i => (j, i)) '' {i | CellIndex (ch (rootNode dWin c h) j).domain
      (HL (ch (rootNode dWin c h) j)) i ∧ δ ≤ diam (closure (points (cell (ch (rootNode dWin c h) j).domain
        (HL (ch (rootNode dWin c h) j)) i)))}) fun j hj => ((G.child j hj.1).2 δ hδ0).image _).subset ?_
    rintro ⟨j, i⟩ ⟨a1, a2, -, a4⟩
    refine mem_iUnion₂.2 ⟨j, ⟨a1, a4.trans ?_⟩, i, ⟨a2, a4⟩, rfl⟩
    exact diam_mono (closure_mono (P202.cell_le' _ _ _)) (G.bdd.subset (P202.cell_le' _ _ _)).closure
  have hBk : ∀ q : ℕ × ℕ, ∃ k, q ∈ B → frontier (points (ch (ch (rootNode dWin c h) q.1) q.2).domain) ⊆
      found c h (p k) := by
    intro q
    by_cases hq : q ∈ B
    · obtain ⟨w, hwD, hwA, -, hk⟩ := key hq.1 hq.2.1 hq.2.2.1
      obtain ⟨M, hM⟩ := hp {w} isCompact_singleton (singleton_subset_iff.2 hwD)
      obtain ⟨k, -, h1⟩ := hM w rfl hwA
      exact ⟨k, fun _ => hk k h1⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose κ hκ using hBk
  obtain ⟨M1, hM1⟩ := hp _ hK.cthickening hsub
  obtain ⟨M2, hM2⟩ := (hB.image κ).bddAbove
  refine ⟨max M1 (M2 + 1), ?_⟩
  set Q := frontier D ∪ ⋃ k ∈ Finset.range (max M1 (M2 + 1)), found c h (p k) with hQ
  have hfound : ∀ k, k < max M1 (M2 + 1) → found c h (p k) ⊆ Q := fun k hk z hz =>
    Or.inr (mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk, hz⟩)
  have hhalf : ∀ z ∈ cthickening δ' K, z ∈ (halfLayer dWin c h).trace → z ∈ Q := fun z hz hzA => by
    obtain ⟨k, hk, h1⟩ := hM1 z hz hzA
    exact hfound k (lt_of_lt_of_le hk (le_max_left _ _)) (Or.inl h1)
  rintro z ⟨hz, hzK⟩
  rw [drawn_two G.nice.1] at hz
  have h1 := isOpen_thickening.inter_closure (s := thickening δ K) ⟨self_subset_thickening hδ0 K hzK, hz⟩
  refine closure_mono ?_ h1
  rintro z ⟨hzt, hz | hz | hz⟩
  · exact Or.inl hz
  · exact hhalf z (thickening_subset_cthickening _ _ (thickening_mono (by linarith) _ hzt)) hz
  obtain ⟨j, hj, hz⟩ := mem_iUnion₂.1 hz
  have hz2 : z ∈ cthickening δ' K := thickening_subset_cthickening _ _ (thickening_mono (by linarith) _ hzt)
  have hzD : z ∈ D := hsub hz2
  by_cases hzV : z ∈ points (ch (rootNode dWin c h) j).domain
  swap
  · exact hhalf z hz2 (hfr hzD (mem_fr.2 ⟨(G.child j hj).1.1.A.closure hz, hzV⟩))
  -- a terminal cell at the point
  obtain ⟨b, hb⟩ : ∃ b : Bool, (ch (rootNode dWin c h) j).mean + sg b ≠ c := by
    have hm : (ch (rootNode dWin c h) j).mean = c - 1 ∨ (ch (rootNode dWin c h) j).mean = c + 1 := child_mean G.nice.1 hj
    rcases hm with e | e
    · exact ⟨false, by rw [e]; simp only [sg]; intro h; norm_num at h; linarith⟩
    · exact ⟨true, by rw [e]; simp only [sg]; intro h; norm_num at h; linarith⟩
  have hbj : Bornology.IsBounded (points (ch (rootNode dWin c h) j).domain) := G.bdd.subset (P202.cell_le' _ _ _)
  obtain ⟨i, hi, hm, hzi⟩ := side_cell hbj (G.child j hj).1.4 (G.child j hj).2 b hzV hz
  have hmc : (ch (ch (rootNode dWin c h) j) i).mean ≠ c := by rw [hm]; exact hb
  have hzf : z ∈ frontier (points (ch (ch (rootNode dWin c h) j) i).domain) :=
    mem_fr.2 ⟨hzi, fun h => (P214.cell_subset _ _ _ h).2 hz⟩
  by_cases hd : δ ≤ diam (closure (points (ch (ch (rootNode dWin c h) j) i).domain))
  · have hq : (j, i) ∈ B := ⟨hj, hi, hmc, hd⟩
    exact hfound (κ (j, i)) (lt_of_lt_of_le (Nat.lt_succ_of_le (hM2 (mem_image_of_mem κ hq))) (le_max_right _ _))
      (hκ (j, i) hq hzf)
  · obtain ⟨w, hwD, hwA, hwc, hk⟩ := key hj hi hmc
    have h2 : dist w z < δ := lt_of_le_of_lt
      (dist_le_diam_of_mem (hbj.subset (P202.cell_le' _ _ _)).closure hwc hzi) (not_le.1 hd)
    obtain ⟨u, hu, hu'⟩ := mem_thickening_iff.1 hzt
    have hwt : w ∈ cthickening δ' K := by
      refine thickening_subset_cthickening _ _ (mem_thickening_iff.2 ⟨u, hu, ?_⟩)
      have := dist_triangle w z u
      linarith
    obtain ⟨k, hkM, h3⟩ := hM1 w hwt hwA
    exact hfound k (lt_of_lt_of_le hkM (le_max_left _ _)) (hk k h3 hzf)
end main

end CriticalFK.P212
