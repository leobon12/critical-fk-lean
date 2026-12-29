import CriticalFK.P1253Root
import CriticalFK.P1282Lifting
import CriticalFK.P1283
import CriticalFK.P1329
import CriticalFK.P505
import CriticalFK.P503DiskEncoding
import CriticalFK.P508Plan

/-! P1253: the balanced recursion in the original sphere has two roots, and every
child has fewer nodes than its parent (`CriticalFK.P508.Gap1`). -/
noncomputable section
open MeasureTheory
open scoped Classical
namespace CriticalFK.P1253
open I01

variable {n : ℕ+} {M : ST1.Decorated n}

/-- The invariant of the recursion: a well-formed code read on an embedded disk. -/
structure Good (z : EmbeddedCode M) : Prop where
  wf : z.1.WellFormed
  rep : Represents z.1 z.2.filling
  geo : P506.DiskGeometry z.2

theorem inheritance : P506.SplitInheritance :=
  P1284.Gap4_of_plan P1328.Gap1_of P1329.Gap2_of

/-- At every code other than the point the chosen surgery exists. -/
theorem split_exists (z : EmbeddedCode M) (hz : Good z) (hp : z.1 ≠ .point) :
    ∃ q, embeddedSplit z.1 z.2 = some q := by
  obtain ⟨c, T⟩ := z
  obtain ⟨hw, hr, hg⟩ := hz
  dsimp only at hw hr hg hp ⊢
  cases c with
  | point => exact (hp rfl).elim
  | bridge a b =>
    obtain ⟨q, hq, -⟩ := P506.embeddedSplit_spec _ T (P1282.Gap2_of n M a b T hw hr hg)
    exact ⟨q, hq⟩
  | ring p s runs a b =>
    obtain ⟨q, hq, -⟩ := P506.embeddedSplit_spec _ T (P1283.Gap3_of n M p s runs a b T hw hr hg)
    exact ⟨q, hq⟩

/-- The children of a split, in the order detached, retained. -/
def ordered (c : F14.DiskCode) (q : EmbeddedDisk M × EmbeddedDisk M) :
    EmbeddedDisk M × EmbeddedDisk M :=
  match c with
  | .bridge a b => if a.perimeter ≤ b.perimeter then (q.1,q.2) else (q.2,q.1)
  | _ => q

theorem split_good (c : F14.DiskCode) (T : EmbeddedDisk M) (hz : Good (c, T)) {q}
    (hq : embeddedSplit c T = some q) :
    Good (c.detached, (ordered c q).1) ∧ Good (c.retained, (ordered c q).2) := by
  have hs := P506.embeddedSplit_certificate hq
  obtain ⟨h1, h2, -, -⟩ := inheritance n M c T q.1 q.2 hz.wf hz.geo hs
  have hd := F14.detached_wf c hz.wf
  have hr := F14.retained_wf c hz.wf
  obtain ⟨-, -, -, -, hs⟩ := hs
  cases c with
  | point => exact hs.elim
  | bridge a b =>
    obtain ⟨ha, hb, -⟩ := hs
    simp only [F14.DiskCode.detached, F14.DiskCode.retained, ordered] at hd hr ⊢
    split_ifs at hd hr ⊢
    · exact ⟨⟨hd, ha, h1⟩, ⟨hr, hb, h2⟩⟩
    · exact ⟨⟨hd, hb, h2⟩, ⟨hr, ha, h1⟩⟩
  | ring p s runs a b =>
    obtain ⟨ha, hb, -⟩ := hs
    exact ⟨⟨hd, ha, h1⟩, ⟨hr, hb, h2⟩⟩

theorem fillings_step (p fuel : ℕ) (c : F14.DiskCode) (T : EmbeddedDisk M)
    (h : F14.InBand p c.perimeter ∧ c ≠ .point) {q} (hq : embeddedSplit c T = some q) :
    balancedFillings p (fuel+1) c T =
      (c.detached, (ordered c q).1) :: balancedFillings p fuel c.retained (ordered c q).2 := by
  simp only [balancedFillings, ite_eq_left h, hq]
  cases c <;> rfl

/-- The fillings read exactly the code recursion of `F14.runSegment`, and stay good. -/
theorem fillings_good (p fuel : ℕ) (c : F14.DiskCode) (T : EmbeddedDisk M) (hz : Good (c, T)) :
    (balancedFillings p fuel c T).map Prod.fst = (F14.runSegment p fuel c).fillings ∧
      ∀ e ∈ balancedFillings p fuel c T, Good e := by
  induction fuel generalizing c T with
  | zero =>
    refine ⟨rfl, ?_⟩
    intro e he
    rw [balancedFillings, List.mem_singleton] at he
    exact he ▸ hz
  | succ fuel ih =>
    by_cases h : F14.InBand p c.perimeter ∧ c ≠ .point
    · obtain ⟨q, hq⟩ := split_exists (c, T) hz h.2
      obtain ⟨h1, h2⟩ := split_good c T hz hq
      obtain ⟨h3, h4⟩ := ih _ _ h2
      rw [fillings_step p fuel c T h hq, F14.runSegment, ite_eq_left h]
      refine ⟨?_, ?_⟩
      · rw [List.map_cons, h3]; rfl
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact h1
        · exact h4 e he
    · rw [balancedFillings, ite_eq_right h, F14.runSegment, ite_eq_right h]
      refine ⟨rfl, ?_⟩
      intro e he
      rw [List.mem_singleton] at he
      exact he ▸ hz

/-- Every child of a good code of positive perimeter is good and has fewer nodes. -/
theorem children_good (z : EmbeddedCode M) (hz : Good z) (hp : 0 < z.1.perimeter) :
    ∀ q ∈ balancedChildren z, Good q ∧ 0 < q.1.perimeter ∧ q.1.nodes < z.1.nodes := by
  intro q hq
  obtain ⟨hq, hpos⟩ := List.mem_filter.mp hq
  obtain ⟨h1, h2⟩ := fillings_good z.1.perimeter (F14.segmentBudget z.1.perimeter) z.1 z.2 hz
  refine ⟨h2 q hq, of_decide_eq_true hpos, ?_⟩
  refine F14.segment_child_nodes_lt z.1.perimeter (F14.segmentBudget z.1.perimeter) z.1 rfl hp
    (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) q.1 ?_
  rw [← h1]
  exact List.mem_map_of_mem hq

theorem nodes_good (fuel : ℕ) (z : EmbeddedCode M) (hz : Good z) (hp : 0 < z.1.perimeter) :
    ∀ q ∈ balancedNodes fuel z, Good q := by
  induction fuel generalizing z with
  | zero => intro q hq; simp [balancedNodes] at hq
  | succ fuel ih =>
    intro q hq
    rw [balancedNodes] at hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hz
    · obtain ⟨y, hy, hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨h1, h2, -⟩ := children_good z hz hp y hy
      exact ih y h1 h2 q hq

/-- A root of perimeter zero is the point; its recursion has no positive code. -/
theorem nodes_zero (fuel : ℕ) (z : EmbeddedCode M) (hz : z.1.WellFormed)
    (hp : z.1.perimeter = 0) : ∀ q ∈ balancedNodes fuel z, q.1.perimeter = 0 := by
  have hc : z.1 = .point := by
    obtain ⟨c, T⟩ := z
    cases c with
    | point => rfl
    | bridge a b => simp [F14.DiskCode.perimeter] at hp
    | ring p s runs a b => exact absurd hp (Nat.ne_of_gt hz.1)
  have hch : balancedChildren z = [] := by
    have hf : ∀ p fuel, balancedFillings p fuel z.1 z.2 = [z] := by
      intro p fuel
      cases fuel with
      | zero => rfl
      | succ fuel => rw [balancedFillings, ite_eq_right (fun h => h.2 hc)]
    rw [balancedChildren, hf]
    simp [hp]
  cases fuel with
  | zero => intro q hq; simp [balancedNodes] at hq
  | succ fuel =>
    intro q hq
    rw [balancedNodes, hch] at hq
    simp only [List.flatMap_nil, List.mem_singleton] at hq
    exact hq ▸ hp

theorem centralStart_false {n : ℕ} (x : FiniteSample n) : (centralStart x).2 = false := by
  unfold centralStart
  split_ifs with h
  · dsimp only
    rw [List.getD_eq_getElem?_getD]
    cases he : (centralFlags x.1.1 (Nat.find h))[⌊x.2 (3,[],1) *
        (centralFlags x.1.1 (Nat.find h)).length⌋₊]? with
    | none => rfl
    | some t =>
      have ht := List.mem_of_getElem? he
      exact ((Finset.mem_filter.mp (Finset.mem_toList.mp ht)).2).1
  · rfl

/-- The two roots exist and are good, for every sample. -/
theorem roots_good (hd : I01.DiskEncoding) {n : ℕ} (x : FiniteSample n) :
    (rootBalancedCodes x).length = 2 ∧ ∀ z ∈ rootBalancedCodes x, Good z := by
  obtain ⟨pair, hp⟩ := P505.embeddedCut_exists P505.ring_law
    (markedLoop ⟨n, x, centralStart x⟩) (centralStart_false x)
  obtain ⟨g1, g2⟩ := embeddedCut_geometry _ (centralStart_false x) hp
  have he : rootBalancedCodes x = [
      (diskCode pair.1.filling.2 (fun i => decide (augmentationSeed x.2 [0,0] i < 1/2)),pair.1),
      (diskCode pair.2.filling.2 (fun i => decide (augmentationSeed x.2 [0,1] i < 1/2)),pair.2)] := by
    unfold rootBalancedCodes
    dsimp only
    rw [hp]
    rfl
  rw [he]
  refine ⟨rfl, ?_⟩
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · have h := hd.1 _ pair.1.filling.2 (fun i => decide (augmentationSeed x.2 [0,0] i < 1/2))
    exact ⟨h.1, h.2.1, g1⟩
  · obtain rfl := List.mem_singleton.mp hz
    have h := hd.1 _ pair.2.filling.2 (fun i => decide (augmentationSeed x.2 [0,1] i < 1/2))
    exact ⟨h.1, h.2.1, g2⟩

/-- Every code of the sphere recursion is good and has positive perimeter. -/
theorem sphere_good (hd : I01.DiskEncoding) {n : ℕ} (x : FiniteSample n) :
    ∀ z ∈ sphereBalancedCodes x, Good z ∧ 0 < z.1.perimeter := by
  intro z hz
  obtain ⟨r, hr, hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨hz, hpos⟩ := List.mem_filter.mp hz
  have hpos : 0 < z.1.perimeter := of_decide_eq_true hpos
  have hg := (roots_good hd x).2 r hr
  rcases Nat.eq_zero_or_pos r.1.perimeter with h0 | h0
  · exact absurd (nodes_zero _ r hg.wf h0 z hz) (Nat.ne_of_gt hpos)
  · exact ⟨nodes_good _ r hg h0 z hz, hpos⟩

/-- The statement holds for every sample, not only almost surely. -/
theorem realization (hd : I01.DiskEncoding) {n : ℕ} (x : FiniteSample n) :
    (rootBalancedCodes x).length = 2 ∧
      ∀ z ∈ sphereBalancedCodes x, ∀ q ∈ balancedChildren z, q.1.nodes < z.1.nodes :=
  ⟨(roots_good hd x).1, fun z hz q hq =>
    (children_good z (sphere_good hd x z hz).1 (sphere_good hd x z hz).2 q hq).2.2⟩

theorem Gap1_of : CriticalFK.P508.Gap1 :=
  fun hd _ _ => Filter.Eventually.of_forall fun x => realization hd x

#print axioms Gap1_of
end CriticalFK.P1253
