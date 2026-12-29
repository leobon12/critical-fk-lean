import CriticalFK.P158Geo
import CriticalFK.P158Nodes
import CriticalFK.P158Law

/-! The areas of the children of a node, sample by sample. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P158
open S01 S05 S07 P156

variable {c s : ℝ} {w : RecursiveInput × ST3.LoopCollection}

/-- The area measure of a disk. -/
def am (d : S05.D) : Measure ℂ := d.1.2.1

instance (d : S05.D) : IsFiniteMeasure (am d) := inferInstanceAs (IsFiniteMeasure (d.1.2.1 : Measure ℂ))

theorem fine_null {d : S05.D} (H : Fine d.1) : am d IGBlueprint.Dᶜ = 0 := by
  have hD : points dWin = IGBlueprint.D := by rw [P104.ptsD, P104.ball_eq]
  have h := (P47.criticalChaos_local (unitField 2 d.1)).1
  rw [am, H.2, ← hD]; exact h

theorem fine_aem {d : S05.D} (H : Fine d.1) {f : ℂ → ℂ} (hf : ContinuousOn f IGBlueprint.D) :
    AEMeasurable f (am d) := by
  have hD : points dWin = IGBlueprint.D := by rw [P104.ptsD, P104.ball_eq]
  have h := (P47.criticalChaos_local (unitField 2 d.1)).1
  rw [am, H.2]; exact P53.aemeasurable_on_support h (hD ▸ hf)

theorem chart_open {U : Set ℂ} {f : ℂ → ℂ} (hf : IsComponentChart U f) (hU : U ⊆ IGBlueprint.D) : IsOpen U := by
  have hc : MoT.Conf f dWin dWin := P104.comp_conf hf hU
  have hD : points dWin = IGBlueprint.D := by rw [P104.ptsD, P104.ball_eq]
  rw [← hf.2.image_eq, ← hD]; exact MoT.S03A4.conf_opn hc _ subset_rfl dWin.isOpen

/-- The area read through the fallback chart. -/
def jk : ℝ := ((pulledDisk 2 (geometricMarks 0 0).1.1 (fun _ => 0)).2.1 : Measure ℂ).real univ

/-- The cut disks fill disjoint open regions. -/
def Cuts (b : CriticalBranch) (U : ℕ → Set ℂ) : Prop :=
  (∀ n ch, b.exploration.offspring n = some ch → IsComponentChart (U n) ch.chart ∧ U n ⊆ IGBlueprint.D ∧
    Fine ch.disk.1 ∧ (am ch.disk).map ch.chart = (am b.parent.disk).restrict (U n)) ∧
  ∀ n m ch ch', b.exploration.offspring n = some ch → b.exploration.offspring m = some ch' → n ≠ m →
    Disjoint (U n) (U m)

theorem cuts_of {p : CutSample} (H : Fine p.1.1.1)
    (hj : ∀ n ch, (cutReadout 2 p).exploration.offspring n = some ch → ar ch.disk ≠ jk) :
    Cuts (cutReadout 2 p) fun n => bornRegion p.1 p.2 (rationalPoint n) := by
  refine ⟨fun n ch h => ?_, fun n m ch ch' h h' hnm => child_disjoint h h' hnm⟩
  obtain ⟨h1, h2, h3⟩ := child_data h
  have h4 : IsComponentChart (bornRegion p.1 p.2 (rationalPoint n)) ch.chart := by
    refine h1.resolve_right fun e => hj n ch h ?_
    unfold ar jk
    rw [h3, e, junk_state p.1.1.1 (geometricMarks 0 0).1.1]
  obtain ⟨h5, h6⟩ := fine_pulled H h4 h2
  exact ⟨h4, h2, by rw [h3]; exact h5, by unfold am; rw [h3]; exact h6⟩

/-- What holds for almost every sample. -/
structure Nice (s c : ℝ) (w : RecursiveInput × ST3.LoopCollection) : Prop where
  alg : Alg s c w
  root : Fine w.1.1.1
  junk : ∀ a, w ∈ Lb c a → ar (jumpBranch c w a).parent.disk ≠ jk

theorem state_of (hw : Alg s c w) {a : List ℕ} (ha : w ∈ Lb c a) :
    ∃ v st, jumpNode c w a = some v ∧ treeStates c w.1 v = some st := by
  induction a using List.reverseRecOn with
  | nil => exact ⟨[], _, rfl, rfl⟩
  | append_singleton a k ih =>
    rw [Lb_snoc] at ha
    obtain ⟨v, st, h1, h2⟩ := ih ha.2
    obtain ⟨n, ch, -, -, h3, h4, -⟩ := (node_snoc hw ha.2 h1 h2).2 k ha.1
    exact ⟨_, _, h3, h4⟩

/-- The children of a labelled node of a nice sample. -/
theorem node_cuts (hw : Nice s c w) {a : List ℕ} {v : Node} {st : LaunchState} (ha : w ∈ Lb c a)
    (hv : jumpNode c w a = some v) (hst : treeStates c w.1 v = some st) (hF : Fine st.branch.parent.disk.1) :
    ∃ U, Cuts st.branch U := by
  obtain ⟨p, hp⟩ := state_cut v st hst
  obtain ⟨hb, hs⟩ := node_snoc hw.alg ha hv hst
  have hM := (hw.alg a ha).2.2
  rw [hb] at hM
  have hj : ∀ n ch, st.branch.exploration.offspring n = some ch → ar ch.disk ≠ jk := by
    intro n ch h
    obtain ⟨k, hk, hc⟩ := child_label hM h
    have hk' : lj k (pth c a w) ≠ 0 := by unfold pth; rw [hb]; exact hk
    obtain ⟨n', ch', c1, c2, -, -, c5⟩ := hs k hk'
    have e : n' = n := Option.some.inj (c1.symm.trans hc)
    subst e
    have e2 : ch' = ch := Option.some.inj (c2.symm.trans h)
    subst e2
    have h6 := hw.junk (a ++ [k]) (by rw [Lb_snoc]; exact ⟨hk', ha⟩)
    rw [c5] at h6; exact h6
  rw [hp] at hj hF ⊢
  exact ⟨_, cuts_of hF hj⟩

/-- The disk of every node is fine. -/
theorem node_fine (hw : Nice s c w) (a : List ℕ) (ha : w ∈ Lb c a) :
    Fine (jumpBranch c w a).parent.disk.1 := by
  induction a using List.reverseRecOn with
  | nil => exact hw.root
  | append_singleton a k ih =>
    rw [Lb_snoc] at ha
    obtain ⟨v, st, h1, h2⟩ := state_of hw.alg ha.2
    obtain ⟨hb, hs⟩ := node_snoc hw.alg ha.2 h1 h2
    have hF := ih ha.2
    rw [hb] at hF
    obtain ⟨U, hU⟩ := node_cuts hw ha.2 h1 h2 hF
    obtain ⟨n, ch, -, h3, -, -, h5⟩ := hs k ha.1
    rw [h5]; exact (hU.1 n ch h3).2.2.1

/-- The union of the regions of the children. -/
def Wh (b : CriticalBranch) (U : ℕ → Set ℂ) : Set ℂ := ⋃ n ∈ {n | (b.exploration.offspring n).isSome}, U n

theorem child_area {b : CriticalBranch} {U : ℕ → Set ℂ} (hU : Cuts b U) {n : ℕ} {ch : PinchDisk S05.D}
    (h : b.exploration.offspring n = some ch) : ar ch.disk = (am b.parent.disk).real (U n) := by
  obtain ⟨h1, h2, h3, h4⟩ := hU.1 n ch h
  have h5 := congrArg (fun m : Measure ℂ => m univ) h4
  simp only [Measure.map_apply_of_aemeasurable (fine_aem h3 h1.1.continuousOn) .univ, preimage_univ,
    Measure.restrict_apply_univ] at h5
  exact congrArg ENNReal.toReal h5

/-- Finitely many children have at most the area of the union. -/
theorem children_area (hw : Nice s c w) {a : List ℕ} {v : Node} {st : LaunchState} (ha : w ∈ Lb c a)
    (hv : jumpNode c w a = some v) (hst : treeStates c w.1 v = some st) {U : ℕ → Set ℂ}
    (hU : Cuts st.branch U) (S : Finset ℕ) (hS : ∀ k ∈ S, lj k (pth c a w) ≠ 0) :
    ∑ k ∈ S, ar (jumpBranch c w (a ++ [k])).parent.disk ≤ (am st.branch.parent.disk).real (Wh st.branch U) := by
  obtain ⟨hb, hs⟩ := node_snoc hw.alg ha hv hst
  have hM := (hw.alg a ha).2.2
  rw [hb] at hM
  have hx : ∀ k, ∃ n, k ∈ S → ∃ ch, cutIndex st.branch k = some n ∧
      st.branch.exploration.offspring n = some ch ∧ (jumpBranch c w (a ++ [k])).parent.disk = ch.disk := by
    intro k
    by_cases hk : k ∈ S
    · obtain ⟨n, ch, c1, c2, -, -, c5⟩ := hs k (hS k hk)
      exact ⟨n, fun _ => ⟨ch, c1, c2, by rw [c5]; rfl⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose N hN using hx
  have hlj : ∀ k ∈ S, lj k (branchPath st.branch) ≠ 0 := fun k hk => by
    have := hS k hk; unfold pth at this; rwa [hb] at this
  have hd : PairwiseDisjoint (↑S) fun k => U (N k) := by
    intro k hk k' hk' hne
    obtain ⟨ch, b1, b2, -⟩ := hN k hk
    obtain ⟨ch', d1, d2, -⟩ := hN k' hk'
    refine hU.2 _ _ ch ch' b2 d2 fun e => hne ?_
    exact label_inj hM (hlj k hk) (hlj k' hk') b1 (by rw [e]; exact d1)
  have hm : ∀ k ∈ S, MeasurableSet (U (N k)) := fun k hk => by
    obtain ⟨ch, -, b2, -⟩ := hN k hk
    obtain ⟨h1, h2, -⟩ := hU.1 _ ch b2
    exact (chart_open h1 h2).measurableSet
  have he : ∑ k ∈ S, ar (jumpBranch c w (a ++ [k])).parent.disk =
      (am st.branch.parent.disk).real (⋃ k ∈ S, U (N k)) := by
    rw [measureReal_biUnion_finset hd hm]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨ch, -, b2, b3⟩ := hN k hk
    rw [b3]; exact child_area hU b2
  rw [he]
  refine measureReal_mono (iUnion₂_subset fun k hk => ?_)
  obtain ⟨ch, -, b2, -⟩ := hN k hk
  exact subset_biUnion_of_mem (u := U) (show N k ∈ {n | (st.branch.exploration.offspring n).isSome} by
    simp [b2])

end CriticalFK.P158
