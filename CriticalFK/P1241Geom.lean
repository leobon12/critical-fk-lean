import CriticalFK.P1166Interior
import CriticalFK.P1165Integral
import CriticalFK.P1241Fair

/-! P1241: on a good sample, the ancestors of a node, the regions cut off by the loops of the
nodes, and the masses of a test in them. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1241
open S10 P38 P201 P203 P1084 P1165 P1166

/-- The nonempty addresses above an address, itself included. -/
def anc : List ℕ → Finset (List ℕ)
  | [] => ∅
  | i :: t => insert (i :: t) (anc t)

theorem mem_anc {s u : List ℕ} : s ∈ anc u ↔ s ≠ [] ∧ s <:+ u := by
  induction u with
  | nil => simp [anc]
  | cons i t ih =>
    rw [anc, Finset.mem_insert, ih, List.suffix_cons_iff]
    constructor
    · rintro (rfl | h)
      · exact ⟨List.cons_ne_nil _ _, Or.inl rfl⟩
      · exact ⟨h.1, Or.inr h.2⟩
    · rintro ⟨h, rfl | h'⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h, h'⟩

theorem card_anc (u : List ℕ) : (anc u).card ≤ u.length := by
  induction u with
  | nil => simp [anc]
  | cons i t ih =>
    exact (Finset.card_insert_le _ _).trans (by simpa using ih)

theorem cons_notMem_anc (i : ℕ) (t : List ℕ) : i :: t ∉ anc t := fun h => by
  have := (mem_anc.1 h).2.length_le
  simp at this

/-- What is used of almost every sample. -/
structure Fine (U : Window) (c : ℝ) (h : Fld U) : Prop where
  good : Good U c h
  geom : NestingGeometry U c h
  null : ∀ n, volume ((generationLayer U c n h).trace ∩ points U) = 0

theorem ae_fine (hF : S43.U6_1a) {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), Fine U c h := by
  filter_upwards [ae_good hF hU c, s43_ae_nestingGeometry hF hU c,
    ae_all_iff.2 fun n => (generationLayer_reveals hF hU c n).reg] with h h1 h2 h3
  exact ⟨h1, h2, fun n => (h3 n).2.2.1⟩

/-- Sign of the step into a node. -/
def pos (U : Window) (c : ℝ) (h : Fld U) (s : List ℕ) : Bool :=
  decide ((nodeWall U c h s).leftPoint = pole)

variable {U : Window} {c : ℝ} {h : Fld U}

theorem active_suffix {s u : List ℕ} (hs : s <:+ u) (hu : ActiveNode U c h u) :
    ActiveNode U c h s := by
  induction u with
  | nil => rw [List.suffix_nil.1 hs]; exact hu
  | cons i t ih =>
    rcases List.suffix_cons_iff.1 hs with rfl | h'
    · exact hu
    · exact ih h' hu.1

theorem domain_suffix {s u : List ℕ} (hs : s <:+ u) :
    points (nodeState U c h u).1 ⊆ points (nodeState U c h s).1 := by
  induction u with
  | nil => rw [List.suffix_nil.1 hs]
  | cons i t ih =>
    rcases List.suffix_cons_iff.1 hs with rfl | h'
    · exact Subset.rfl
    · exact (node_domain_subset_parent U c h t i).trans (ih h')

theorem suffix_of_mem_le (hf : Fine U c h) {s u : List ℕ} (hs : ActiveNode U c h s)
    (hu : ActiveNode U c h u) (hl : s.length ≤ u.length) {z : ℂ}
    (hz : z ∈ points (nodeState U c h s).1) (hw : z ∈ points (nodeState U c h u).1) : s <:+ u := by
  have h1 : u.drop (u.length - s.length) <:+ u := List.drop_suffix _ _
  have h2 := active_unique (A := fun n => generationLayer U c n h) hf.good.cells s
    (u.drop (u.length - s.length)) (by rw [List.length_drop]; omega) hs (active_suffix h1 hu) z hz
    (domain_suffix h1 hw)
  rwa [h2]

/-- Cells of nodes which are not above each other are disjoint. -/
theorem disjoint_cells (hf : Fine U c h) {s u : List ℕ} (hs : ActiveNode U c h s)
    (hu : ActiveNode U c h u) (h1 : ¬ s <:+ u) (h2 : ¬ u <:+ s) :
    Disjoint (points (nodeState U c h s).1) (points (nodeState U c h u).1) := by
  refine disjoint_left.2 fun z hz hw => ?_
  rcases le_total s.length u.length with hl | hl
  · exact h1 (suffix_of_mem_le hf hs hu hl hz hw)
  · exact h2 (suffix_of_mem_le hf hu hs hl hw hz)

theorem step_pos (i : ℕ) (t : List ℕ) : pos U c h (i :: t) = true ↔
    (nodeState U c h t).2 < (nodeState U c h (i :: t)).2 := by
  have h0 : (nodeWall U c h (i :: t)).leftPoint =
      if (nodeState U c h t).2 < (nodeState U c h (i :: t)).2 then pole
        else pt (rationalPoint i) := rfl
  rw [pos, decide_eq_true_iff, h0]
  split_ifs with hh
  · exact iff_of_true rfl hh
  · exact iff_of_false (fun e => OnePoint.coe_ne_infty _ e) hh

/-- The height of a node is the height of its parent plus the signed step. -/
theorem height_step (hg : Good U c h) {i : ℕ} {t : List ℕ} (ha : ActiveNode U c h (i :: t)) :
    (nodeState U c h (i :: t)).2 =
      (nodeState U c h t).2 + 2 * heightGap * sg (pos U c h (i :: t)) := by
  have hgap := heightGap_pos
  have hstep := hg.steps t ha.1 i ha.2
  change (nodeState U c h (i :: t)).2 = (nodeState U c h t).2 - 2 * heightGap ∨
    (nodeState U c h (i :: t)).2 = (nodeState U c h t).2 + 2 * heightGap at hstep
  have hp := step_pos (U := U) (c := c) (h := h) i t
  rcases hstep with hb | hb
  · have h0 : pos U c h (i :: t) = false := by
      rw [← Bool.not_eq_true, hp]; linarith
    rw [h0, hb]; simp [sg]; ring
  · have h0 : pos U c h (i :: t) = true := hp.2 (by linarith)
    rw [h0, hb]; simp [sg]

theorem height_sum (hg : Good U c h) {u : List ℕ} (hu : ActiveNode U c h u) :
    ∑ s ∈ anc u, 2 * heightGap * sg (pos U c h s) = (nodeState U c h u).2 - c := by
  induction u with
  | nil => simp [anc, nodeState]
  | cons i t ih =>
    rw [anc, Finset.sum_insert (cons_notMem_anc i t), ih hu.1, height_step hg hu]
    ring

theorem node_trace (hg : Good U c h) {s : List ℕ} (hn : s ≠ []) (hs : ActiveNode U c h s) :
    (nodeWall U c h s).loop.trace = frontier (onSphere (nodeState U c h s).1) := by
  rw [nodeWall_loop U c h s hn]
  exact (hg.jordan ⟨s, hn, hs⟩).2

/-- Sides of the wall of a node, by the sign. -/
theorem wall_side (hU : Bornology.IsBounded (points U)) (hg : Good U c h) {i : ℕ} {t : List ℕ}
    (ha : ActiveNode U c h (i :: t)) :
    (pos U c h (i :: t) = true →
      (nodeWall U c h (i :: t)).side .right = onSphere (nodeState U c h (i :: t)).1) ∧
    (pos U c h (i :: t) = false →
      (nodeWall U c h (i :: t)).side .left = onSphere (nodeState U c h (i :: t)).1) := by
  have hW := good_valid hU hg (List.cons_ne_nil i t) ha
  have hT := node_trace hg (List.cons_ne_nil i t) ha
  have hq : rationalPoint i ∈ points (nodeState U c h (i :: t)).1 := rationalPoint_mem_cell ha.2
  have hc : IsPreconnected (points (nodeState U c h (i :: t)).1) := by
    change IsPreconnected (points (cell (nodeState U c h t).1 (nodeLayer U c h t) i))
    rw [P202.points_cell ha.2]
    exact isPreconnected_connectedComponentIn
  have hsc := side_cell hW hc hq hT
  refine ⟨fun hp => hsc.1 (decide_eq_true_iff.1 hp), fun hp => hsc.2 ?_⟩
  have h0 : (nodeWall U c h (i :: t)).leftPoint =
      if (nodeState U c h t).2 < (nodeState U c h (i :: t)).2 then pole
        else pt (rationalPoint i) := rfl
  rw [h0, ite_eq_right]
  rw [← step_pos, hp]
  simp

/-- The cell of a node is one side of its loop. -/
theorem node_sides (hU : Bornology.IsBounded (points U)) (hg : Good U c h) {s : List ℕ}
    (hn : s ≠ []) (hs : ActiveNode U c h s) :
    ∃ E, P209.TwoSides (nodeWall U c h s).loop.trace (onSphere (nodeState U c h s).1) E := by
  obtain ⟨i, t, rfl⟩ := List.exists_cons_of_ne_nil hn
  have hW := good_valid hU hg hn hs
  have h1 := wall_side hU hg hs
  cases hp : pos U c h (i :: t)
  · have h2 := P209.sides hW .left
    rw [h1.2 hp] at h2
    exact ⟨_, h2⟩
  · have h2 := P209.sides hW .right
    rw [h1.1 hp] at h2
    exact ⟨_, h2⟩

theorem disjoint_traces (hf : Fine U c h) {s u : List ℕ} (hn : s ≠ []) (hs : ActiveNode U c h s)
    (hm : u ≠ []) (hu : ActiveNode U c h u) (hne : s ≠ u) :
    Disjoint (nodeWall U c h s).loop.trace (nodeWall U c h u).loop.trace := by
  rw [node_trace hf.good hn hs, node_trace hf.good hm hu]
  exact hf.geom.2 (i := ⟨s, hn, hs⟩) (j := ⟨u, hm, hu⟩) fun he => hne (congrArg Subtype.val he)

theorem trace_subset_closure (hg : Good U c h) {s : List ℕ} (hn : s ≠ [])
    (hs : ActiveNode U c h s) :
    (nodeWall U c h s).loop.trace ⊆ closure (onSphere (nodeState U c h s).1) := by
  rw [node_trace hg hn hs]; exact frontier_subset_closure

/-- Loops which are not above `s` cut off their cell. -/
theorem away_off (hU : Bornology.IsBounded (points U)) (hf : Fine U c h) {s u : List ℕ}
    (hn : s ≠ []) (hs : ActiveNode U c h s) (hm : u ≠ []) (hu : ActiveNode U c h u)
    (hsu : ¬ u <:+ s) :
    awayRegion (nodeWall U c h u).loop (nodeWall U c h s).loop =
      onSphere (nodeState U c h u).1 := by
  obtain ⟨E, hE⟩ := node_sides hU hf.good hm hu
  have hne : s ≠ u := fun e => hsu (e ▸ List.suffix_refl _)
  have hT := disjoint_traces hf hn hs hm hu hne
  have hV : Disjoint (onSphere (nodeState U c h u).1) (nodeWall U c h s).loop.trace := by
    by_cases h1 : s <:+ u
    · rw [node_trace hf.good hn hs]
      exact ((disjoint_frontier_iff_isOpen.2 (P202.isOpen_onSphere _)).symm).mono_left
        (image_mono (domain_suffix h1))
    · have hd : Disjoint (onSphere (nodeState U c h u).1) (onSphere (nodeState U c h s).1) :=
        (disjoint_image_iff OnePoint.coe_injective).2 (disjoint_cells hf hu hs hsu h1)
      exact (hd.closure_right (P202.isOpen_onSphere _)).mono_right
        (trace_subset_closure hf.good hn hs)
  have hTE : (nodeWall U c h s).loop.trace ⊆ E := fun x hx => by
    have h1 : x ∈ onSphere (nodeState U c h u).1 ∪ E := hE.union ▸ disjoint_left.1 hT hx
    exact h1.resolve_left fun h2 => hV.le_bot ⟨h2, hx⟩
  obtain ⟨y, hy⟩ := P170.trace_nonempty (nodeWall U c h s).loop
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : z ∈ onSphere (nodeState U c h u).1 ∪ E := hE.union ▸ h1
    refine h3.resolve_right fun h4 => ?_
    rw [hE.symm.compA h4] at h2
    exact h2.le_bot ⟨hTE hy, hy⟩
  · intro hz
    refine ⟨(hE.union.subset (Or.inl hz) : z ∈ (nodeWall U c h u).loop.traceᶜ), ?_⟩
    rw [hE.compA hz]
    exact hV

/-- Loops above `s` cut off the exterior of their cell. -/
theorem away_above (hU : Bornology.IsBounded (points U)) (hf : Fine U c h) {s u : List ℕ}
    (hn : s ≠ []) (hs : ActiveNode U c h s) (hm : u ≠ []) (hu : ActiveNode U c h u)
    (hsu : u <:+ s) (hne : u ≠ s) :
    awayRegion (nodeWall U c h u).loop (nodeWall U c h s).loop =
      (onSphere (nodeState U c h u).1 ∪ (nodeWall U c h u).loop.trace)ᶜ := by
  obtain ⟨E, hE⟩ := node_sides hU hf.good hm hu
  have hT := disjoint_traces hf hm hu hn hs hne
  have hTV : (nodeWall U c h s).loop.trace ⊆ onSphere (nodeState U c h u).1 := fun x hx => by
    have h1 := closure_mono (image_mono (domain_suffix hsu)) (trace_subset_closure hf.good hn hs hx)
    change x ∈ closure (onSphere (nodeState U c h u).1) at h1
    rw [hE.closureA] at h1
    exact h1.resolve_right fun h2 => hT.le_bot ⟨h2, hx⟩
  obtain ⟨y, hy⟩ := P170.trace_nonempty (nodeWall U c h s).loop
  have hEq : (onSphere (nodeState U c h u).1 ∪ (nodeWall U c h u).loop.trace)ᶜ = E := by
    ext z
    rw [compl_union, ← hE.union]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact (h1 h2).elim
      · exact h2
    · exact fun hz => ⟨fun h1 => hE.disj.le_bot ⟨h1, hz⟩, Or.inr hz⟩
  rw [hEq]
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : z ∈ onSphere (nodeState U c h u).1 ∪ E := hE.union ▸ h1
    refine h3.resolve_left fun h4 => ?_
    rw [hE.compA h4] at h2
    exact h2.le_bot ⟨hTV hy, hy⟩
  · intro hz
    refine ⟨(hE.union.subset (Or.inr hz) : z ∈ (nodeWall U c h u).loop.traceᶜ), ?_⟩
    rw [hE.symm.compA hz]
    exact hE.disj.symm.mono_right hTV

end CriticalFK.P1241
