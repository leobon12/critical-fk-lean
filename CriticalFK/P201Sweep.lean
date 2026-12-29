import CriticalFK.P201Core

/-! P201: the stopped half-layer tree of S10 is the iterated filling of the active cells:
nodes of length `k+1` are the active cells of the `k`-th layer. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace IGBlueprint CriticalFK.S10
open scoped Classical

namespace CriticalFK.P201

variable {U : Window} {c : ℝ} {h : Fld U}

/-- The labels which are not terminal. -/
def Act0 (c : ℝ) : Set ℝ := {s | s ≠ (c - 2) * heightGap ∧ s ≠ (c + 2) * heightGap}

/-- The layers of the sweep, starting from the first half-layer. -/
def MM (U : Window) (c : ℝ) : ℕ → Fld U → Layer
  | 0 => halfLayer U c
  | k + 1 => fillA U (Act0 c) (HH heightGap heightGap) (MM U c k)

/-- The node of a cell. -/
def nd (U : Window) (h : Fld U) (a : Layer) (n : ℕ) : HalfNode :=
  ⟨cel (off U a) n, a.label n / heightGap, restrictField (cel (off U a) n) h, true, true⟩

theorem act0_iff {s : ℝ} : s ∈ Act0 c ↔ s / heightGap ≠ c - 2 ∧ s / heightGap ≠ c + 2 := by
  have hg := gap_pos.ne'
  unfold Act0
  simp only [mem_ofPred_eq, ne_eq, div_eq_iff hg]

theorem node_congr {V V' : Window} (e : V = V') {W : Window} (g : Fld W) (d : ℝ) (p q : Bool) :
    (⟨V, d, restrictField V g, p, q⟩ : HalfNode) = ⟨V', d, restrictField V' g, p, q⟩ := by
  subst e; rfl

theorem child_live {N : HalfNode} {i : ℕ}
    (hc : (nextHalf c N i).present = true ∧ (nextHalf c N i).active = true) :
    (N.present = true ∧ N.active = true) ∧
      idx (off N.domain (halfLayer N.domain N.mean N.field)) i ∧
      (halfLayer N.domain N.mean N.field).label i ∈ Act0 c := by
  have h1 : (N.present = true ∧ N.active = true ∧
    CellIndex N.domain (halfLayer N.domain N.mean N.field) i) := of_decide_eq_true hc.1
  have h2 := of_decide_eq_true hc.2
  exact ⟨⟨h1.1, h1.2.1⟩, h1.2.2, act0_iff.2 h2.2⟩

theorem child_eq {N : HalfNode} {i : ℕ} (hN : N.present = true ∧ N.active = true)
    (h1 : idx (off N.domain (halfLayer N.domain N.mean N.field)) i)
    (h2 : (halfLayer N.domain N.mean N.field).label i ∈ Act0 c) :
    nextHalf c N i = ⟨cel (off N.domain (halfLayer N.domain N.mean N.field)) i,
      (halfLayer N.domain N.mean N.field).label i / heightGap,
      restrictField (cel (off N.domain (halfLayer N.domain N.mean N.field)) i) N.field, true, true⟩ := by
  have hl : N.present = true ∧ N.active = true ∧
    CellIndex N.domain (halfLayer N.domain N.mean N.field) i := ⟨hN.1, hN.2, h1⟩
  have e1 : (nextHalf c N i).present = true := decide_eq_true hl
  have e2 : (nextHalf c N i).active = true := decide_eq_true ⟨hl, act0_iff.1 h2⟩
  have e : nextHalf c N i = ⟨cell N.domain (halfLayer N.domain N.mean N.field) i,
      (halfLayer N.domain N.mean N.field).label i / heightGap,
      restrictField (cell N.domain (halfLayer N.domain N.mean N.field) i) N.field,
      (nextHalf c N i).present, (nextHalf c N i).active⟩ := rfl
  rw [e, e1, e2]
  exact node_congr (cell_eq _ _ _) _ _ _ _

theorem nd_half (a : Layer) (n : ℕ) (hn : SelAt U (Act0 c) a n) :
    halfLayer (nd U h a n).domain (nd U h a n).mean (nd U h a n).field =
      FF U (Act0 c) (HH heightGap heightGap) n a h := by
  rw [FF, ite_eq_left hn]
  show twoValued (cel (off U a) n) (a.label n / heightGap * heightGap) heightGap heightGap _ = _
  rw [div_mul_cancel₀ _ gap_pos.ne']; rfl

/-- The cells inside a filled cell are the cells of its layer. -/
theorem fill_cel {Sel : Set ℝ} {x : Rec} {z : ℂ} (hz : z ∈ SW U Sel (fun _ => True) x)
    (hs : x.1.label (ix (off U x.1) z) ∈ Sel) :
    cel (SW U Sel (fun _ => True) x) (ix (SW U Sel (fun _ => True) x) z) =
      cel (off (cel (off U x.1) (ix (off U x.1) z)) (x.2 (ix (off U x.1) z)))
        (ix (off (cel (off U x.1) (ix (off U x.1) z)) (x.2 (ix (off U x.1) z))) z) := by
  set S := SW U Sel (fun _ => True) x
  set i := ix (off U x.1) z
  set O := off (cel (off U x.1) i) (x.2 i)
  have hzO : z ∈ O := ⟨mem_cel_ix hz.1, hz.2 ⟨trivial, hs⟩⟩
  have hOS : (O : Set ℂ) ⊆ S := by
    rintro w ⟨h1, h2⟩
    obtain ⟨h3, h4, -⟩ := mem_cel.1 h1
    refine ⟨h3, fun _ => ?_⟩
    rw [h4]; exact h2
  obtain ⟨h1, h2⟩ := ix_spec hz
  obtain ⟨h3, h4⟩ := ix_spec hzO
  rw [cel_idx h1, cel_idx h3]
  apply Opens.ext
  show connectedComponentIn (S : Set ℂ) _ = connectedComponentIn (O : Set ℂ) _
  rw [connectedComponentIn_eq h2, connectedComponentIn_eq h4]
  refine Subset.antisymm ?_ (connectedComponentIn_mono _ hOS)
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hz) fun w hw => ?_
  have h5 : ix (off U x.1) w = i := ix_conn isPreconnected_connectedComponentIn
    (fun v hv => SW_le x (connectedComponentIn_subset _ _ hv)) (mem_connectedComponentIn hz) hw
  have h6 : w ∈ S := connectedComponentIn_subset _ _ hw
  refine ⟨h5 ▸ mem_cel_ix h6.1, ?_⟩
  have h7 := h6.2
  rw [h5] at h7
  exact h7 ⟨trivial, hs⟩

/-- Nodes and cells. -/
def Match (U : Window) (c : ℝ) (h : Fld U) (k : ℕ) (a : Layer) : Prop :=
  (∀ w : List ℕ, w.length = k + 1 → (sweepNode U c h w).present = true ∧ (sweepNode U c h w).active = true →
    ∃ n, SelAt U (Act0 c) a n ∧ sweepNode U c h w = nd U h a n) ∧
  ∀ n, SelAt U (Act0 c) a n → ∃ w : List ℕ, w.length = k + 1 ∧ sweepNode U c h w = nd U h a n

theorem sweep_snoc (w : List ℕ) (i : ℕ) : sweepNode U c h (w ++ [i]) = nextHalf c (sweepNode U c h w) i := by
  simp [sweepNode, List.foldl_append]

theorem root_half : halfLayer (rootNode U c h).domain (rootNode U c h).mean (rootNode U c h).field =
    halfLayer U c h := rfl

theorem match_zero : Match U c h 0 (halfLayer U c h) := by
  constructor
  · intro w hw hp
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hw
    have h1 := child_live (N := rootNode U c h) (i := i) hp
    exact ⟨i, h1.2, child_eq (N := rootNode U c h) ⟨rfl, rfl⟩ h1.2.1 h1.2.2⟩
  · intro n hn
    exact ⟨[n], rfl, child_eq (N := rootNode U c h) ⟨rfl, rfl⟩ hn.1 hn.2⟩

/-- The child of a cell node, as a node of the filled layer. -/
theorem match_child {a : Layer} {n i : ℕ} (hn : SelAt U (Act0 c) a n)
    {g : Layer} (hg : g = FF U (Act0 c) (HH heightGap heightGap) n a h)
    (hi : idx (off (cel (off U a) n) g) i) (hl : g.label i ∈ Act0 c)
    {V : Window} (hV : V = cel (off (cel (off U a) n) g) i) {d : ℝ} (hd : d = g.label i) :
    nextHalf c (nd U h a n) i = ⟨V, d / heightGap, restrictField V h, true, true⟩ := by
  have e := nd_half (h := h) a n hn
  rw [← hg] at e
  have h1 : idx (off (nd U h a n).domain (halfLayer (nd U h a n).domain (nd U h a n).mean
    (nd U h a n).field)) i := by rw [e]; exact hi
  have h2 : (halfLayer (nd U h a n).domain (nd U h a n).mean (nd U h a n).field).label i ∈ Act0 c := by
    rw [e]; exact hl
  rw [child_eq ⟨rfl, rfl⟩ h1 h2, e]
  subst hV hd
  show (⟨cel (off (cel (off U a) n) g) i, g.label i / heightGap,
    restrictField (cel (off (cel (off U a) n) g) i) (restrictField (cel (off U a) n) h),
    true, true⟩ : HalfNode) = _
  rw [Lib.N21_2.restrictField_trans ((cel_le _ _).trans (off_le _ _)) ((cel_le _ _).trans (off_le _ _))]

theorem match_succ {k : ℕ} {A : Fld U → Layer}
    (hG : GR U (Act0 c) (recA U (Act0 c) (HH heightGap heightGap) A h)) (hm : Match U c h k (A h)) :
    Match U c h (k + 1) (fillA U (Act0 c) (HH heightGap heightGap) A h) := by
  set x := recA U (Act0 c) (HH heightGap heightGap) A h with hx
  have hoff : off U (fillA U (Act0 c) (HH heightGap heightGap) A h) = SW U (Act0 c) (fun _ => True) x :=
    off_fill hG
  have hx1 : x.1 = A h := rfl
  constructor
  · intro w hw hp
    obtain ⟨v, i, rfl⟩ : ∃ (v : List ℕ) (i : ℕ), w = v ++ [i] := by
      rcases List.eq_nil_or_concat w with rfl | ⟨v, i, rfl⟩
      · simp at hw
      · exact ⟨v, i, by simp⟩
    have hv : v.length = k + 1 := by simpa using hw
    rw [sweep_snoc] at hp ⊢
    have h1 := child_live hp
    obtain ⟨n, hn, e⟩ := hm.1 v hv h1.1
    have e2 : halfLayer (sweepNode U c h v).domain (sweepNode U c h v).mean (sweepNode U c h v).field =
        x.2 n := by rw [e]; exact nd_half _ _ hn
    have h2 := h1.2.1
    have h3 := h1.2.2
    rw [e2] at h2 h3
    have e3 : (sweepNode U c h v).domain = cel (off U (A h)) n := by rw [e]; rfl
    rw [e3] at h2
    change idx (off (cel (off U x.1) n) (x.2 n)) i at h2
    -- the point
    have hz1 : rationalPoint i ∈ cel (off U x.1) n := off_le _ _ h2.1
    obtain ⟨hz2, hz3, -⟩ := mem_cel.1 hz1
    have hzS : rationalPoint i ∈ SW U (Act0 c) (fun _ => True) x :=
      ⟨hz2, fun _ => by rw [hz3]; exact h2.1.2⟩
    have hs : x.1.label (ix (off U x.1) (rationalPoint i)) ∈ Act0 c := by rw [hz3]; exact hn.2
    have hlab := fill_label hzS
    have hcel := fill_cel hzS hs
    rw [ite_eq_left hs, hz3, ix_rat h2] at hlab
    rw [hz3, ix_rat h2] at hcel
    refine ⟨ix (SW U (Act0 c) (fun _ => True) x) (rationalPoint i), ⟨?_, ?_⟩, ?_⟩
    · rw [hoff]; exact (ix_spec hzS).1
    · show (fillL U (Act0 c) x).label _ ∈ _
      rw [hlab]; exact h3
    · rw [e]
      refine match_child hn rfl h2 h3 ?_ hlab
      rw [hoff]; exact hcel
  · rintro m ⟨hm1, hm2⟩
    rw [hoff] at hm1
    have hzS : rationalPoint m ∈ SW U (Act0 c) (fun _ => True) x := hm1.1
    have hlab := fill_label hzS
    rw [ix_rat hm1] at hlab
    have hm2' : (fillL U (Act0 c) x).label m ∈ Act0 c := hm2
    by_cases hs : x.1.label (ix (off U x.1) (rationalPoint m)) ∈ Act0 c
    · rw [ite_eq_left hs] at hlab
      have hcel := fill_cel hzS hs
      rw [ix_rat hm1] at hcel
      set n := ix (off U x.1) (rationalPoint m)
      have hn : SelAt U (Act0 c) (A h) n := ⟨(ix_spec hzS.1).1, hs⟩
      have hzO : rationalPoint m ∈ off (cel (off U x.1) n) (x.2 n) :=
        ⟨mem_cel_ix hzS.1, hzS.2 ⟨trivial, hs⟩⟩
      obtain ⟨w, hw, e⟩ := hm.2 n hn
      refine ⟨w ++ [ix (off (cel (off U x.1) n) (x.2 n)) (rationalPoint m)], by simp [hw], ?_⟩
      rw [sweep_snoc, e]
      have h9 : (x.2 n).label (ix (off (cel (off U x.1) n) (x.2 n)) (rationalPoint m)) ∈ Act0 c := by
        rw [← hlab]; exact hm2'
      refine match_child hn rfl (ix_spec hzO).1 h9 ?_ hlab
      rw [hoff]; exact hcel
    · rw [ite_eq_right hs] at hlab
      rw [hlab] at hm2'
      exact absurd hm2' hs

/-- What is drawn is the trace of the layer. -/
theorem drawn_eq {k : ℕ} (hG : ∀ j < k, GR U (Act0 c) (recA U (Act0 c) (HH heightGap heightGap) (MM U c j) h))
    (hr : frontier (points U) ⊆ (halfLayer U c h).trace) :
    Match U c h k (MM U c k h) ∧ drawnHalfLayers U c h (k + 1) = (MM U c k h).trace := by
  induction k with
  | zero =>
    refine ⟨match_zero, ?_⟩
    have hA : closure (halfLayer U c h).trace = (halfLayer U c h).trace :=
      (halfLayer U c h).closed.isClosed.closure_eq
    show closure _ = (halfLayer U c h).trace
    refine Subset.antisymm ?_ ?_
    · rw [← hA]
      refine closure_mono (union_subset hr ?_)
      refine iUnion_subset fun w => iUnion_subset fun hw => iUnion_subset fun _ => ?_
      obtain rfl : w = [] := List.length_eq_zero_iff.1 (Nat.lt_one_iff.1 hw)
      exact Subset.rfl
    · refine subset_closure.trans (closure_mono ?_)
      intro z hz
      refine Or.inr (mem_iUnion.2 ⟨[], mem_iUnion.2 ⟨Nat.one_pos, mem_iUnion.2 ⟨⟨rfl, rfl⟩, hz⟩⟩⟩)
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => hG j (hj.trans k.lt_succ_self)
    refine ⟨match_succ (hG k k.lt_succ_self) h1, ?_⟩
    have e1 : drawnHalfLayers U c h (k + 1 + 1) = closure (drawnHalfLayers U c h (k + 1) ∪
        ⋃ w : List ℕ, ⋃ (_ : w.length = k + 1),
          ⋃ (_ : (sweepNode U c h w).present = true ∧ (sweepNode U c h w).active = true),
            (halfLayer (sweepNode U c h w).domain (sweepNode U c h w).mean (sweepNode U c h w).field).trace) := by
      have cc : ∀ X Y : Set ℂ, closure (closure X ∪ Y) = closure (X ∪ Y) := fun X Y => by
        rw [closure_union, closure_closure, ← closure_union]
      unfold drawnHalfLayers
      rw [cc]
      congr 1
      rw [union_assoc]
      congr 1
      ext z
      simp only [mem_union, mem_iUnion]
      constructor
      · rintro ⟨w, hw, hp, hz⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hw with hw | hw
        · exact Or.inl ⟨w, hw, hp, hz⟩
        · exact Or.inr ⟨w, hw, hp, hz⟩
      · rintro (⟨w, hw, hp, hz⟩ | ⟨w, hw, hp, hz⟩)
        · exact ⟨w, hw.trans (Nat.lt_succ_self _), hp, hz⟩
        · exact ⟨w, hw ▸ Nat.lt_succ_self _, hp, hz⟩
    rw [e1, h2]
    show _ = closure ((MM U c k h).trace ∪ ⋃ n ∈ {n | SelAt U (Act0 c) (MM U c k h) n},
      (FF U (Act0 c) (HH heightGap heightGap) n (MM U c k h) h).trace)
    congr 2
    ext z
    simp only [mem_iUnion, exists_prop, mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, hp, hz⟩
      obtain ⟨n, hn, e⟩ := h1.1 w hw hp
      rw [e, nd_half _ _ hn] at hz
      exact ⟨n, hn, hz⟩
    · rintro ⟨n, hn, hz⟩
      obtain ⟨w, hw, e⟩ := h1.2 n hn
      refine ⟨w, hw, by rw [e]; exact ⟨rfl, rfl⟩, ?_⟩
      rw [e, nd_half _ _ hn]; exact hz

/-- What is completed is the filling with full layers. -/
theorem completed_eq {k : ℕ} (hG : ∀ j < k, GR U (Act0 c) (recA U (Act0 c) (HH heightGap heightGap) (MM U c j) h))
    (hr : frontier (points U) ⊆ (halfLayer U c h).trace) :
    completedHalfLayers U c h (k + 1) =
      (fillA U (Act0 c) (HH (2 * heightGap) (2 * heightGap)) (MM U c k) h).trace := by
  obtain ⟨h1, h2⟩ := drawn_eq hG hr
  rw [fillA_trace]
  unfold completedHalfLayers
  rw [h2]
  congr 2
  have key : ∀ n, fullLayer (nd U h (MM U c k h) n).domain (nd U h (MM U c k h) n).mean
      (nd U h (MM U c k h) n).field = twoValued (cel (off U (MM U c k h)) n) ((MM U c k h).label n)
        (2 * heightGap) (2 * heightGap) (restrictField (cel (off U (MM U c k h)) n) h) := fun n => by
    show twoValued _ ((MM U c k h).label n / heightGap * heightGap) _ _ _ = _
    rw [div_mul_cancel₀ _ gap_pos.ne']; rfl
  ext z
  simp only [mem_iUnion, exists_prop, mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, hp, hz⟩
    obtain ⟨n, hn, e⟩ := h1.1 w hw hp
    rw [e, key] at hz
    exact ⟨n, hn, hz⟩
  · rintro ⟨n, hn, hz⟩
    obtain ⟨w, hw, e⟩ := h1.2 n hn
    refine ⟨w, hw, by rw [e]; exact ⟨rfl, rfl⟩, ?_⟩
    rw [e, key]; exact hz

end CriticalFK.P201
