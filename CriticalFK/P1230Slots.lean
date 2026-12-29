import CriticalFK.P799Final
import CriticalFK.P910Trace
import CriticalFK.P951

/-! P1230: which step swallows a given old slot, read from split and word. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1230
open I01 S03 S08 S48 P490 P656 P657 P799

/-- What is left of the counts `n` before the step `m` (the counts in `P799.windowsFrom`). -/
def kept (b n : SideLengths) : List F14.Step → ℕ → SideLengths
  | _, 0 => n
  | [], _ + 1 => n
  | a :: w, m + 1 => match lengthStep b a with
    | none => n
    | some c => kept c (clamp n c) w m

theorem windowsFrom_eq : ∀ (w : List F14.Step) (b n : SideLengths) (m : ℕ) (a : F14.Step) (c : SideLengths), w[m]? = some a →
    runLengths b (w.take m) = some c → windowsFrom b n w m = childWindow c (kept b n w m) a
  | [], _, _, _, _, _, h, _ => by simp at h
  | a' :: w, b, n, 0, a, c, h, h' => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    simp only [List.take_zero, runLengths, Option.some.injEq] at h'
    subst h h'
    rfl
  | a' :: w, b, n, m + 1, a, c, h, h' => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.take_succ_cons, runLengths, Option.bind_eq_some_iff] at h'
    obtain ⟨d, h1, h2⟩ := h'
    simp only [windowsFrom, kept, h1]
    exact windowsFrom_eq w d _ m a c h h2

theorem clamp_get (n b : SideLengths) (s : F14.Side) : (clamp n b).get s = min (n.get s) (b.get s) := by cases s <;> rfl

theorem kept_spec : ∀ (w : List F14.Step) (b n : SideLengths) (m : ℕ), (∀ s, n.get s ≤ b.get s) → ∀ s,
    (kept b n w m).get s ≤ n.get s ∧
    (∀ j ≤ m, ∀ c, runLengths b (w.take j) = some c → (kept b n w m).get s ≤ c.get s) ∧
    ((kept b n w m).get s = n.get s ∨ ∃ j ≤ m, ∃ c, runLengths b (w.take j) = some c ∧ (kept b n w m).get s = c.get s)
  | w, b, n, 0, hn, s => by
    have e : kept b n w 0 = n := by cases w <;> rfl
    rw [e]
    refine ⟨le_rfl, fun j hj c hc => ?_, .inl rfl⟩
    obtain rfl : j = 0 := by omega
    simp only [List.take_zero, runLengths, Option.some.injEq] at hc
    subst hc; exact hn s
  | [], b, n, m + 1, hn, s => by
    refine ⟨le_rfl, fun j hj c hc => ?_, .inl rfl⟩
    simp only [List.take_nil, runLengths, Option.some.injEq] at hc
    subst hc; exact hn s
  | a :: w, b, n, m + 1, hn, s => by
    cases h : lengthStep b a with
    | none =>
      simp only [kept, h]
      refine ⟨le_rfl, fun j hj c hc => ?_, .inl trivial⟩
      cases j with
      | zero =>
        simp only [List.take_zero, runLengths, Option.some.injEq] at hc
        subst hc; exact hn s
      | succ j => simp [runLengths, h] at hc
    | some d =>
      simp only [kept, h]
      obtain ⟨h1, h2, h3⟩ := kept_spec w d (clamp n d) m (fun s => by rw [clamp_get]; exact min_le_right _ _) s
      rw [clamp_get] at h1 h3
      refine ⟨h1.trans (min_le_left _ _), fun j hj c hc => ?_, ?_⟩
      · cases j with
        | zero =>
          simp only [List.take_zero, runLengths, Option.some.injEq] at hc
          subst hc; exact (h1.trans (min_le_left _ _)).trans (hn s)
        | succ j =>
          simp only [List.take_succ_cons, runLengths, h, Option.bind_some] at hc
          exact h2 j (by omega) c hc
      · have hs : ∀ {j c}, runLengths d (w.take j) = some c → runLengths b ((a :: w).take (j + 1)) = some c := fun hc => by
          simp only [List.take_succ_cons, runLengths, h, Option.bind_some]; exact hc
        rcases h3 with h3 | ⟨j, hj, c, hc, h4⟩
        · rcases min_choice (n.get s) (d.get s) with h5 | h5
          · exact .inl (h3.trans h5)
          · exact .inr ⟨1, by omega, d, hs (j := 0) (by simp [runLengths]), h3.trans h5⟩
        · exact .inr ⟨j + 1, by omega, c, hs hc, h4⟩

/-- A slot update keeps the common part of the side lists. -/
theorem apply_get {b c : SlotFrame} {i : SlotInstruction} (h : applySlot b i = some c) (s : F14.Side) {m : ℕ}
    (h1 : m < (b.sideList s).length) (h2 : m < (c.sideList s).length) : (c.sideList s)[m]? = (b.sideList s)[m]? := by
  have hr : ∀ (s' : F14.Side) (xs : List ℕ) (a : ℕ), c = b.replace s' xs a →
      (∀ m, m < (b.sideList s').length → m < xs.length → xs[m]? = (b.sideList s')[m]?) → (c.sideList s)[m]? = (b.sideList s)[m]? := by
    rintro s' xs a rfl hx
    cases s' <;> cases s
    · exact hx m h1 h2
    · rfl
    · rfl
    · exact hx m h1 h2
  cases i with
  | bridge s' j paired =>
    change bridgeSlots b s' j paired = some c at h
    rw [P160.bridge_eq] at h
    split_ifs at h with hactive hlength
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, a, ha, h⟩ := h
    split_ifs at h with hpaired
    cases h
    exact hr s' _ a rfl fun m _ h4 => by
      rw [List.length_take] at h4
      exact List.getElem?_take_of_lt (by omega)
  | face s' degree replacement coincide =>
    change faceSlots b s' degree replacement coincide = some c at h
    rw [P160.face_eq] at h
    split_ifs at h with hactive hdegree hmono hgrow
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨a, ha, h⟩ := h
      split_ifs at h with htarget
      cases h
      exact hr s' _ a rfl fun m _ h4 => by
        rw [List.dropLast_eq_take] at h4 ⊢
        rw [List.length_take] at h4
        exact List.getElem?_take_of_lt (by omega)
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨a, ha, h⟩ := h
      cases h
      exact hr s' _ a rfl fun m h3 _ => List.getElem?_append_left h3

variable {k : ℕ} {x : FiniteSample k}

theorem lengths_get (b : SlotFrame) (s : F14.Side) : b.lengths.get s = (b.sideList s).length := by cases s <;> rfl

/-- The state before each step: its lengths, the eligible prefixes, and their slots. -/
theorem trace_state (e : List ℕ) (I : F14.Side → List ℕ) (fuel : ℕ) (z : PeelState (ST1.representative x.1.1)) (n : SideLengths)
    (ho : OldBoundary e z.disk) (hn : SidePrefix e z.frame n) (hI : ∀ s, ∀ m < n.get s, (z.frame.sideList s)[m]? = (I s)[m]?) :
    ∀ i ev, (peelTrace x fuel z)[i]? = some ev → ∃ y, IsPeelEvent x y ev ∧
      runLengths z.frame.lengths (((peelTrace x fuel z).map (·.step)).take i) = some y.frame.lengths ∧
      SidePrefix e y.frame (kept z.frame.lengths n ((peelTrace x fuel z).map (·.step)) i) ∧
      ∀ s, ∀ m < (kept z.frame.lengths n ((peelTrace x fuel z).map (·.step)) i).get s, (y.frame.sideList s)[m]? = (I s)[m]? := by
  induction fuel generalizing z n with
  | zero => simp [peelTrace]
  | succ fuel ih =>
    cases hs : nextPeel x z with
    | none => simp [peelTrace, hs]
    | some a =>
      have ha := nextPeel_some hs
      intro i ev hv
      have ht : peelTrace x (fuel + 1) z = a :: peelTrace x fuel a.after := by simp only [peelTrace, hs]
      rw [ht] at hv ⊢
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
        subst hv
        exact ⟨z, ha, by simp [runLengths], hn, hI⟩
      | succ i =>
        simp only [List.getElem?_cons_succ] at hv
        obtain ⟨y, h1, h2, h3, h4⟩ := ih a.after (clamp n a.after.frame.lengths) (oldBoundary_after ha ho)
          (P951.Gap2_of k x z a ha e n ho hn) (fun s m hm => by
            rw [clamp_get, lt_min_iff, lengths_get] at hm
            rw [apply_get ha.2.2.1 s (hm.1.trans_le (hn s).1) hm.2, hI s m hm.1]) i ev hv
        refine ⟨y, h1, ?_, ?_, ?_⟩
        · simp only [List.map_cons, List.take_succ_cons, runLengths, ha.2.2.2.1, Option.bind_some]; exact h2
        · simp only [List.map_cons, kept, ha.2.2.2.1]; exact h3
        · simp only [List.map_cons, kept, ha.2.2.2.1]; exact h4

theorem mem_bridgeList (b : SlotFrame) (s : F14.Side) (j u : ℕ) :
    u ∈ bridgeList b s j ↔ ∃ m, (b.sideList s).length - j ≤ m ∧ (b.sideList s)[m]? = some u := by
  have h1 : u ∈ bridgeList b s j ↔ u ∈ (b.sideList s).drop ((b.sideList s).length - j) := by cases s <;> simp [bridgeList]
  rw [h1, List.mem_iff_getElem?]
  constructor
  · rintro ⟨i, hi⟩
    rw [List.getElem?_drop] at hi
    exact ⟨_, Nat.le_add_right _ _, hi⟩
  · rintro ⟨m, hm, h2⟩
    exact ⟨m - ((b.sideList s).length - j), by rw [List.getElem?_drop, Nat.add_sub_cancel' hm]; exact h2⟩

theorem sides_disjoint {b : SlotFrame} (hb : b.Valid) {s t : F14.Side} {m n u : ℕ} (h1 : (b.sideList s)[m]? = some u)
    (h2 : (b.sideList t)[n]? = some u) : s = t ∧ m = n := by
  have h3 : (b.left ++ [b.active] ++ b.right.reverse).Nodup := (List.nodup_cons.1 hb).2
  rw [List.nodup_append] at h3
  obtain ⟨h4, h5, h6⟩ := h3
  rw [List.nodup_append] at h4
  have key : ∀ {l : List ℕ}, l.Nodup → l[m]? = some u → l[n]? = some u → m = n := fun hl e1 e2 => by
    obtain ⟨p1, q1⟩ := List.getElem?_eq_some_iff.1 e1
    obtain ⟨p2, q2⟩ := List.getElem?_eq_some_iff.1 e2
    exact hl.getElem_inj_iff.1 (q1.trans q2.symm)
  cases s <;> cases t
  · exact ⟨rfl, key h4.1 h1 h2⟩
  · exact absurd rfl (h6 u (List.mem_append_left _ (List.mem_of_getElem? h1)) u (List.mem_reverse.2 (List.mem_of_getElem? h2)))
  · exact absurd rfl (h6 u (List.mem_append_left _ (List.mem_of_getElem? h2)) u (List.mem_reverse.2 (List.mem_of_getElem? h1)))
  · exact ⟨rfl, key (List.nodup_reverse.1 h5) h1 h2⟩

/-- The slot `u` is kept by the disk of the event. -/
def Keeps (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (ev : PeelEvent (ST1.representative x.1.1)) (u : ℕ) : Prop :=
  (detachedCaller x c ev).fresh = false ∧ u ∈ (detachedCaller x c ev).eligible

/-- **Which step keeps the slot with the number `m` on the side `a`.** -/
theorem keeps_iff (c : FanCaller (ST1.representative x.1.1)) {t : ℕ} (ht : c.target x = some t) {n : SideLengths}
    (ho : OldBoundary c.eligible c.disk)
    (hv : (frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)).Valid)
    (hn : SidePrefix c.eligible (frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)) n)
    {i : ℕ} {ev} (hev : (callerTrace x c)[i]? = some ev) {a : F14.Side} {m u : ℕ}
    (hu : ((frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)).sideList a)[m]? = some u) (hm : m < n.get a) :
    Keeps x c ev u ↔ ∃ j d, ev.step = .bridge a j ∧ runLengths (callerSplit x c) ((callerSteps x c).take i) = some d ∧
      d.get a - j ≤ m ∧ m < (kept (callerSplit x c) n (callerSteps x c) i).get a := by
  set F := frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t) with hF
  have e1 : callerSplit x c = F.lengths := by unfold callerSplit; rw [ht]; rfl
  have e2 : callerTrace x c = peelTrace x (6 * (k + 1) + 1) ⟨c.disk, F⟩ := by unfold callerTrace; rw [ht]; rfl
  have e3 : callerSteps x c = (peelTrace x (6 * (k + 1) + 1) ⟨c.disk, F⟩).map (·.step) := by unfold callerSteps; rw [e2]
  rw [e2] at hev
  obtain ⟨y, h1, h2, h3, h4⟩ := trace_state c.eligible F.sideList _ ⟨c.disk, F⟩ n ho hn (fun _ _ _ => rfl) i ev hev
  rw [e1, e3]
  set K := kept F.lengths n ((peelTrace x (6 * (k + 1) + 1) ⟨c.disk, F⟩).map (·.step)) i with hK
  have hue : u ∈ c.eligible := by
    obtain ⟨p, q⟩ := List.getElem?_eq_some_iff.1 hu
    rw [← q]; exact ((hn a).2 m p).2 hm
  cases hs : ev.step with
  | face s runs => simp [Keeps, detached_face_fresh x c ev s runs hs]
  | bridge s j =>
    have hb := bridgeBoundaries_of k x y ev h1 s j hs
    have hk : Keeps x c ev u ↔ u ∈ ev.child.boundary := by
      unfold Keeps detachedCaller
      rw [hs]
      dsimp only
      split_ifs with h
      · simp only [freshCaller, Bool.true_eq_false, false_and, false_iff]
        intro h5
        have : u ∈ c.eligible.filter (· ∈ ev.child.boundary) := List.mem_filter.2 ⟨hue, by simpa using h5⟩
        rw [h] at this; exact absurd this (List.not_mem_nil)
      · simp [hue]
    rw [hk, hb, mem_bridgeList]
    constructor
    · rintro ⟨m', h5, h6⟩
      obtain ⟨p, q⟩ := List.getElem?_eq_some_iff.1 h6
      have h7 : m' < K.get s := ((h3 s).2 m' p).1 (by rw [q]; exact hue)
      obtain ⟨rfl, rfl⟩ := sides_disjoint hv ((h4 s m' h7).symm.trans h6) hu
      exact ⟨j, _, rfl, h2, by rw [lengths_get]; exact h5, h7⟩
    · rintro ⟨j', d, h5, h6, h7, h8⟩
      cases h5
      obtain rfl := Option.some.inj (h2.symm.trans h6)
      rw [lengths_get] at h7
      exact ⟨m, h7, (h4 a m h8).trans hu⟩

end CriticalFK.P1230
