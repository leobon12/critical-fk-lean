import CriticalFK.P1702Pieces
import CriticalFK.P1480Side
import CriticalFK.P659FaceCoins
import CriticalFK.P1484Run

/-! P1732: a loop passes from a disk to what a step takes off or to what it leaves, or it is the ring of a face step. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1732
open I01 S03 ST1 P874

section one
variable {n : ℕ+} {M : Decorated n}

/-- The loop through a flag. -/
abbrev lp (M : Decorated n) (t : Flag n) : Interface M.1.val M.2 := (interfaceGraph M.1.val M.2).connectedComponentMk t

/-- The loop c runs in the disk D. -/
def In (c : Interface M.1.val M.2) (D : EmbeddedDisk M) : Prop :=
  ∀ t, lp M t = c → (.inl t : TutteSide M) ∈ range D.dart

/-- An exact disk contains with one flag the whole loop through it. -/
theorem in_of {D : EmbeddedDisk M} (hD : P872.Exact D) {t} (ht : (.inl t : TutteSide M) ∈ range D.dart) : In (lp M t) D := by
  intro u hu
  obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hu.symm
  have step : ∀ a b, across M.1.val 1 a = b ∨ across M.1.val (if a.1.1 ∈ M.2 then 0 else 2) a = b →
      (.inl a : TutteSide M) ∈ range D.dart → (.inl b : TutteSide M) ∈ range D.dart := by
    rintro a b (rfl | rfl) ⟨d, hd⟩
    · exact ⟨diskFlip D.filling.2 d, by rw [hD.1, hd]; rfl⟩
    · exact hD.good.has_seam hd
  induction w with
  | nil => exact ht
  | @cons a b _ h w ih =>
    refine ih ?_ (hu.trans (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h))
    obtain ⟨-, h | h⟩ := h
    · exact step a b h ht
    · rcases h with h | h
      · refine step a b (Or.inl ?_) ht
        rw [← h]; exact P70.across_involutive _ _ _
      · refine step a b (Or.inr ?_) ht
        have h' : seam M b = a := h
        rw [← h']; exact P70.seam_involutive M b

theorem trace_cell {c : Interface M.1.val M.2} {D : EmbeddedDisk M} (hD : P872.Exact D) (h : In c D) :
    interfaceTrace M.1.val M.2 c ⊆ D.cell := by
  rintro _ ⟨t, ht, s, rfl⟩
  exact .inl (.inl (mem_iUnion₂.2 ⟨t, (hD.good.flags_iff t).2 (h t ht), _, rfl⟩))

theorem key_inj {t u : Flag n} (h : physicalLoopKey M t = physicalLoopKey M u) : lp M t = lp M u := by
  have key : ∀ t : Flag n, ∃ v, flagNumber v = physicalLoopKey M t ∧ lp M v = lp M t := fun t =>
    Nat.sInf_mem (s := {i : ℕ | ∃ v : Flag n, flagNumber v = i ∧ lp M v = lp M t}) ⟨_, t, rfl, rfl⟩
  obtain ⟨v, h1, h2⟩ := key t
  obtain ⟨w, h3, h4⟩ := key u
  obtain rfl := P656.flagNumber_injective (h1.trans (h.trans h3.symm))
  exact h2.symm.trans h4

/-- A loop which is not the marked one runs in one of the two root disks. -/
theorem in_root {m : MarkedLoop n} {pair} (h : embeddedCut m = some pair) {c} (hc : c ≠ m.loop) :
    In c pair.1 ∨ In c pair.2 := by
  have hx := P872.exact_cut h
  obtain ⟨t, rfl⟩ := c.exists_rep
  suffices hs : (.inl t : TutteSide (representative m.map)) ∈ range pair.1.dart ∨ (.inl t : TutteSide (representative m.map)) ∈ range pair.2.dart from
    hs.imp (in_of hx.1) (in_of hx.2)
  unfold embeddedCut at h
  obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hex
  cases Option.some.inj h
  obtain ⟨hf, hn, hcr, i, -, hi⟩ := hex.choose_spec
  set e := hex.choose
  rcases hd : e (.inl t) with (a | a) | ⟨j, b⟩
  · exact .inl ⟨a, (e.symm_apply_eq).2 hd.symm⟩
  · exact .inr ⟨a, (e.symm_apply_eq).2 hd.symm⟩
  · refine absurd ?_ hc
    have h1 := P659.ring_sideLoop (M := representative m.map) (fun y => e.symm (.inr y)) (fun i => q.1.val i)
      (fun i b => (hcr _).2 (by rw [e.apply_symm_apply]; trivial))
      (fun i => by rw [Equiv.symm_apply_eq, hf, e.apply_symm_apply]; rfl)
      (fun i => by
        rw [eq_comm, Equiv.symm_apply_eq, hn, e.apply_symm_apply]
        exact (ite_eq_left rfl).symm) j b i true
    simp only [← hd, ← hi, e.symm_apply_apply] at h1
    exact (key_inj h1).trans m.onLoop
end one

theorem base_lt {s : F14.Side} {runs : List ℕ} (h : 0 < runs.length) (i : ℕ) : P1351.baseAt s runs i < runs.length := by
  have h1 : ((runWord s runs).take (i + 1)).count true ≤ (runWord s runs).count true := (List.take_sublist _ _).count_le _
  have h2 : (runWord s runs).count true = runs.length := by
    have := P490.run_true s runs
    unfold P490.ct at this
    rw [List.take_length, ← List.countP_eq_length_filter] at this
    exact this
  unfold P1351.baseAt
  split_ifs <;> omega

section two
variable {k : ℕ} {x : FiniteSample k}

/-- **One step.** -/
theorem step_loop {z : PeelState (representative x.1.1)} {a : PeelEvent (representative x.1.1)} (hz : P872.Exact z.disk)
    (ha : IsPeelEvent x z a) {c} (hc : In c z.disk) : In c a.child ∨ In c a.after.disk ∨
      ∃ s runs, a.step = .face s runs ∧ interfaceTrace (representative x.1.1).1.val (representative x.1.1).2 c ⊆ exposedOperation x z a ∧
        (0 < a.child.filling.1 → lp _ a.child.outerFlag = c) := by
  obtain ⟨hx1, hx2⟩ := P872.exact_event hz ha
  obtain ⟨t, rfl⟩ := c.exists_rep
  by_cases h1 : (.inl t : TutteSide (representative x.1.1)) ∈ range a.child.dart
  · exact .inl (in_of hx1 h1)
  by_cases h2 : (.inl t : TutteSide (representative x.1.1)) ∈ range a.after.disk.dart
  · exact .inr (.inl (in_of hx2 h2))
  have n1 : ∀ u, lp _ u = lp _ t → (.inl u : TutteSide (representative x.1.1)) ∉ range a.child.dart :=
    fun u hu h => h1 (in_of hx1 h t hu.symm)
  have n2 : ∀ u, lp _ u = lp _ t → (.inl u : TutteSide (representative x.1.1)) ∉ range a.after.disk.dart :=
    fun u hu h => h2 (in_of hx2 h t hu.symm)
  refine .inr (.inr ?_)
  cases hs : a.step with
  | bridge s j =>
    exfalso
    have hv := ha
    obtain ⟨-, -, -, -, h⟩ := hv
    rw [hs] at h
    split at h
    · obtain ⟨-, -, -, h, -⟩ := h
      obtain ⟨d, hd⟩ := hc t rfl
      have key : ∀ {D E}, EmbeddedBridge z D E → (.inl t : TutteSide (representative x.1.1)) ∈ range D.dart ∪ range E.dart := by
        rintro D E ⟨e, ⟨-, -, hcr, -⟩, hD, hE, -⟩
        obtain ⟨y, rfl⟩ := e.surjective d
        rcases y with (y | y) | y
        · exact .inl ⟨y, (hD y).trans hd⟩
        · exact .inr ⟨y, (hE y).trans hd⟩
        · exact ((hcr _).2 ((hz.2.1 _).2 ⟨t, hd⟩)).elim
      split_ifs at h
      · exact (key h).elim h1 h2
      · exact (key h).elim h2 h1
    · simp_all
    · exact h
  | face s runs =>
    refine ⟨s, runs, rfl, ?_, fun hp => ?_⟩
    all_goals
      obtain ⟨e, ⟨⟨hf, hn, hcr, -⟩, hD, hE⟩, ho, hm⟩ := P1351.panel_face hs ha
      have ring : ∀ u, lp _ u = lp _ t → ∃ y, z.disk.dart (e (.inr y)) = .inl u := fun u hu => by
        obtain ⟨d, hd⟩ := hc u hu
        obtain ⟨y, rfl⟩ := e.surjective d
        rcases y with ((y | y) | y) | y
        · exact absurd ⟨y, (hD y).trans hd⟩ (n1 u hu)
        · exact absurd ⟨y, (hE y).trans hd⟩ (n2 u hu)
        · exact ((hcr _).2 ((hz.2.1 _).2 ⟨u, hd⟩)).elim
        · exact ⟨y, hd⟩
      have next : ∀ i, tutteNext (representative x.1.1) (z.disk.dart (e (.inr (i, (runWord s runs)[i])))) =
          z.disk.dart (e (.inr (i, !(runWord s runs)[i]))) := fun i => by
        rw [← hz.2.2 _ ((hcr (.inr (i, (runWord s runs)[i]))).1 trivial), ← hn]
        have : faceNext a.child.filling.2 a.after.disk.filling.2 (runWord s runs) (.inr (i, (runWord s runs)[i])) = .inr (i, !(runWord s runs)[i]) := ite_eq_left rfl
        rw [this]
      have crossed : ∀ y, ∃ v, z.disk.dart (e (.inr y)) = .inl v := fun y => (hz.2.1 _).1 ((hcr (.inr y)).1 trivial)
    · rintro _ ⟨u, hu, q, rfl⟩
      obtain ⟨⟨i, b⟩, hi⟩ := ring u hu
      simp only [exposedOperation, hs]
      refine .inl (mem_iUnion₂.2 ⟨u, (hm _ _ u).2 ⟨i, Nat.zero_le _, ?_, ?_⟩, _, rfl⟩)
      · rw [ho]; exact base_lt (P1172.event_face ha hs).1 _
      · obtain ⟨v, hv⟩ := crossed (i, (runWord s runs)[i])
        refine ⟨v, hv, ?_⟩
        by_cases hb : b = (runWord s runs)[i]
        · subst hb; rw [Sum.inl.inj (hi.symm.trans hv)]
        · have hb' : b = !(runWord s runs)[i] := by revert hb; cases b <;> cases (runWord s runs)[i] <;> simp
          subst hb'
          have h3 := next i
          rw [hv, hi] at h3
          rw [P874.next_flag h3, P872.triangle_seam]
    · obtain ⟨m, g1, hfb, -⟩ := P1480.slot_letter ha hs hp hp
      have hkeys := P659.ring_sideLoop (M := representative x.1.1) (fun y => z.disk.dart (e (.inr y))) (fun i => (runWord s runs)[i])
        (fun i b => crossed (i, b)) (fun i => by rw [← hz.1, ← hf]; rfl) next
      have hsl := P656.slotDart_spec a.child hp 0
      set d := P656.slotDart a.child hp 0
      have hub : ¬ diskCrossed z.disk.filling.2 (e (.inl (.inl (.inl d)))) := by
        rw [← hcr]; exact P490.Slot.uncrossed ⟨_, hsl⟩
      obtain ⟨q, hq⟩ := P872.uncrossed hz hub
      have hof : a.child.outerFlag = triangleFlag _ q := by
        unfold EmbeddedDisk.outerFlag
        rw [hsl]; dsimp only; rw [hD, hq]
      obtain ⟨v, hv⟩ := crossed (m, true)
      have m1 := hz.2.2 _ ((hcr (.inr (m, true))).1 trivial)
      have m2 : faceNext a.child.filling.2 a.after.disk.filling.2 (runWord s runs) (.inr (m, true)) = .inl (.inl (.inl d)) := by
        refine (ite_eq_right ?_).trans (by rw [hfb]; rfl)
        rw [g1]; simp
      rw [← hn, m2, hv, hq] at m1
      have hvq : triangleOf (representative x.1.1) v = q := by
        simp only [tutteNext] at m1
        split_ifs at m1
        exact (Sum.inr.inj m1).symm
      have hloop : lp _ (triangleFlag _ q) = lp (representative x.1.1) v := by
        rcases P872.triangle_pair (hvq.trans (P872.triangle_flag q).symm) with h | h
        · rw [h]
        · rw [h]; exact P70.seam_component _ v
      obtain ⟨⟨i, b⟩, hi⟩ := ring t rfl
      have hk := hkeys m true i b
      simp only [hv, hi] at hk
      rw [hof, hloop]
      exact key_inj hk
/-- What happens to a loop at one step. -/
def Taken (x : PalmSample) (A : S12.Address) (c : P1655.Ring x) (i : ℕ) (e : PeelEvent (representative x.2.1.1.1)) : Prop :=
  In c e.child ∨ (∃ s runs, e.step = .face s runs) ∧ (∃ z, requestState x A i = some z ∧
    interfaceTrace (representative x.2.1.1.1).1.val (representative x.2.1.1.1).2 c ⊆ exposedOperation x.2.1 z e) ∧
      (0 < e.child.filling.1 → lp _ e.child.outerFlag = c)

/-- What is taken lies in the part which the step takes off. -/
theorem taken_cell {x : PalmSample} {A : S12.Address} {c : P1655.Ring x} {i : ℕ} {e} (he : (requestTrace x A)[i]? = some e)
    (hx : P872.Exact e.child) (h : Taken x A c i e) :
    interfaceTrace (representative x.2.1.1.1).1.val (representative x.2.1.1.1).2 c ⊆ exploredCell x A i (i + 1) := by
  rcases h with h | ⟨-, ⟨z, hz, h⟩, -⟩
  · exact fun q hq => ⟨i, e, le_rfl, Nat.lt_succ_self _, he, .inl (trace_cell hx h hq)⟩
  · exact fun q hq => ⟨i, e, le_rfl, Nat.lt_succ_self _, he, .inr ⟨z, hz, h hq⟩⟩

/-- **A loop in a caller** is taken by a step before l, or it runs in the state l. -/
theorem follow {x : PalmSample} {A : S12.Address} {d} (hd : finiteCaller x A = some d) {c : P1655.Ring x} (hc : In c d.disk) (l : ℕ) :
    (∃ i < l, ∃ e, (requestTrace x A)[i]? = some e ∧ P872.Exact e.child ∧ Taken x A c i e) ∨
      ∀ z, requestState x A l = some z → P872.Exact z.disk ∧ In c z.disk := by
  induction l with
  | zero =>
    refine .inr fun z hz => ?_
    simp only [requestState, hd] at hz
    cases hz
    exact ⟨P872.exact_caller x A hd, hc⟩
  | succ l ih =>
    rcases ih with ⟨i, hi, h⟩ | ih
    · exact .inl ⟨i, hi.trans (Nat.lt_succ_self _), h⟩
    have hs : requestState x A (l + 1) = ((requestTrace x A)[l]?).map (·.after) := by simp [requestState, requestTrace, hd]
    cases he : (requestTrace x A)[l]? with
    | none => exact .inr fun z hz => by rw [hs, he] at hz; cases hz
    | some e =>
      obtain ⟨z, hz⟩ : ∃ z, requestState x A l = some z := by
        cases l with
        | zero => exact ⟨_, by simp only [requestState, hd]; rfl⟩
        | succ m =>
          have h1 : m < (requestTrace x A).length := by have := (List.getElem?_eq_some_iff.1 he).1; omega
          refine ⟨((requestTrace x A)[m]).after, ?_⟩
          have : requestState x A (m + 1) = ((requestTrace x A)[m]?).map (·.after) := by simp [requestState, requestTrace, hd]
          rw [this, List.getElem?_eq_getElem h1]; rfl
      obtain ⟨hv, hx⟩ := P872.request_step hz he
      obtain ⟨x1, x2⟩ := P872.exact_event hx hv
      rcases step_loop hx hv (ih z hz).2 with h | h | ⟨s, runs, h1, h2, h3⟩
      · exact .inl ⟨l, Nat.lt_succ_self _, e, he, x1, .inl h⟩
      · refine .inr fun w hw => ?_
        rw [hs, he] at hw
        cases hw
        exact ⟨x2, h⟩
      · exact .inl ⟨l, Nat.lt_succ_self _, e, he, x1, .inr ⟨⟨s, runs, h1⟩, ⟨z, hz, h2⟩, h3⟩⟩
end two
end CriticalFK.P1732
#print axioms CriticalFK.P1732.follow
#print axioms CriticalFK.P1732.in_root
