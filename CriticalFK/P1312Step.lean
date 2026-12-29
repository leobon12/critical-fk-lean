import CriticalFK.P872Geometry

/-! P1312: labels of the boundary of a disk at one step of the peeling. A label which leaves
the boundary goes to the child or is a side of the active edge; a new label is a base of the
exposed ring. The edge of a base lies in the triangle at its letter. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1312
open I01 S03 ST1 P872

variable {n : ℕ+} {M : Decorated n}

/-- The edge with the occurrence label `v`, if there is one, lies in `A`. -/
def Lies (M : Decorated n) (A : Set (FlagSphere M.1.val)) (v : ℕ) : Prop :=
  ∀ a : TutteSide M, sideNumber a = v → tutteSideTrace M a ⊆ A

theorem lies_of {A : Set (FlagSphere M.1.val)} {a : TutteSide M} {v : ℕ}
    (hv : sideNumber a = v) (h : tutteSideTrace M a ⊆ A) : Lies M A v := by
  intro b hb
  rw [P656.sideNumber_injective (hb.trans hv.symm)]
  exact h

theorem Lies.mono {A B : Set (FlagSphere M.1.val)} {v : ℕ} (h : Lies M A v) (hAB : A ⊆ B) :
    Lies M B v := fun a ha => (h a ha).trans hAB

theorem mem_boundary {D : EmbeddedDisk M} {v : ℕ} : v ∈ D.boundary ↔
    ∃ d, P490.Slot D.filling.2 d ∧ sideNumber (D.dart d) = v := by
  rw [P656.boundary_mem]
  constructor
  · rintro ⟨i, -, d, hd, hv⟩; exact ⟨d, ⟨i, hd⟩, hv⟩
  · rintro ⟨d, hs, hv⟩
    obtain ⟨i, hi, hd⟩ := hs.lt
    exact ⟨i, hi, d, hd, hv⟩

theorem boundary_lies {D : EmbeddedDisk M} {v : ℕ} (h : v ∈ D.boundary) : Lies M D.cell v := by
  obtain ⟨d, -, hv⟩ := mem_boundary.mp h
  exact lies_of hv (mem_edge d)

section slots
variable {p : ℕ} {D : Disk p} {a : DiskDart D}

theorem next_crossed (h : ¬ P490.Slot D a) (hc : ¬ diskCrossed D a) :
    diskCrossed D (diskNext D a) := by
  obtain ⟨-, h | h | h⟩ := P490.triangle h
  · exact absurd h.1 hc
  · exact absurd h.1 hc
  · exact h.2.1

theorem next_uncrossed (h : P490.Slot D a) : ¬ diskCrossed D (diskNext D a) := h.next.uncrossed

theorem off (h : ¬ P490.Slot D a) (i : ℕ) : boundaryDart D i ≠ some a := fun hi => h ⟨i, hi⟩
end slots

theorem bridge_labels {z : PeelState M} {D E : EmbeddedDisk M} (hz : Exact z.disk)
    (h : EmbeddedBridge z D E) {v : ℕ} :
    (v ∈ z.disk.boundary → v ∈ D.boundary ∨ v ∈ E.boundary ∨ Lies M (activeEdgeTrace z) v) ∧
    (v ∈ D.boundary ∨ v ∈ E.boundary → v ∈ z.disk.boundary) := by
  obtain ⟨e, ⟨hf, hn, hc, hr⟩, hD, hE, -⟩ := h
  constructor
  · intro hv
    obtain ⟨b, hb, rfl⟩ := mem_boundary.mp hv
    obtain ⟨b, rfl⟩ := e.surjective b
    have hu := hb.uncrossed
    have hx := next_uncrossed hb
    rw [← hn, ← hc] at hx
    rw [← hc] at hu
    rcases b with (d | d) | d
    · refine Or.inl (mem_boundary.mpr ⟨d, ?_, by rw [hD]⟩)
      by_contra hs
      simp only [bridgeNext, ite_eq_right (off hs _)] at hx
      exact hx (next_crossed hs hu)
    · refine Or.inr (Or.inl (mem_boundary.mpr ⟨d, ?_, by rw [hE]⟩))
      by_contra hs
      simp only [bridgeNext, ite_eq_right (off hs _)] at hx
      exact hx (next_crossed hs hu)
    · refine Or.inr (Or.inr (lies_of rfl ?_))
      cases d
      · exact active_trace hr
      · obtain ⟨q, hq⟩ := uncrossed hz (b := e (.inr false)) fun h => (hc _).mpr h
        have h1 : z.disk.dart (e (.inr true)) = tutteFlip M (z.disk.dart (e (.inr false))) := by
          rw [← hz.1, ← hf]; rfl
        rw [h1, hq, base_flip, ← hq]
        exact active_trace hr
  · rintro (hv | hv)
    · obtain ⟨d, hd, rfl⟩ := mem_boundary.mp hv
      refine mem_boundary.mpr ⟨e (.inl (.inl d)), ?_, by rw [hD]⟩
      by_contra hs
      have hx := next_crossed hs fun h => hd.uncrossed ((hc _).mpr h)
      rw [← hn, ← hc] at hx
      simp only [bridgeNext] at hx
      split_ifs at hx
      · exact hx
      · exact next_uncrossed hd hx
    · obtain ⟨d, hd, rfl⟩ := mem_boundary.mp hv
      refine mem_boundary.mpr ⟨e (.inl (.inr d)), ?_, by rw [hE]⟩
      by_contra hs
      have hx := next_crossed hs fun h => hd.uncrossed ((hc _).mpr h)
      rw [← hn, ← hc] at hx
      simp only [bridgeNext] at hx
      split_ifs at hx
      · exact hx
      · exact next_uncrossed hd hx

/-- A base dart is a slot of one of the two disks or the second root dart. -/
theorem base_slot {p q : ℕ} {D : Disk p} {E : Disk q} {w : List Bool} {i : Fin w.length}
    {b : FaceDart D E w.length} (h : faceBase D E w i = some b) :
    (∃ d, P490.Slot D d ∧ b = .inl (.inl (.inl d))) ∨
    (∃ d, P490.Slot E d ∧ b = .inl (.inl (.inr d))) ∨ b = .inl (.inr true) := by
  unfold faceBase at h
  dsimp only at h
  split_ifs at h
  · exact Or.inr (Or.inr (Option.some.inj h).symm)
  · obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
    exact Or.inr (Or.inl ⟨d, ⟨_, hd⟩, rfl⟩)
  · obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
    exact Or.inl ⟨d, ⟨_, hd⟩, rfl⟩

section face
variable {k : ℕ} {x : FiniteSample k} {z : PeelState (representative x.1.1)}
  {s : F14.Side} {runs : List ℕ}

/-- Labels at a ring step, for one identification of the darts. -/
theorem face_labels {D E : EmbeddedDisk (representative x.1.1)} (hz : Exact z.disk) {e}
    (h : FacePanelIdentification x z s runs D E e) {v : ℕ} :
    (v ∈ z.disk.boundary → v ∈ D.boundary ∨ v ∈ E.boundary ∨
      ((∀ A, Lies (representative x.1.1) A (sideNumber (z.disk.dart (e (.inl (.inr true))))) →
          Lies (representative x.1.1) A v) ∧
        Lies (representative x.1.1) (activeEdgeTrace z) v)) ∧
    (v ∈ E.boundary → v ∈ z.disk.boundary ∨
      ∃ i b, faceBase D.filling.2 E.filling.2 (runWord s runs) i = some b ∧
        sideNumber (z.disk.dart (e b)) = v) := by
  obtain ⟨⟨hf, hn, hc, hr⟩, hD, hE⟩ := h
  constructor
  · intro hv
    obtain ⟨b, hb, rfl⟩ := mem_boundary.mp hv
    obtain ⟨b, rfl⟩ := e.surjective b
    have hu := hb.uncrossed
    have hx := next_uncrossed hb
    rw [← hn, ← hc] at hx
    rw [← hc] at hu
    rcases b with ((d | d) | d) | d
    · refine Or.inl (mem_boundary.mpr ⟨d, ?_, by rw [hD]⟩)
      by_contra hs
      have hno : ¬ ∃ i, faceBase D.filling.2 E.filling.2 (runWord s runs) i =
          some (.inl (.inl (.inl d))) := by
        rintro ⟨i, hi⟩
        rcases base_slot hi with ⟨d', h1, h2⟩ | ⟨d', h1, h2⟩ | h2
        · simp only [Sum.inl.injEq] at h2; exact hs (h2 ▸ h1)
        · simp at h2
        · simp at h2
      simp only [faceNext, dite_eq_right hno] at hx
      exact hx (next_crossed hs hu)
    · refine Or.inr (Or.inl (mem_boundary.mpr ⟨d, ?_, by rw [hE]⟩))
      by_contra hs
      have hno : ¬ ∃ i, faceBase D.filling.2 E.filling.2 (runWord s runs) i =
          some (.inl (.inl (.inr d))) := by
        rintro ⟨i, hi⟩
        rcases base_slot hi with ⟨d', h1, h2⟩ | ⟨d', h1, h2⟩ | h2
        · simp at h2
        · simp only [Sum.inl.injEq, Sum.inr.injEq] at h2; exact hs (h2 ▸ h1)
        · simp at h2
      simp only [faceNext, dite_eq_right hno, ite_eq_right (off hs _)] at hx
      exact hx (next_crossed hs hu)
    · have h2 : tutteSideTrace (representative x.1.1) (z.disk.dart (e (.inl (.inr false)))) =
          tutteSideTrace (representative x.1.1) (z.disk.dart (e (.inl (.inr true)))) := by
        obtain ⟨q, hq⟩ := uncrossed hz (b := e (.inl (.inr true))) fun h => (hc _).mpr h
        have h1 : z.disk.dart (e (.inl (.inr false))) = tutteFlip (representative x.1.1)
            (z.disk.dart (e (.inl (.inr true)))) := by
          rw [← hz.1, ← hf]; rfl
        rw [h1, hq, base_flip]
      refine Or.inr (Or.inr ⟨fun A hA => ?_, ?_⟩)
      · cases d
        · exact lies_of rfl (h2 ▸ hA _ rfl)
        · exact hA
      · refine lies_of rfl ?_
        cases d
        · exact active_trace hr
        · exact h2 ▸ active_trace hr
    · exact absurd trivial hu
  · intro hv
    obtain ⟨d, hd, rfl⟩ := mem_boundary.mp hv
    by_cases hs : P490.Slot z.disk.filling.2 (e (.inl (.inl (.inr d))))
    · exact Or.inl (mem_boundary.mpr ⟨_, hs, by rw [hE]⟩)
    · by_cases hi : ∃ i, faceBase D.filling.2 E.filling.2 (runWord s runs) i =
          some (.inl (.inl (.inr d)))
      · obtain ⟨i, hi⟩ := hi
        exact Or.inr ⟨i, _, hi, by rw [hE]⟩
      · exfalso
        have hx := next_crossed hs fun h => hd.uncrossed ((hc _).mpr h)
        rw [← hn, ← hc] at hx
        simp only [faceNext, dite_eq_right hi] at hx
        split_ifs at hx
        · exact hx
        · exact next_uncrossed hd hx
end face

/-- The base of a triangle, read from its two crossed darts. -/
theorem triangle_base {u v : Flag n} {q : TutteTriangle M}
    (h1 : tutteNext M (.inl u) = .inl v) (h2 : tutteNext M (.inl v) = .inr q)
    {y : FlagSphere M.1.val} (hy : y ∈ tutteSideTrace M (.inr q)) :
    ∃ t, triangleOf M t = triangleOf M u ∧ y ∈ range (flagInclusion M.1.val t) := by
  obtain ⟨t, ht, hy⟩ := trace_flags hy
  refine ⟨t, ?_, hy⟩
  simp only [tutteNext] at h1 h2
  split_ifs at h1
  split_ifs at h2
  rw [ht, ← Sum.inr.inj h2, ← Sum.inl.inj h1, triangle_seam]

theorem slice_flag {r : RingPanel M} {i : Fin r.length} {lo hi : ℕ} {u t : Flag n}
    (h1 : lo ≤ r.baseIndex i) (h2 : r.baseIndex i < hi) (hu : r.flag i = some u)
    (ht : triangleOf M t = triangleOf M u) :
    range (flagInclusion M.1.val t) ⊆ r.slice lo hi :=
  fun _ hy => mem_iUnion₂.mpr ⟨t, ⟨i, h1, h2, u, hu, ht⟩, hy⟩

/-- The edge at a letter lies in the triangle at this letter. -/
theorem letter_base {k : ℕ} {x : FiniteSample k} {z : PeelState (representative x.1.1)}
    {s : F14.Side} {runs : List ℕ} {D E : EmbeddedDisk (representative x.1.1)}
    (hz : Exact z.disk) {e} (h : FacePanelIdentification x z s runs D E e)
    {i : Fin (runWord s runs).length} {b}
    (hb : faceBase D.filling.2 E.filling.2 (runWord s runs) i = some b) :
    ∃ u, z.disk.dart (e (.inr (i, (runWord s runs)[i]))) = .inl u ∧
      ∀ y ∈ tutteSideTrace (representative x.1.1) (z.disk.dart (e b)),
        ∃ t, triangleOf (representative x.1.1) t = triangleOf (representative x.1.1) u ∧
          y ∈ range (flagInclusion (representative x.1.1).1.val t) := by
  obtain ⟨⟨-, hn, hc, -⟩, -, -⟩ := h
  have hub : ¬ diskCrossed z.disk.filling.2 (e b) := by
    rw [← hc]
    rcases base_slot hb with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩ | rfl
    · exact hd.uncrossed
    · exact hd.uncrossed
    · exact fun h => h
  obtain ⟨q, hq⟩ := uncrossed hz hub
  generalize hw : (runWord s runs)[i] = c
  have hc1 := (hc (.inr (i, c))).1 trivial
  have hc2 := (hc (.inr (i, !c))).1 trivial
  obtain ⟨u, hu⟩ := (hz.2.1 _).1 hc1
  obtain ⟨u', hu'⟩ := (hz.2.1 _).1 hc2
  have n1 := hz.2.2 _ hc1
  have n2 := hz.2.2 _ hc2
  have m1 : faceNext D.filling.2 E.filling.2 (runWord s runs) (.inr (i, c)) = .inr (i, !c) :=
    ite_eq_left hw.symm
  have m2 : faceNext D.filling.2 E.filling.2 (runWord s runs) (.inr (i, !c)) = b := by
    refine (ite_eq_right ?_).trans (by rw [hb]; rfl)
    rw [hw]; simp
  rw [← hn, m1, hu, hu'] at n1
  rw [← hn, m2, hu', hq] at n2
  refine ⟨u, hu, fun y hy => ?_⟩
  rw [hq] at hy
  exact triangle_base n1.symm n2.symm hy

/-- The same for the central ring. -/
theorem central_base {m : MarkedLoop n} {k l : ℕ} {w : RingWord k l} {D : Disk k} {E : Disk l}
    {e} (h : RingInOriginal m w D E e) {i : Fin (k+l)} {b} (hb : ringBase w D E i = some b) :
    ∃ u, e.symm (.inr (i, w.val i)) = .inl u ∧
      ∀ y ∈ tutteSideTrace (representative m.map) (e.symm b),
        ∃ t, triangleOf (representative m.map) t = triangleOf (representative m.map) u ∧
          y ∈ range (flagInclusion (representative m.map).1.val t) := by
  obtain ⟨-, hn, hc, -⟩ := h
  have keyn : ∀ b, e.symm (ringNext w D E b) = tutteNext _ (e.symm b) := fun b => by
    rw [Equiv.symm_apply_eq, hn, Equiv.apply_symm_apply]
  have keyc : ∀ b, ringCrossed D E b ↔ ∃ t, e.symm b = .inl t := fun b => by
    rw [hc, Equiv.apply_symm_apply]
  have hub : ¬ ringCrossed D E b := by
    unfold ringBase at hb
    split_ifs at hb
    · obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hb
      exact P490.Slot.uncrossed ⟨_, hd⟩
    · obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hb
      exact P490.Slot.uncrossed ⟨_, hd⟩
  generalize hw : w.val i = c
  obtain ⟨u, hu⟩ := (keyc (.inr (i, c))).1 trivial
  obtain ⟨u', hu'⟩ := (keyc (.inr (i, !c))).1 trivial
  have n1 := keyn (.inr (i, c))
  have n2 := keyn (.inr (i, !c))
  have m1 : ringNext w D E (.inr (i, c)) = .inr (i, !c) := ite_eq_left hw.symm
  have m2 : ringNext w D E (.inr (i, !c)) = b := by
    refine (ite_eq_right ?_).trans (by rw [hb]; rfl)
    rw [hw]; simp
  rw [m1, hu, hu'] at n1
  rw [m2, hu'] at n2
  refine ⟨u, hu, fun y hy => ?_⟩
  cases hq : e.symm b with
  | inl t => exact absurd ((keyc b).2 ⟨t, hq⟩) hub
  | inr T =>
    rw [hq] at n2 hy
    exact triangle_base n1.symm n2.symm hy

/-- A base label of an exposed ring lies in every slice which has its letter. -/
theorem panel_label {k : ℕ} {x : FiniteSample k} {z : PeelState (representative x.1.1)} {a}
    (hz : Exact z.disk) {lo hi v : ℕ} {i : Fin (facePanel x z a).length}
    (h1 : lo ≤ (facePanel x z a).baseIndex i) (h2 : (facePanel x z a).baseIndex i < hi)
    (hv : (facePanel x z a).label i = some v) :
    Lies (representative x.1.1) ((facePanel x z a).slice lo hi) v := by
  have key : ∀ r : RingPanel (representative x.1.1), r = facePanel x z a →
      ∀ i : Fin r.length, lo ≤ r.baseIndex i → r.baseIndex i < hi → r.label i = some v →
      Lies (representative x.1.1) (r.slice lo hi) v := by
    clear h1 h2 hv i
    intro r hr
    rcases a with ⟨st, ins, C, E⟩
    rcases st with ⟨s, j⟩ | ⟨s, runs⟩
    · simp only [facePanel] at hr
      subst hr
      exact fun i => i.elim0
    by_cases hex : ∃ e, FacePanelIdentification x z s runs C E.disk e
    swap
    · simp only [facePanel, dite_eq_right hex] at hr
      subst hr
      exact fun i => i.elim0
    simp only [facePanel, dite_eq_left hex] at hr
    subst hr
    intro i h1 h2 hv
    obtain ⟨b, hb, hv⟩ := Option.map_eq_some_iff.mp hv
    obtain ⟨u, hu, hy⟩ := letter_base hz hex.choose_spec hb
    refine lies_of hv fun y h => ?_
    obtain ⟨t, ht, hy⟩ := hy y h
    exact slice_flag (i := i) h1 h2 ((congrArg crossedFlag hu).trans rfl) ht hy
  exact key _ rfl i h1 h2 hv

/-- The same for the central ring. -/
theorem central_label (x : PalmSample) {lo hi v : ℕ} {i : Fin (centralPanel x).length}
    (h1 : lo ≤ (centralPanel x).baseIndex i) (h2 : (centralPanel x).baseIndex i < hi)
    (hv : (centralPanel x).label i = some v) :
    Lies (representative x.2.1.1.1) ((centralPanel x).slice lo hi) v := by
  have key : ∀ r : RingPanel (representative (markedLoop x).map), r = centralPanel x →
      ∀ i : Fin r.length, lo ≤ r.baseIndex i → r.baseIndex i < hi → r.label i = some v →
      Lies (representative (markedLoop x).map) (r.slice lo hi) v := by
    clear h1 h2 hv i
    intro r hr
    unfold centralPanel at hr
    dsimp only at hr
    split at hr
    · subst hr; exact fun i => i.elim0
    next q hqq =>
    by_cases hex : ∃ e, RingInOriginal (markedLoop x) q.1 q.2.1 q.2.2 e
    swap
    · replace hr := hr.trans (dite_eq_right hex)
      subst hr; exact fun i => i.elim0
    replace hr := hr.trans (dite_eq_left hex)
    subst hr
    intro i h1 h2 hv
    obtain ⟨b, hb, hv⟩ := Option.map_eq_some_iff.mp hv
    obtain ⟨u, hu, hy⟩ := central_base hex.choose_spec hb
    refine lies_of hv fun y h => ?_
    obtain ⟨t, ht, hy⟩ := hy y h
    exact slice_flag (i := i) h1 h2 ((congrArg crossedFlag hu).trans rfl) ht hy
  exact key _ rfl i h1 h2 hv

end CriticalFK.P1312
