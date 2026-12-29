import CriticalFK.P1376Vertex
import CriticalFK.P1312Trace
import CriticalFK.P1284Transfer

/-! P1473: vertices on the boundary of a disk. After one step of the peeling every boundary vertex is on the boundary of
the child or of the survivor, if the child is not a point; a triangle of the exposed ring has a corner there. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1473
open I01 S03 ST1 P872 P1376

variable {n : ℕ+} {M : Decorated n}

/-- All vertices on the boundary of the disk lie in `A`. -/
def Rim (D : EmbeddedDisk M) (A : Set (FlagSphere M.1.val)) : Prop :=
  ∀ d, P490.Slot D.filling.2 d → sideOrigin M (D.dart d) ∈ A

theorem Rim.flip {D : EmbeddedDisk M} {A} (hx : Exact D) (hv : Vert D) (h : Rim D A) {d} (hd : P490.Slot D.filling.2 d) :
    sideOrigin M (tutteFlip M (D.dart d)) ∈ A := by
  have h1 : sideOrigin M (D.dart (diskNext D.filling.2 d)) = sideOrigin M (D.dart (diskFlip D.filling.2 d)) :=
    P490.Turn.next hv d
  rw [← hx.1, ← h1]
  exact h _ hd.next

theorem rim_cell (D : EmbeddedDisk M) {A} (h : D.cell ⊆ A) : Rim D A := fun d _ => h (P1284.origin_mem_cell D d)

/-- A flag has a corner at one end of the base of its triangle. -/
theorem corner {t : Flag n} {A : Set (FlagSphere M.1.val)} (h1 : sideOrigin M (.inr (triangleOf M t)) ∈ A)
    (h2 : sideOrigin M (tutteFlip M (.inr (triangleOf M t))) ∈ A) :
    ∃ k : Fin 3, flagInclusion M.1.val t (triangleCorner k) ∈ A := by
  rcases P874.triangle_flags (triangle_flag (M := M) (triangleOf M t)) with h | h
  · have h3 := P490.origin_turn M (tutteFlip M (.inr (triangleOf M t)))
    rw [P70.tutteFlip_involutive M] at h3
    rw [← h3] at h2
    change flagInclusion M.1.val (triangleFlag M (triangleOf M t)) _ ∈ A at h2
    rw [← h] at h2
    exact ⟨_, h2⟩
  · refine ⟨if (triangleFlag M (triangleOf M t)).2 then 2 else 0, ?_⟩
    change flagInclusion M.1.val (seam M (triangleFlag M (triangleOf M t))) _ ∈ A at h1
    rwa [← h] at h1

/-- After the two crossed darts of a triangle comes its base. -/
theorem next_base {u v : Flag n} (h : tutteNext M (.inl u) = .inl v) : tutteNext M (.inl v) = .inr (triangleOf M u) := by
  have hv := P874.next_flag h
  have hu : u.2 = decide (u.1.1 ∉ M.2) := by
    by_contra hn
    simp only [tutteNext, hn, ite_false] at h
    cases h
  subst hv
  have h1 : (seam M u).2 = !u.2 := P70.seam_bit M u
  have h2 : ¬ (seam M u).2 = decide ((seam M u).1.1 ∉ M.2) := by
    rw [seam_edge, h1, ← hu]; simp
  simp only [tutteNext, h2, ite_false, triangle_seam]

theorem bridge_rim {z : PeelState M} {D E : EmbeddedDisk M} {A} (hz : Exact z.disk) (hv : Vert z.disk)
    (h : EmbeddedBridge z D E) (hp : 0 < D.filling.1 ∧ 0 < E.filling.1 ∨ activeEdgeTrace z ⊆ A) (hDA : Rim D A)
    (hEA : Rim E A) : Rim z.disk A := by
  obtain ⟨e, ⟨hf, hn, hc, hr⟩, hD, hE, -⟩ := h
  intro b hb
  obtain ⟨b, rfl⟩ := e.surjective b
  have hu := hb.uncrossed
  have hx := P1312.next_uncrossed hb
  rw [← hn, ← hc] at hx
  rw [← hc] at hu
  rcases b with (d | d) | d
  · rw [← hD]
    refine hDA d ?_
    by_contra hs
    simp only [bridgeNext, ite_eq_right (P1312.off hs _)] at hx
    exact hx (P1312.next_crossed hs hu)
  · rw [← hE]
    refine hEA d ?_
    by_contra hs
    simp only [bridgeNext, ite_eq_right (P1312.off hs _)] at hx
    exact hx (P1312.next_crossed hs hu)
  · rcases hp with ⟨p1, p2⟩ | hp
    · have h1 : sideOrigin M (z.disk.dart (diskNext z.disk.filling.2 (e (.inr !d)))) =
          sideOrigin M (z.disk.dart (diskFlip z.disk.filling.2 (e (.inr !d)))) := P490.Turn.next hv _
      rw [← hf, ← hn] at h1
      have h2 : bridgeFlip D.filling.2 E.filling.2 (.inr !d) = .inr d := by simp [bridgeFlip]
      rw [h2] at h1
      rw [← h1]
      cases d with
      | true =>
        obtain ⟨a, ha⟩ := P490.bd_exists D.filling.2 p1 0
        have h3 : bridgeNext D.filling.2 E.filling.2 (.inr !true) = .inl (.inl a) := by simp [bridgeNext, ha]
        rw [h3, ← hD]
        exact hDA a ⟨0, ha⟩
      | false =>
        obtain ⟨a, ha⟩ := P490.bd_exists E.filling.2 p2 0
        have h3 : bridgeNext D.filling.2 E.filling.2 (.inr !false) = .inl (.inr a) := by simp [bridgeNext, ha]
        rw [h3, ← hE]
        exact hEA a ⟨0, ha⟩
    · refine hp ?_
      cases d
      · exact active_trace hr (P506.sideOrigin_mem_trace M _)
      · obtain ⟨q, hq⟩ := uncrossed hz (b := e (.inr false)) fun h => (hc _).mpr h
        have h1 : z.disk.dart (e (.inr true)) = tutteFlip M (z.disk.dart (e (.inr false))) := by
          rw [← hz.1, ← hf]; rfl
        have h2 := P506.sideOrigin_mem_trace M (z.disk.dart (e (.inr true)))
        rw [h1, hq, base_flip, ← hq, ← h1] at h2
        exact active_trace hr h2

/-- The active dart is a slot, and the slot before it is another one. -/
theorem before_active {z : PeelState M} (hz : z.Valid) {a : DiskDart z.disk.filling.2}
    (ha : sideNumber (z.disk.dart a) = z.frame.active) : P490.Slot z.disk.filling.2 a ∧
      ∃ b, P490.Slot z.disk.filling.2 b ∧ b ≠ a ∧ diskNext z.disk.filling.2 b = a := by
  obtain ⟨d, hd, hda⟩ := P1312.mem_boundary.mp (P874.active_boundary hz)
  obtain rfl := hz.1 (P656.sideNumber_injective (ha.trans hda.symm))
  refine ⟨hd, ?_⟩
  have hp := P656.valid_perimeter hz
  have h2 : 2 ≤ z.disk.filling.1 := by
    rw [hp]; dsimp [S08.SlotFrame.lengths, S08.SideLengths.perimeter]; omega
  obtain ⟨m, hm, hma⟩ := hd.lt
  obtain ⟨b, hb⟩ := P490.bd_exists z.disk.filling.2 (by omega) (m + z.disk.filling.1 - 1)
  have h3 := P490.bd_next z.disk.filling.2 hb
  rw [show m + z.disk.filling.1 - 1 + 1 = m + z.disk.filling.1 by omega, P160.boundary_period, hma] at h3
  refine ⟨b, ⟨_, hb⟩, ?_, (Option.some.inj h3).symm⟩
  rintro rfl
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    have := P490.bd_inj z.disk.filling.2 (i := 0) (j := 0 + z.disk.filling.1 - 1) (by omega) (by omega) (hma.trans hb.symm)
    omega
  · rw [show m + z.disk.filling.1 - 1 = m - 1 + z.disk.filling.1 by omega, P160.boundary_period] at hb
    have := P490.bd_inj z.disk.filling.2 (i := m) (j := m - 1) hm (by omega) (hma.trans hb.symm)
    omega

section event
variable {k : ℕ} {x : FiniteSample k} {z : PeelState (representative x.1.1)}

theorem face_rim {s : F14.Side} {runs : List ℕ} {D E : EmbeddedDisk (representative x.1.1)} {A} (hz : Exact z.disk)
    (hv : Vert z.disk) (hval : z.Valid) (hpos : 0 < runs.length) {e} (h : FacePanelIdentification x z s runs D E e)
    (hxD : Exact D) (hvD : Vert D) (hxE : Exact E) (hvE : Vert E) (hDA : Rim D A) (hEA : Rim E A) : Rim z.disk A := by
  obtain ⟨⟨hf, hn, hc, hr⟩, hD, hE⟩ := h
  -- every slot but the active one is a slot of one of the two disks
  have key : ∀ b, P490.Slot z.disk.filling.2 b → b ≠ e (.inl (.inr false)) →
      sideOrigin _ (z.disk.dart b) ∈ A ∧ sideOrigin _ (tutteFlip _ (z.disk.dart b)) ∈ A := by
    intro b hb hne
    obtain ⟨b, rfl⟩ := e.surjective b
    have hu := hb.uncrossed
    have hx := P1312.next_uncrossed hb
    rw [← hn, ← hc] at hx
    rw [← hc] at hu
    rcases b with ((d | d) | d) | d
    · have hs : P490.Slot D.filling.2 d := by
        by_contra hs
        have hno : ¬ ∃ i, faceBase D.filling.2 E.filling.2 (runWord s runs) i = some (.inl (.inl (.inl d))) := by
          rintro ⟨i, hi⟩
          rcases P1312.base_slot hi with ⟨d', h1, h2⟩ | ⟨d', h1, h2⟩ | h2
          · simp only [Sum.inl.injEq] at h2; exact hs (h2 ▸ h1)
          · simp at h2
          · simp at h2
        simp only [faceNext, dite_eq_right hno] at hx
        exact hx (P1312.next_crossed hs hu)
      rw [← hD]
      exact ⟨hDA d hs, hDA.flip hxD hvD hs⟩
    · have hs : P490.Slot E.filling.2 d := by
        by_contra hs
        have hno : ¬ ∃ i, faceBase D.filling.2 E.filling.2 (runWord s runs) i = some (.inl (.inl (.inr d))) := by
          rintro ⟨i, hi⟩
          rcases P1312.base_slot hi with ⟨d', h1, h2⟩ | ⟨d', h1, h2⟩ | h2
          · simp at h2
          · simp only [Sum.inl.injEq, Sum.inr.injEq] at h2; exact hs (h2 ▸ h1)
          · simp at h2
        simp only [faceNext, dite_eq_right hno, ite_eq_right (P1312.off hs _)] at hx
        exact hx (P1312.next_crossed hs hu)
      rw [← hE]
      exact ⟨hEA d hs, hEA.flip hxE hvE hs⟩
    · cases d with
      | false => exact (hne rfl).elim
      | true =>
        exfalso
        have hw := P1312.word_first (s := s) hpos
        have hex : ∃ i, faceBase D.filling.2 E.filling.2 (runWord s runs) i = some (.inl (.inr true)) := by
          refine ⟨⟨0, ?_⟩, P1312.first_base hw rfl⟩
          obtain ⟨w, hw⟩ := hw; simp [hw]
        simp only [faceNext, dite_eq_left hex] at hx
        exact hx trivial
    · exact absurd trivial hu
  intro b hb
  by_cases hne : b = e (.inl (.inr false))
  · subst hne
    obtain ⟨-, b, h1, h2, h3⟩ := before_active hval hr
    have h4 : sideOrigin _ (z.disk.dart (diskNext z.disk.filling.2 b)) =
        sideOrigin _ (z.disk.dart (diskFlip z.disk.filling.2 b)) := P490.Turn.next hv b
    rw [h3, hz.1] at h4
    rw [h4]
    exact (key b h1 h2).2
  · exact (key b hb hne).1

/-- **One step.** -/
theorem event_rim {a : PeelEvent (representative x.1.1)} {A} (hz : Exact z.disk) (hv : Vert z.disk) (h : IsPeelEvent x z a)
    (hp : 0 < a.child.filling.1 ∨ activeEdgeTrace z ⊆ A) (hC : Rim a.child A) (hE : Rim a.after.disk A) : Rim z.disk A := by
  obtain ⟨x1, x2⟩ := exact_event hz h
  obtain ⟨v1, v2⟩ := vert_event hv h
  obtain ⟨hval, hval', -, -, hm⟩ := h
  have hpos := P874.valid_pos hval'
  rcases a with ⟨st, ins, C, E⟩
  rcases st with ⟨s, j⟩ | ⟨s, runs⟩
  · cases ins with
    | face => exact hm.elim
    | bridge s' j' q =>
      obtain ⟨-, -, -, hm, -⟩ := hm
      dsimp only at hm hp hC hE hpos
      split_ifs at hm
      · exact bridge_rim hz hv hm (hp.imp_left fun h => ⟨h, hpos⟩) hC hE
      · exact bridge_rim hz hv hm (hp.imp_left fun h => ⟨hpos, h⟩) hE hC
  · cases ins with
    | bridge => exact hm.elim
    | face s' d rep c =>
      obtain ⟨-, -, ⟨h0, -, -, e, q1, q2, q3, -⟩, -⟩ := hm
      exact face_rim hz hv hval h0 (e := e) ⟨q1, q2, q3⟩ x1 v1 x2 v2 hC hE

/-- **A triangle of the exposed ring has a corner on the boundary of one of the three disks.** -/
theorem face_corner {a : PeelEvent (representative x.1.1)} {A} (hz : Exact z.disk) (hv : Vert z.disk) (h : IsPeelEvent x z a)
    {s : F14.Side} {runs : List ℕ} (hs : a.step = .face s runs) {t lo hi}
    (ht : flagInclusion (representative x.1.1).1.val t P874.centre ∈ (facePanel x z a).slice lo hi)
    (hC : Rim a.child A) (hE : Rim a.after.disk A) (hZ : Rim z.disk A) :
    ∃ k : Fin 3, flagInclusion (representative x.1.1).1.val t (triangleCorner k) ∈ A := by
  obtain ⟨x1, x2⟩ := exact_event hz h
  obtain ⟨v1, v2⟩ := vert_event hv h
  obtain ⟨hval, -, -, -, hm⟩ := h
  have hex : ∃ e, FacePanelIdentification x z s runs a.child a.after.disk e := by
    rcases a with ⟨st, ins, C, E⟩
    dsimp only at hs hm ⊢
    subst hs
    cases ins with
    | bridge => exact hm.elim
    | face s' d rep c =>
      obtain ⟨-, -, ⟨-, -, -, e, q1, q2, q3, -⟩, -⟩ := hm
      exact ⟨e, q1, q2, q3⟩
  obtain ⟨i, u, hu, htu⟩ := P874.slice_flag ht
  obtain ⟨e, he, i, hi⟩ : ∃ e, FacePanelIdentification x z s runs a.child a.after.disk e ∧
      ∃ i, z.disk.dart (e (.inr (i, (runWord s runs)[i]))) = .inl u :=
    ⟨hex.choose, hex.choose_spec, P874.panel_flag hs hex hu⟩
  obtain ⟨⟨hf, hn, hc, hr⟩, hD, hE'⟩ := he
  generalize hw : (runWord s runs)[i] = c at hi
  obtain ⟨u', hu'⟩ := (hz.2.1 _).1 ((hc (.inr (i, !c))).1 trivial)
  have n1 := hz.2.2 _ ((hc (.inr (i, c))).1 trivial)
  have n2 := hz.2.2 _ ((hc (.inr (i, !c))).1 trivial)
  have m1 : faceNext a.child.filling.2 a.after.disk.filling.2 (runWord s runs) (.inr (i, c)) = .inr (i, !c) :=
    ite_eq_left hw.symm
  have m2 : faceNext a.child.filling.2 a.after.disk.filling.2 (runWord s runs) (.inr (i, !c)) =
      (faceBase a.child.filling.2 a.after.disk.filling.2 (runWord s runs) i).getD (.inr (i, !c)) :=
    ite_eq_right (by rw [hw]; simp)
  rw [← hn, m1, hi, hu'] at n1
  rw [← hn, m2, hu', next_base n1.symm, ← htu] at n2
  have done : ∀ b, z.disk.dart b = .inr (triangleOf _ t) → sideOrigin _ (z.disk.dart b) ∈ A →
      sideOrigin _ (tutteFlip _ (z.disk.dart b)) ∈ A →
      ∃ k : Fin 3, flagInclusion (representative x.1.1).1.val t (triangleCorner k) ∈ A := by
    intro b hb h1 h2
    rw [hb] at h1 h2
    exact corner h1 h2
  cases hb : faceBase a.child.filling.2 a.after.disk.filling.2 (runWord s runs) i with
  | none => rw [hb, Option.getD_none, hu'] at n2; cases n2
  | some b =>
    rw [hb, Option.getD_some] at n2
    refine done _ n2 ?_ ?_ <;> rcases P1312.base_slot hb with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩ | rfl
    · rw [← hD]; exact hC d hd
    · rw [← hE']; exact hE d hd
    · have h1 : z.disk.dart (e (.inl (.inr true))) = tutteFlip _ (z.disk.dart (e (.inl (.inr false)))) := by
        rw [← hz.1, ← hf]; rfl
      rw [h1]; exact hZ.flip hz hv (before_active hval hr).1
    · rw [← hD]; exact hC.flip x1 v1 hd
    · rw [← hE']; exact hE.flip x2 v2 hd
    · have h1 : z.disk.dart (e (.inl (.inr true))) = tutteFlip _ (z.disk.dart (e (.inl (.inr false)))) := by
        rw [← hz.1, ← hf]; rfl
      rw [h1, P70.tutteFlip_involutive]; exact hZ _ (before_active hval hr).1

end event

/-- **A triangle of the central ring has a corner on the boundary of one of the two root disks.** -/
theorem central_corner (x : PalmSample) {pair} (h : embeddedCut (markedLoop x) = some pair) {A t lo hi}
    (ht : flagInclusion (representative x.2.1.1.1).1.val t P874.centre ∈ (centralPanel x).slice lo hi)
    (hC : Rim pair.1 A) (hE : Rim pair.2 A) :
    ∃ k : Fin 3, flagInclusion (representative x.2.1.1.1).1.val t (triangleCorner k) ∈ A := by
  obtain ⟨x1, x2⟩ := exact_cut h
  obtain ⟨v1, v2⟩ := vert_cut h
  unfold embeddedCut at h
  dsimp only at h
  cases hq : selectedCut (markedLoop x) (bluePerimeter (representative (markedLoop x).map) (markedLoop x).loop)
      (redPerimeter (representative (markedLoop x).map) (markedLoop x).loop) with
  | none => rw [hq] at h; simp only [bind, Option.bind] at h; contradiction
  | some q =>
    rw [hq] at h
    simp only [bind, Option.bind] at h
    split at h
    · rename_i hex
      cases Option.some.inj h
      have hp : centralPanel x = ⟨palmBlue x + palmRed x, palmBlue x,
          (fun i => ((List.ofFn q.1.val).take (i.val+1)).count true - 1),
          (fun i => crossedFlag (hex.choose.symm (.inr (i,q.1.val i)))),
          (fun i => (ringBase q.1 q.2.1 q.2.2 i).map
            (fun a => sideNumber (hex.choose.symm a))), q.1.val⟩ := by
        unfold centralPanel
        dsimp only
        split
        · rename_i hq'
          exact absurd (hq.symm.trans hq') (by simp)
        · rename_i q' hq'
          obtain rfl : q = q' := Option.some.inj (hq.symm.trans hq')
          exact dite_eq_left hex
      rw [hp] at ht
      obtain ⟨i, u, hu, htu⟩ := P874.slice_flag ht
      replace hu := P874.crossed_some hu
      obtain ⟨-, hn, hc, -⟩ := hex.choose_spec
      have keyn : ∀ b, hex.choose.symm (ringNext q.1 q.2.1 q.2.2 b) = tutteNext _ (hex.choose.symm b) := fun b => by
        rw [Equiv.symm_apply_eq, hn, Equiv.apply_symm_apply]
      obtain ⟨u', hu'⟩ := (hc (hex.choose.symm (.inr (i, !(q.1.val i))))).2 (by rw [Equiv.apply_symm_apply]; trivial)
      have n1 := keyn (.inr (i, q.1.val i))
      have n2 := keyn (.inr (i, !(q.1.val i)))
      have m1 : ringNext q.1 q.2.1 q.2.2 (.inr (i, q.1.val i)) = .inr (i, !(q.1.val i)) := ite_eq_left rfl
      have m2 : ringNext q.1 q.2.1 q.2.2 (.inr (i, !(q.1.val i))) =
          (ringBase q.1 q.2.1 q.2.2 i).getD (.inr (i, !(q.1.val i))) := ite_eq_right (by simp)
      rw [m1, hu, hu'] at n1
      rw [m2, hu', next_base n1.symm] at n2
      have htu' : triangleOf (representative (markedLoop x).map) t = triangleOf (representative (markedLoop x).map) u := htu
      replace n2 := n2.trans (congrArg Sum.inr htu'.symm)
      cases hb : ringBase q.1 q.2.1 q.2.2 i with
      | none => rw [hb, Option.getD_none, hu'] at n2; cases n2
      | some b =>
        rw [hb, Option.getD_some] at n2
        unfold ringBase at hb
        split_ifs at hb
        · obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hb
          have h1 := hC d ⟨_, hd⟩
          have h2 := hC.flip x1 v1 ⟨_, hd⟩
          dsimp only [Function.comp] at h1 h2 n2
          rw [n2] at h1 h2
          exact corner h1 h2
        · obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hb
          have h1 := hE d ⟨_, hd⟩
          have h2 := hE.flip x2 v2 ⟨_, hd⟩
          dsimp only [Function.comp] at h1 h2 n2
          rw [n2] at h1 h2
          exact corner h1 h2
    · contradiction

end CriticalFK.P1473
#print axioms CriticalFK.P1473.event_rim
#print axioms CriticalFK.P1473.face_corner
#print axioms CriticalFK.P1473.central_corner
