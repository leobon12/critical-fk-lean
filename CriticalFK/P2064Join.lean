import CriticalFK.P2064Draw
import CriticalFK.P2010Side
import CriticalFK.P910Trace

/-! P2064: a drawn exploration beside the states of a caller with the same word (`exists_beside`). One set `A i` of darts of the source-rooted disk is the polygon after `i`
steps on both sides. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2064
open S48 I01 S03 S08 P490 P506 P579 P2009 P660

variable {n : ℕ+} {M : ST1.Decorated n}

/-- The side of a dart together with its flag. -/
def On (M : ST1.Decorated n) (d : TutteSide M) : Set (ST1.FlagSphere M.1.val) :=
  {p | p ∈ tutteSideTrace M d ∨ ∃ t, d = .inl t ∧ p ∈ range (ST1.flagInclusion M.1.val t)}

/-- The drawing `G` with `L` steps beside the caller `c`, in the darts of the common disk `D`. -/
structure Beside (G : DrawnTrace M) (L : ℕ) {D : Filling} (u : DiskDart D.2 → TutteSide M) (b : SideLengths) (w : List F14.Step)
    {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (r : DiskDart D.2 ≃ DiskDart c.disk.filling.2) (A : ℕ → Set (DiskDart D.2)) : Prop where
  read : ∀ i ≤ L, ∃ z, stateOf x c i = some z ∧ (∀ a, c.disk.dart (r a) ∈ range z.disk.dart ↔ a ∈ A i) ∧
    beforeLengths b (S48.asSequence w) i = some z.frame.lengths ∧ (G.state i).filling.1 = z.frame.lengths.perimeter ∧
    ∀ o : F14.Occurrence, o.Valid z.frame.lengths.left z.frame.lengths.right → ∃ a ∈ A i,
      (G.state i).slotTrace (S48.occSlot z.frame.lengths o) = tutteSideTrace M (u a) ∧ sideNumber (c.disk.dart (r a)) = P1491.occNumber z.frame o
  cell : ∀ i ≤ L, ∀ p ∈ (G.state i).cell, ∃ a ∈ A i, p ∈ On M (u a)
  part : ∀ i < L, ∀ p ∈ (G.child i).cell ∪ (G.state i).slotTrace 0, ∃ a ∈ A i, a ∉ A (i + 1) ∧ p ∈ On M (u a)
  size : ∀ i < L, ∃ e : PeelEvent (ST1.representative x.1.1), (callerTrace x c)[i]? = some e ∧ w[i]? = some e.step ∧ (G.child i).filling.1 = e.step.child ∧
    e.step.child = e.child.filling.1
  anti : ∀ i < L, A (i + 1) ⊆ A i
  ring : ∀ i < L, ∀ t ∈ (G.state i).flags \ ((G.child i).flags ∪ (G.state (i + 1)).flags), (∃ a, u a = .inl t) ∧
    ∃ q ∈ (G.child i).cell, q ∈ range (ST1.flagInclusion M.1.val t)

theorem slot_cell {T : EmbeddedDisk M} (hT : 0 < T.filling.1) (m : ℕ) : T.slotTrace m ⊆ T.cell ∧ (T.slotTrace m).Nonempty := by
  obtain ⟨a, ha⟩ := P487.bd_exists T.filling.2 hT m
  rw [P1487.slotTrace_some ha]
  exact ⟨fun p hp => .inl (.inr (mem_iUnion.2 ⟨a, hp⟩)), _, P506.sideOrigin_mem_trace M _⟩

theorem fit_dart {F : Filling} {u : DiskDart F.2 → TutteSide M} {T : EmbeddedDisk M} {P : S48.Piece F} (h : Fit u T P) :
    ∃ κ : DiskDart T.filling.2 ≃ DiskDart P.filling.2, (∀ a, T.dart a = u (P.dart (κ a))) ∧ T.filling.1 = P.filling.1 ∧
      ∀ i, (boundaryDart T.filling.2 i).map κ = boundaryDart P.filling.2 i := by
  obtain ⟨f, d, a, bl⟩ := T
  unfold Fit at h
  simp only [EmbeddedDisk.mk.injEq] at h
  obtain ⟨rfl, h, -⟩ := h
  exact ⟨Equiv.refl _, fun a => congrFun (eq_of_heq h) a, rfl, fun i => by simp⟩

theorem exists_beside {G : DrawnTrace M} {l : List (F14.Step × Filling)} (hG : Good G l) {D : Filling} {u : DiskDart D.2 → TutteSide M}
    (h0 : Fit u (G.state 0) (S48.wholePiece D)) {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)} (hc : P656.CallerValid c)
    {r : DiskDart D.2 ≃ DiskDart c.disk.filling.2} (hr : S48.IsReroot D c.disk.filling c.sourceIndex r) (hw : callerSteps x c = l.map Prod.fst)
    (hne : callerSteps x c ≠ []) : ∃ A, Beside G l.length u (callerSplit x c) (callerSteps x c) x c r A := by
  cases ht : c.target x with
  | none => exact absurd (by simp [callerSteps, callerTrace, ht]) hne
  | some t =>
    let z : PeelState (ST1.representative x.1.1) := ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)⟩
    have htr : callerTrace x c = peelTrace x (6 * (k + 1) + 1) z := by simp only [callerTrace, ht, routeTrace, z]
    have hs : callerSplit x c = z.frame.lengths := by simp only [callerSplit, ht, Option.getD_some, z]
    have hlen : (callerTrace x c).length = l.length := by simpa [callerSteps] using congrArg List.length hw
    have hst : ∀ i, stateOf x c i = if i = 0 then some z else ((peelTrace x (6 * (k + 1) + 1) z)[i - 1]?).map (·.after) := fun i => by
      rw [← htr]; simp only [stateOf, ht, Option.getD_some, z]
    have hex : ∀ i ≤ l.length, ∃ y, stateOf x c i = some y := fun i hi => by
      unfold stateOf
      split_ifs with h
      · exact ⟨_, rfl⟩
      · rw [List.getElem?_eq_getElem (by omega)]; exact ⟨_, rfl⟩
    have hsv := fun i y hy => P1172.survivor_run (x := x) i (6 * (k + 1) + 1) z (P656.caller_initial hc ht) D (S48.wholePiece D) r
      (P656.caller_initial_root hc ht hr) (fun b => c.disk.dart (r b)) (fun _ => rfl) y ((hst i).symm.trans hy)
    have hsr := fun i y hy => P2010.state_read (x := x) i (6 * (k + 1) + 1) z (P656.caller_initial hc ht) y ((hst i).symm.trans hy)
    have hstep : (peelTrace x (6 * (k + 1) + 1) z).map (·.step) = l.map Prod.fst := by rw [← hw, callerSteps, htr]
    obtain ⟨yL, hyL⟩ := hex l.length le_rfl
    obtain ⟨-, -, L, -, -, hrun, -⟩ := hsv _ _ hyL
    rw [hstep, List.take_of_length_le (by simp)] at hrun
    obtain ⟨cc, E, hT⟩ := P491.R.exists_track hrun
    obtain ⟨h1, h2⟩ := track_fit hG h0 hT
    have hE : ∀ i ≤ l.length, ∀ y, stateOf x c i = some y → ∃ ρ : DiskDart (E i).filling.2 ≃ DiskDart y.disk.filling.2,
        P656.Rooted y (E i).filling ρ ∧ ∀ a, c.disk.dart (r ((E i).dart a)) = y.disk.dart (ρ a) := fun i hi y hy => by
      obtain ⟨-, -, l', P, ρ, h3, h4, h5, h6⟩ := hsv i y hy
      rw [hstep] at h3
      obtain rfl := P489.run_unique h3 (hT.run i (by simpa using hi))
      rw [List.getLast?_append, List.getLast?_singleton] at h4
      obtain rfl : E i = P := by simpa using h4
      exact ⟨ρ, h5, h6⟩
    have hci : Function.Injective c.disk.dart := (P656.caller_initial hc ht).1
    have hper : ∀ i ≤ l.length, 2 ≤ (E i).filling.1 := fun i hi => by
      rw [hT.per i (by simpa using hi)]; unfold SideLengths.perimeter; omega
    have hcell : ∀ {S : EmbeddedDisk M} {P : S48.Piece D}, Fit u S P → DiskGeometry S → ∀ p ∈ S.cell,
        (∃ a, p ∈ On M (u (P.dart a))) ∨ S.filling.1 = 0 ∧ p = S.point := fun hF hS p hp => by
      obtain ⟨κ, h3, -⟩ := fit_dart hF
      rcases cell_dart hS hp with ⟨a, h | ⟨t, ha, h⟩⟩ | h
      · exact .inl ⟨κ a, .inl (h3 a ▸ h)⟩
      · exact .inl ⟨κ a, .inr ⟨t, (h3 a).symm.trans ha, h⟩⟩
      · exact .inr h
    refine ⟨fun i => range (E i).dart, ⟨fun i hi => ?_, fun i hi p hp => ?_, fun i hi p hp => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi t ht => ?_⟩⟩
    · obtain ⟨y, hy⟩ := hex i hi
      obtain ⟨ρ, h5, h6⟩ := hE i hi y hy
      obtain ⟨k1, k2⟩ := hsr i y hy
      refine ⟨y, hy, fun a => ⟨?_, ?_⟩, ?_, ?_, fun o ho => ?_⟩
      · rintro ⟨a', ha'⟩
        refine ⟨ρ.symm a', r.injective (hci ?_)⟩
        rw [h6, ρ.apply_symm_apply, ha']
      · rintro ⟨a', rfl⟩
        exact ⟨ρ a', (h6 a').symm⟩
      · rw [P488.before_word _ _ (by rw [callerSteps, List.length_map, hlen]; exact hi), hs, callerSteps, htr]; exact k2
      · exact (fit_dart (h1 i hi)).choose_spec.2.1.trans (h5.per.trans (P656.valid_perimeter k1))
      · obtain ⟨g1, g2⟩ := P2010.rim_occ y.frame ho
        have hp : (E i).filling.1 = y.frame.lengths.perimeter := h5.per.trans (P656.valid_perimeter k1)
        obtain ⟨a, ha⟩ := P487.bd_exists (E i).filling.2 (by omega) (S48.occSlot y.frame.lengths o)
        refine ⟨(E i).dart a, ⟨a, rfl⟩, ?_, ?_⟩
        · obtain ⟨κ, h7, -, h8⟩ := fit_dart (h1 i hi)
          have h9 := h8 (S48.occSlot y.frame.lengths o)
          rw [ha] at h9
          obtain ⟨a', h10, h11⟩ := Option.map_eq_some_iff.1 h9
          rw [P1487.slotTrace_some h10, h7, h11]
        · have h7 := P656.boundary_get_eq (P656.atRoot y.disk (E i).filling ρ) (show S48.occSlot y.frame.lengths o < (E i).filling.1 by omega) ha
          rw [h5.rim k1, g1] at h7
          exact (congrArg sideNumber (h6 a)).trans (Option.some.inj h7).symm
    · rcases hcell (h1 i hi) (hG.geo i hi) p hp with ⟨a, h⟩ | h
      · exact ⟨_, ⟨a, rfl⟩, h⟩
      · have := hper i hi
        have := (fit_dart (h1 i hi)).choose_spec.2.1
        omega
    · obtain ⟨C', E', h3, h4, h5, h6, h7, -⟩ := h2 i hi
      have hinj : Function.Injective (E i).dart := fun a a' h => by
        obtain ⟨y, hy⟩ := hex i hi.le
        obtain ⟨ρ, -, h8⟩ := hE i hi.le y hy
        have h9 : y.disk.dart (ρ a) = y.disk.dart (ρ a') := by rw [← h8, ← h8, h]
        exact ρ.injective ((hsr i y hy).1.1 h9)
      have hout : ∀ a, a ∉ range E'.dart → (E i).dart a ∉ range (E (i + 1)).dart := by
        rintro a ha ⟨a', h⟩
        obtain ⟨a'', h'⟩ : (E i).dart a ∈ range ((E i).under E').dart := h4 ▸ ⟨a', h⟩
        exact ha ⟨a'', hinj h'⟩
      rcases hp with hp | hp
      · rcases hcell h3 (hG.geoC i) p hp with ⟨a, h⟩ | ⟨h, rfl⟩
        · exact ⟨_, ⟨C'.dart a, rfl⟩, hout _ (h5 a), h⟩
        · obtain ⟨a, h8, h9⟩ := h7 h
          exact ⟨_, ⟨a, rfl⟩, hout a h9, .inl (h8 ▸ P506.sideOrigin_mem_trace M _)⟩
      · have := hper i hi.le
        obtain ⟨a, ha⟩ := P487.bd_exists (E i).filling.2 (by omega) 0
        obtain ⟨κ, h8, -, h9⟩ := fit_dart (h1 i hi.le)
        have h10 := h9 0
        rw [ha] at h10
        obtain ⟨a', h11, h12⟩ := Option.map_eq_some_iff.1 h10
        rw [P1487.slotTrace_some h11, h8, h12] at hp
        exact ⟨_, ⟨a, rfl⟩, hout a (h6 a ha), .inl hp⟩
    · have hi' : i < (callerTrace x c).length := by omega
      refine ⟨(callerTrace x c)[i], List.getElem?_eq_getElem hi', by simp [callerSteps, List.getElem?_eq_getElem hi'], ?_, ?_⟩
      rotate_left
      · obtain ⟨y, hy⟩ := hex i hi.le
        exact P910.event_child ((hsv i y hy).2.1 _ (htr ▸ List.getElem?_eq_getElem hi'))
      have h3 : (callerTrace x c)[i].step = l[i].1 := by
        have h4 : (callerSteps x c)[i]? = (l.map Prod.fst)[i]? := by rw [hw]
        simpa [callerSteps, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi] using h4
      obtain ⟨C', -, h5, -, -, -, -, h6⟩ := h2 i hi
      rw [h3, (fit_dart h5).choose_spec.2.1]
      exact h6 _ (List.getElem?_eq_getElem hi)
    · obtain ⟨C', E', -, h4, -⟩ := h2 i hi
      rintro _ ⟨a, rfl⟩
      obtain ⟨b, hb⟩ : (E (i + 1)).dart a ∈ range ((E i).under E').dart := h4 ▸ ⟨a, rfl⟩
      exact ⟨E'.dart b, hb⟩
    · obtain ⟨κ, h3, h4, -⟩ := fit_dart (h1 i hi.le)
      obtain ⟨a, ha⟩ := ((P1487.good (hG.geo i hi.le)).flags_iff t).1 ht.1
      exact ⟨⟨_, (h3 a).symm.trans ha⟩, ring_corner (hG.geo i hi.le) (hG.geoC i) (hG.geo (i + 1) hi) (h4 ▸ hper i hi.le)
        (hG.step i _ (List.getElem?_eq_getElem hi)) ht⟩

end CriticalFK.P2064
