import CriticalFK.P2018Iface
import CriticalFK.P1981Whole
import CriticalFK.P1925Plan

/-! P2018. `P1925.Gap5`: a created or consumed interface meets the rim of a loose caller in a bounded number of arcs with one direction. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2018
open I01 S08 S03 P799 P965 P872 P865 P1514 P1893
open P873 (child nameDarts IsCentral)
open P1302 (callers readsTarget)
open P1751 (requests)
open P1647 (slot_of mosaic_valid)
open P1981 (caller kid_reads kid_mem)
open P1925 (Step)

variable {ch : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {n a : S12.Address} {i : ℕ}

/-- The rim of a caller against the rims of the two roots. -/
theorem root_fol (D : Draft ch P m x) (ha : a ∈ callers ch) {d} (hd : mosaicCaller x a = some d) {pair}
    (hp : embeddedCut (markedLoop x) = some pair) :
    Fol (8 * a.length) d.disk.boundary (Link pair.1.boundary) ∧ Fol (8 * a.length) d.disk.boundary (Link pair.2.boundary) := by
  obtain ⟨c, c', h1, h2, h3, h4⟩ := P1648.root_disks hp
  have hr := P1981.roots_apart h1
  have key : ∀ {n n' c c'}, mosaicCaller x n = some c → mosaicCaller x n' = some c' → Disjoint (nameDarts x n) (nameDarts x n') → Under n a →
      Fol (8 * a.length) d.disk.boundary (Link c.disk.boundary) ∧ Fol (8 * a.length) d.disk.boundary (Link c'.disk.boundary) := by
    intro n n' c c' hc hc' hdj hu
    refine ⟨?_, (fol_none fun v hv hv' => ?_).mono (Nat.zero_le _)⟩
    · rcases below_fol D hu ha with rfl | h
      · cases hd.symm.trans hc
        exact fol_self.mono (Nat.zero_le _)
      · exact h hd (P874.requestState_zero hc)
    · obtain ⟨t, ht, rfl⟩ := slot_of hv
      obtain ⟨t', ht', h3⟩ := slot_of hv'
      obtain rfl := P656.sideNumber_injective h3
      exact Set.disjoint_left.mp hdj ((under_some hu hd).choose_spec.2 (by rw [nameDarts_eq hd]; exact ht)) (by rw [nameDarts_eq hc']; exact ht')
  rw [← h2, ← h4]
  rcases under_root a with hu | hu
  · exact key h1 h3 hr hu
  · exact (key h3 h1 hr.symm hu).symm

/-- Interfaces of a slice of the central ring. -/
theorem central_fol (D : Draft ch P m x) (ha : a ∈ callers ch) {d} (hd : mosaicCaller x a = some d) {t u : MosaicTime}
    (hi : (requests ch)[i]? = some (.central t u)) (b : Bool) (k : ℕ) :
    ∃ up, Fol (2 * (8 * a.length) + 12) d.disk.boundary (Step up (chartInterface x P ch.key.requests m (i, b, k))) := by
  cases b
  · rw [P1648.port_read hi]
    refine ⟨true, ?_⟩
    simpa [MosaicPiece.inputs, P865.request_eq] using step_nil.mono (Nat.zero_le _)
  obtain ⟨pair, hp⟩ := cut_of hd
  obtain ⟨c, c', h1, h2, h3, h4⟩ := P1648.root_disks hp
  obtain ⟨f1, f2⟩ := root_fol D ha hd hp
  obtain ⟨q1, q2, q3, q4, q5⟩ := P1648.central_read hi (P1981.legal D hi) hp
  obtain ⟨-, s1, s2, -⟩ := P874.central_split x hp
  rcases k with _ | _ | k
  · rw [q3]
    refine ⟨true, (fwd_fol (P656.boundary_nodup _ ?_) f1 (by rw [P656.boundary_length, s1]; exact q2)).mono (by omega)⟩
    rw [← h2]; exact (mosaic_valid h1).1
  · rw [q4]
    refine ⟨false, (back_fol (P656.boundary_nodup _ ?_) f2 (by rw [P656.boundary_length, s2]) ?_).mono (by omega)⟩
    · rw [← h4]; exact (mosaic_valid h3).1
    · exact (P1648.inner_mono _ q2).trans (CriticalFK.P1645.central_total ⟨c, h1⟩ D.2.2.2.2.1).le
  · rw [q5]; exact ⟨true, step_nil.mono (Nat.zero_le _)⟩

/-- **One chart**: each firm interface and the rim of a loose caller. -/
theorem firm_fol (D : Draft ch P m x) (ha : Loose ch x a) {d} (hd : mosaicCaller x a = some d) {q : BoundaryPort} (hq : P1925.FirmPort ch x q) :
    ∃ up, Fol (2 * (8 * a.length) + 12) d.disk.boundary (Step up (chartInterface x P ch.key.requests m q)) := by
  obtain ⟨i, b, k⟩ := q
  cases hi : (requests ch)[i]? with
  | none =>
    refine ⟨true, ?_⟩
    have : chartInterface x P ch.key.requests m (i, b, k) = [] := by
      simp only [chartInterface, pieces_get, pieceAt, show (mosaicRequests ch.key.requests)[i]? = none from hi, Option.map_none]
    rw [this]; exact step_nil.mono (Nat.zero_le _)
  | some r =>
    by_cases hc : IsCentral r
    · obtain ⟨t, u, rfl⟩ := hc
      exact central_fol D ha.1 hd hi b k
    by_cases ht : ∃ n, r = .terminal n .start
    · obtain ⟨n, rfl⟩ := ht
      have hl := hq.2 n hi
      have hn : n ∈ callers ch := P1981.mem_of hi
      have hne : a ≠ n := fun h => hl (h ▸ ha)
      have H := placed D hn hne ha.1 ha.2.2 hd
      cases b
      swap
      · rw [P1648.port_read hi]
        refine ⟨true, ?_⟩
        simpa [MosaicPiece.outputs, P865.request_eq] using step_nil.mono (Nat.zero_le _)
      obtain ⟨c, hc⟩ := caller D hn
      have hb : poolBirth x n = n := by
        by_contra h
        exact hl ⟨hn, h, P1981.whole_not D hi⟩
      have hf : c.fresh = true := (P1920.freshAt_eq hc).symm.trans ((P1920.birth_iff (P1986.whole' D) hn).2 hb)
      rw [P1981.start_input hi hc, P1981.startInput]
      rw [ite_eq_left hf]
      rcases k with _ | k
      · exact ⟨true, ((H.state (P874.requestState_zero hc)).steps zip_step fun v _ i hi => List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hi)).mono (by omega)⟩
      · exact ⟨true, by simpa using step_nil.mono (Nat.zero_le _)⟩
    · have hf : ∀ n, r ≠ .terminal n .start := fun n h => ht ⟨n, h⟩
      by_cases hfr : ∃ n, r = .fresh n
      · obtain ⟨n, rfl⟩ := hfr
        rw [P1648.port_read hi]
        refine ⟨true, ?_⟩
        cases b <;> simpa [MosaicPiece.outputs, MosaicPiece.inputs, P865.request_eq] using step_nil.mono (Nat.zero_le _)
      have hr : readsTarget ch r.address := ⟨r, List.mem_of_getElem? hi, rfl, hf _, fun t u h => hc ⟨t, u, h⟩⟩
      exact work_fol D hi hc hf (placed D (P1981.mem_of hi) (fun h => ha.2.2 (by rw [h]; exact hr)) ha.1 ha.2.2 hd) b k

/-- **Few arcs in one direction.** -/
theorem Gap5_of : CriticalFK.P1925.Gap5 := by
  intro c _
  refine ⟨2 * (8 * ((callers c).map List.length).sum) + 12, fun P _ m x D _ a e ha he q hq => ?_⟩
  obtain ⟨up, h⟩ := firm_fol D ha he hq
  refine ⟨up, (h.count (P656.boundary_nodup _ (mosaic_valid he).1)).trans ?_⟩
  have := List.single_le_sum (l := (callers c).map List.length) (fun _ _ => Nat.zero_le _) a.length (List.mem_map_of_mem ha.1)
  omega

end CriticalFK.P2018
#print axioms CriticalFK.P2018.Gap5_of
