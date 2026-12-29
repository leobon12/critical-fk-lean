import CriticalFK.P1804Wrap

/-! P1804: **`P1629.Gap8`**, from the source of a row to the first rim. A slot of a sweep or of the outer side of a ring slice keeps its height above the
target until the bridge child takes it (`kept`); the slots of the central ring and of the inner side of a slice are in `P1804Wrap`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1804
open I01 S08 S03 P799 P873 P872 P1649 P1514
open P866 hiding sideLen
open P865 hiding reqs
open P965 (sideLen)

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n a : S12.Address} {c : FiniteChartCode}

theorem child_nil (n : S12.Address) (s : ℕ) : child n s ≠ [] := by
  unfold child; split_ifs <;> simp

theorem after_ledger (hL : Ledger c) {i r} (hi : (reqs c)[i]? = some r) (hr : moves r = true) {T : PalmSample → ℝ → MosaicMarks → ℕ}
    (H : ∀ x P m, c.Realized x P m → ∃ w, (readMosaicPiece x P (reqs c) m i r).after = some w ∧ mosaicState x r.address (T x P m) = some w)
    (s : F14.Side) : AffineOn c fun x P m => (sideLen x r.address (T x P m) s : ℤ) - sideLen x r.address 0 s := by
  refine (hL.after i r s hi hr).congr fun x P m hx => ?_
  obtain ⟨w, h1, h2⟩ := H x P m hx
  rw [piece, pieces_get, pieceAt, show (mosaicRequests c.key.requests)[i]? = _ from hi]
  simp only [Option.map_some, Option.bind_some]
  erw [h1, ledger_zero, ledger_len h2]

theorem ring_after {q : MosaicRequests} {i r} (hr : isRing r = true) (hv : (readMosaicPiece x P q m i r).Valid P q m)
    {e} (he : (readMosaicPiece x P q m i r).events = [e]) : (readMosaicPiece x P q m i r).after = some e.after := by
  cases r <;> simp only [isRing, Bool.false_eq_true] at hr
  all_goals
    simp only [readMosaicPiece] at he ⊢
    split at he
    · simp at he
    · next h => simp only [List.cons.injEq, and_true] at he; simp only [he]

/-- One child for all realizations. -/
theorem one_child {T : PalmSample → ℝ → MosaicMarks → ℕ} {q : Row}
    (H : ∀ x P m, c.Realized x P m → ∃ s, a = child n s ∧ T x P m ≤ birthStep x n s ∧ Bd x n (birthStep x n s) (slot c q x P m))
    {x0 P0 m0} (h0 : c.Realized x0 P0 m0) : ∃ s, a = child n s ∧ ∀ x P m, c.Realized x P m → T x P m ≤ birthStep x n s := by
  obtain ⟨s, h1, -⟩ := H x0 P0 m0 h0
  refine ⟨s, h1, fun x P m hx => ?_⟩
  obtain ⟨s', h2, h3, -⟩ := H x P m hx
  obtain rfl := (P1629.child_inj (h1.symm.trans h2)).2
  exact h3

/-- **A slot of a sweep.** -/
theorem gap_sweep (hC : Chains c) (hS : Steady c) (hL : Ledger c) {q : Row} (hq : q.In c) (ha : a <+: q.address c) (hon : OnRim c q a)
    (hoff : ∀ a', a' <+: a → a' ≠ a → OffRim c q a') {t u} (hi : (reqs c)[q.source.1]? = some (.sweep n t u)) :
    AffineOn c fun x P m => rimPos x a (slot c q x P m) - sourcePos c q x P m := by
  by_cases hex : ∃ x P m, c.Realized x P m
  swap
  · exact .empty (fun x P m h => hex ⟨x, P, m, h⟩) _
  obtain ⟨x0, P0, m0, hx0⟩ := hex
  have hy := (row_slot hq hx0).2.2.2.1
  let T := fun x P m => (readMosaicPiece x P (reqs c) m q.source.1 (.sweep n t u)).last
  have B := fun x P m (hx : c.Realized x P m) => by
    have h := (row_slot hq hx).1
    rw [show q.source = (q.source.1, true, q.source.2.2) from Prod.ext rfl (Prod.ext (row_slot hq hx).2.2.1 rfl)] at h
    exact sweep_slot hi ((adm_of hx.1).valid _ _ hi) hy h
  obtain ⟨s, rfl, hle⟩ := one_child (T := T) (a := a) (n := n) (q := q) (fun x P m hx => by
    obtain ⟨H, z, w, h1, h2, h3, h4, h5, h6, -⟩ := B x P m hx
    obtain ⟨d, h7, h8⟩ := P1647.slot_of h6
    obtain ⟨c1, hc1⟩ := H.1
    obtain ⟨s, hs⟩ := strictly (adm_of hx.1) ⟨_, List.mem_of_getElem? hi, (by rintro ⟨_, _, h⟩; cases h), .refl⟩ (occurs_consumer hq hx) ha h1
      ((state_anti hc1 h4 h1 h2).2 h7) h8 h5 (hon x P m hx)
    exact ⟨s, child_of_state H ⟨w, h2, h6⟩ (hon x P m hx) (fun a' h h' => hoff a' h h' x P m hx) hs⟩) hx0
  refine kept hC hS hL (occurs_of hq hx0 ha (child_nil n s)) hon (T := T) (σ₀ := if q.source.2.2 = 0 then .left else .right) (A := fun _ _ _ => 0)
    (after_ledger hL hi rfl (fun x P m hx => ?_) _) (.const 0) fun x P m hx => ?_
  · obtain ⟨-, z, w, h1, h2, h3, -⟩ := B x P m hx
    exact ⟨w, h3, h2⟩
  · obtain ⟨H, z, w, h1, h2, h3, h4, h5, h6, h7⟩ := B x P m hx
    refine ⟨H, ⟨w, h2, h6⟩, hle x P m hx, fun σ g hO => ?_⟩
    obtain ⟨h8, h9⟩ := h7 σ g hO
    refine ⟨h8, ?_⟩
    rw [h9, h8]
    have hsrc : (if (if q.source.2.2 = 0 then F14.Side.left else .right) = .left then - sourcePos c q x P m else sourcePos c q x P m) =
        -((wit c q x P m).1.2 : ℤ) := by
      unfold sourcePos sgn
      rcases hy with h | h <;> rw [h] <;> simp
    rw [hsrc, add_zero]; rfl

/-- **A slot on the outer side of a slice of a ring.** -/
theorem gap_outer (hC : Chains c) (hS : Steady c) (hL : Ledger c) {q : Row} (hq : q.In c) (ha : a <+: q.address c) (hon : OnRim c q a)
    (hoff : ∀ a', a' <+: a → a' ≠ a → OffRim c q a') {r} (hi : (reqs c)[q.source.1]? = some r) (hr : isRing r = true) (hch : r.isChunk = true)
    (hy : q.source.2.2 = 0) : AffineOn c fun x P m => rimPos x a (slot c q x P m) - sourcePos c q x P m := by
  by_cases hex : ∃ x P m, c.Realized x P m
  swap
  · exact .empty (fun x P m h => hex ⟨x, P, m, h⟩) _
  obtain ⟨x0, P0, m0, hx0⟩ := hex
  have hju := (ring_jump hr).1
  let T := fun x P m => firstAt x P m (reqs c) q.source.1 + 1
  have B := fun x P m (hx : c.Realized x P m) => by
    have h := (row_slot hq hx).1
    rw [show q.source = (q.source.1, true, 0) from Prod.ext rfl (Prod.ext (row_slot hq hx).2.2.1 hy)] at h
    exact outer_slot hi hr ((adm_of hx.1).valid _ _ hi) h
  obtain ⟨S, S', hSc, -, hpl⟩ := ring_place hS (mem_rings.2 ⟨r, hi, hr, rfl⟩) hx0
  obtain ⟨-, -, e0, s0, runs0, -, he0, -, hs0, -⟩ := B x0 P0 m0 hx0
  obtain ⟨s, rfl, hle⟩ := one_child (T := T) (a := a) (n := r.address) (q := q) (fun x P m hx => by
    obtain ⟨H, z, e, s1, runs, h1, h2, h3, h4, h5, h6, -⟩ := B x P m hx
    obtain ⟨d, h7, h8⟩ := P1647.slot_of h6
    obtain ⟨c1, hc1⟩ := H.1
    obtain ⟨s, hs⟩ := strictly (adm_of hx.1) ⟨r, List.mem_of_getElem? hi, (by rintro ⟨_, _, rfl⟩; cases hr), .refl⟩ (occurs_consumer hq hx) ha h1
      ((state_anti hc1 (Nat.le_succ _) h1 h3).2 h7) h8 h5 (hon x P m hx)
    exact ⟨s, child_of_state H ⟨_, h3, h6⟩ (hon x P m hx) (fun a' h h' => hoff a' h h' x P m hx) hs⟩) hx0
  have hst : AffineOn c fun x P m => st x P m (reqs c) q.source.1 := by
    refine (AffineOn.sum S (fun j x P m => outerAt x P m (reqs c) j) fun j hj => ?_).congr fun x P m hx => ?_
    · obtain ⟨r, h1, h2⟩ := hSc j hj; exact aff_outer h1 h2
    · obtain ⟨-, z, e, s1, runs, h1, h2, h3, h4, -⟩ := B x P m hx
      exact (hpl x P m hx e s1 runs h2 h4).1
  have hsp : AffineOn c fun x P m => sp x P m (reqs c) q.source.1 := by
    refine (hst.add (aff_outer hi hch)).congr fun x P m hx => ?_
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hlt, -⟩ := ring_read hr ((adm_of hx.1).valid _ _ hi)
    rw [outer_diff hi (by rw [st_eq hi, sp_eq hi]; exact hlt)]; ring
  have hA : AffineOn c fun x P m => if s0 = .left then 1 - (st x P m (reqs c) q.source.1 : ℤ) else 1 - (sp x P m (reqs c) q.source.1 : ℤ) := by
    by_cases h : s0 = .left
    · simpa only [h, ite_true] using (AffineOn.const 1).sub hst
    · simpa only [h, ite_false] using (AffineOn.const 1).sub hsp
  refine kept hC hS hL (occurs_of hq hx0 ha (child_nil _ s)) hon (T := T) (σ₀ := s0)
    (after_ledger hL hi (by cases r <;> first | rfl | cases hr) (fun x P m hx => ?_) _) hA fun x P m hx => ?_
  · obtain ⟨H, z, e, s1, runs, h1, h2, h3, -⟩ := B x P m hx
    obtain ⟨e1, -, g1, g2⟩ := jump_event hx hi hju
    cases h2.symm.trans g2
    exact ⟨_, ring_after hr ((adm_of hx.1).valid _ _ hi) g1, h3⟩
  · obtain ⟨H, z, e, s1, runs, h1, h2, h3, h4, h5, h6, h7⟩ := B x P m hx
    have hs := side_same hS hx hx0 hi hju h2 he0
    rw [h4, hs0] at hs
    obtain rfl : s1 = s0 := hs
    refine ⟨H, ⟨_, h3, h6⟩, hle x P m hx, fun σ g hO => ?_⟩
    obtain ⟨rfl, h9⟩ := h7 σ g hO
    refine ⟨rfl, ?_⟩
    have hsrc : sourcePos c q x P m = (wit c q x P m).1.2 := by simp [sourcePos, sgn, hy]
    rw [h9, hsrc]
    simp only [T]
    split_ifs
    · show _ = (_ : ℤ); ring_nf
    · show _ = (_ : ℤ); ring_nf

/-- **From the source to the first rim.** -/
theorem Gap8_of : CriticalFK.P1629.Gap8 := by
  intro c hN hS hF hL q hq a ha hon hoff
  by_cases hex : ∃ x P m, c.Realized x P m
  swap
  · exact .empty (fun x P m h => hex ⟨x, P, m, h⟩) _
  obtain ⟨x0, P0, m0, hx0⟩ := hex
  obtain ⟨r, hi⟩ := source_req hq hx0
  obtain ⟨h1, -, ho, hy, -⟩ := row_slot hq hx0
  have hpl := hN.form.plain r (List.mem_of_getElem? hi)
  have none : (readMosaicPiece x0 P0 (reqs c) m0 q.source.1 r).outputs = [] → False := fun h => by
    rw [show q.source = (q.source.1, true, q.source.2.2) from Prod.ext rfl (Prod.ext ho rfl), P1648.port_read hi, ite_eq_left rfl] at h1
    erw [h] at h1
    simp at h1
  cases r with
  | fresh b => exact ((hpl b).1 rfl).elim
  | face b κ => exact ((hpl b).2 κ rfl).elim
  | bridge b ε => exact (none (by unfold MosaicPiece.outputs; rw [request_eq])).elim
  | terminal b t => exact (none (by unfold MosaicPiece.outputs; rw [request_eq])).elim
  | central t u => exact gap_central hS hF hL hq ha hon hoff hi
  | sweep n t u => exact gap_sweep hN.chains hS hL hq ha hon hoff hi
  | chunk n κ t u =>
    rcases hy with hy | hy
    · exact gap_outer hN.chains hS hL hq ha hon hoff hi rfl rfl hy
    · exact gap_inner hS hF hL hq ha hon hoff hi rfl hy

end CriticalFK.P1804
#print axioms CriticalFK.P1804.Gap8_of
