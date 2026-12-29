import CriticalFK.P1176
import CriticalFK.P1232Replay
import CriticalFK.P873Node

/-! P1378: finite incidence. The base number `b` of the central ring stands on the slot `b` of the blue disk; a caller below the blue root whose
ancestors are no births reads the list of the root. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1378
open ST1 S03 S48 I01 P1176

/-- The blue letter with a given number. -/
theorem letter_at {N : ℕ} (w : Fin N → Bool) {b : ℕ} (hb : b < (Finset.univ.filter fun i => w i = true).card) :
    ∃ j, w j = true ∧ cnt w j.val = b := by
  have hall : (Finset.univ.filter fun i => w i = true).card = cnt w N := by
    unfold cnt; congr 1; ext i; simp
  rw [hall] at hb
  have key : ∀ m ≤ N, b < cnt w m → ∃ j, w j = true ∧ cnt w j.val = b := by
    intro m
    induction m with
    | zero => intro _ h; rw [cnt_zero] at h; omega
    | succ m ih =>
      intro hm h
      by_cases h1 : b < cnt w m
      · exact ih (by omega) h1
      · have h2 := cnt_succ w ⟨m, hm⟩
        dsimp only at h2
        by_cases hw : w ⟨m, hm⟩ = true
        · rw [ite_eq_left hw] at h2
          exact ⟨_, hw, by dsimp only; omega⟩
        · rw [ite_eq_right hw] at h2; omega
  exact key N le_rfl hb

/-- The two flags at a blue letter lie in one triangle. The start of the loop may have any bit here. -/
theorem letter_flags {n : ℕ+} {M : Decorated n} {k l : ℕ} {w : RingWord k l} {D : Disk k} {E : Disk l} (e : TutteSide M ≃ RingDart D E)
    (hn : ∀ a, e (tutteNext M a) = ringNext w D E (e a)) (hc : ∀ a, (∃ s, a = Sum.inl s) ↔ ringCrossed D E (e a))
    {j : Fin (k + l)} (hj : w.val j = true) :
    ∃ u v, e (.inl u) = .inr (j, true) ∧ e (.inl v) = .inr (j, false) ∧ triangleOf M u = triangleOf M v := by
  obtain ⟨u, hu⟩ := (hc (e.symm (.inr (j, true)))).2 (by rw [e.apply_symm_apply]; trivial)
  have hu' : e (.inl u) = .inr (j, true) := by rw [← hu, e.apply_symm_apply]
  have h := hn (.inl u)
  have h1 : ringNext w D E (.inr (j, true)) = .inr (j, false) := by
    have h2 : ringNext w D E (.inr (j, true)) =
      if true = w.val j then .inr (j, !true) else (ringBase w D E j).getD (.inr (j, true)) := rfl
    rw [h2, hj, ite_eq_left rfl]; rfl
  rw [hu', h1] at h
  by_cases h2 : P70.firstFlag M u
  · rw [P70.tutteNext_first M _ h2] at h
    exact ⟨u, seam M u, hu', h, (P70.triangleOf_seam M u).symm⟩
  · rw [P70.tutteNext_second M _ h2] at h
    obtain ⟨s, hs⟩ := (hc _).2 (show ringCrossed D E (e (.inr (triangleOf M u))) by rw [h]; trivial)
    cases hs

/-- **A slot of the blue disk on the boundary of a disk `D`: the ring touches the cell of `D` at the base with the number of the slot.** -/
theorem ring_touch {x : PalmSample} {c : FanCaller (representative x.2.1.1.1)} (hc : finiteCaller x [] = some c)
    (D : EmbeddedDisk (representative x.2.1.1.1)) {t : ℕ} (h1 : t ∈ c.disk.boundary) (h2 : t ∈ D.boundary) {lo hi : ℕ}
    (hlo : lo ≤ c.disk.boundary.idxOf t) (hhi : c.disk.boundary.idxOf t < hi) : ∃ p ∈ (centralPanel x).slice lo hi, p ∈ D.cell := by
  unfold finiteCaller at hc
  obtain ⟨pair, hp, hc⟩ := Option.bind_eq_some_iff.mp hc
  cases Option.some.inj hc
  change t ∈ pair.1.boundary at h1
  change lo ≤ pair.1.boundary.idxOf t at hlo
  change pair.1.boundary.idxOf t < hi at hhi
  unfold embeddedCut at hp
  obtain ⟨q, hq, hp⟩ := Option.bind_eq_some_iff.mp hp
  split_ifs at hp with hex
  cases Option.some.inj hp
  obtain ⟨g1, g2, g3, g4⟩ := hex.choose_spec
  set B : EmbeddedDisk (representative (markedLoop x).map) := ⟨⟨_, q.2.1⟩, fun a => hex.choose.symm (.inl (.inl a)), (markedLoop x).start, true⟩
  set b := B.boundary.idxOf t with hbd
  have hb : b < palmBlue x := by
    have := List.idxOf_lt_length_iff.2 h1
    rwa [P656.boundary_length] at this
  -- the dart with this slot number
  have hget := P656.boundary_get B (i := b) hb
  have ht := Option.some.inj ((List.getElem?_idxOf h1).symm.trans hget)
  have hsl := P656.slotDart_spec B (Nat.zero_lt_of_lt hb) b
  set d := P656.slotDart B (Nat.zero_lt_of_lt hb) b
  obtain ⟨i, -, d', -, hd'⟩ := (P656.boundary_mem D).1 h2
  have hdart : D.dart d' = hex.choose.symm (.inl (.inl d)) := P656.sideNumber_injective (hd'.trans ht)
  -- the letter over the slot
  obtain ⟨j, j1, j2⟩ := letter_at q.1.val (b := b) (by rw [q.1.property]; exact hb)
  obtain ⟨u, v, u1, v1, huv⟩ := letter_flags hex.choose g2 g3 j1
  have hside := blue_side hex.choose g2 g3 j1 v1 (d := d) (by
    rw [show wordRank q.1 j true = b from j2]; exact hsl)
  rw [← hside, Equiv.symm_apply_apply] at hdart
  let tr := triangleFlag (representative x.2.1.1.1) (triangleOf (representative x.2.1.1.1) v)
  let co : Fin 3 := if tr.1.1 ∈ (representative x.2.1.1.1).2 then 2 else 0
  let p : Triangle := triangleCorner 1
  have hbar : barycentric p co = 0 := by
    change barycentric (triangleCorner 1) (if tr.1.1 ∈ (representative x.2.1.1.1).2 then 2 else 0) = 0
    split_ifs <;> simp [barycentric, triangleCorner]
  have hmem : flagInclusion (representative x.2.1.1.1).1.val tr p ∈ tutteSideTrace (representative x.2.1.1.1) (D.dart d') := by
    rw [hdart]; exact Or.inl ⟨p, hbar, rfl⟩
  refine ⟨_, ?_, Or.inl (Or.inr (mem_iUnion.2 ⟨d', hmem⟩))⟩
  refine mem_iUnion₂.2 ⟨tr, ?_, p, rfl⟩
  -- the panel at the letter
  have key : ∃ i : Fin (centralPanel x).length, (centralPanel x).baseIndex i = b ∧ (centralPanel x).flag i = some u := by
    have e : centralPanel x = ⟨palmBlue x + palmRed x, palmBlue x, (fun i => ((List.ofFn q.1.val).take (i.val+1)).count true - 1),
        (fun i => crossedFlag (hex.choose.symm (.inr (i,q.1.val i)))),
        (fun i => (S03.ringBase q.1 q.2.1 q.2.2 i).map (fun a => sideNumber (hex.choose.symm a))), q.1.val⟩ := by
      unfold centralPanel
      dsimp only
      rw [show selectedCut (markedLoop x) (palmBlue x) (palmRed x) = some q from hq]
      exact dite_eq_left hex
    rw [e]
    refine ⟨j, ?_, ?_⟩
    · change ((List.ofFn q.1.val).take (j.val+1)).count true - 1 = b
      rw [cnt_take q.1.val (j.val + 1) j.isLt, cnt_succ, ite_eq_left j1, j2, Nat.add_sub_cancel]
    · change crossedFlag (hex.choose.symm (.inr (j, q.1.val j))) = _
      rw [j1, ← u1, Equiv.symm_apply_apply]; rfl
  obtain ⟨i, i1, i2⟩ := key
  refine ⟨i, by rw [i1]; exact hlo, by rw [i1]; exact hhi, _, i2, ?_⟩
  rw [P70.triangleOf_triangleFlag]
  exact huv.symm

/-- Callers without a birth on the way read the list of the blue root. -/
theorem same_list {x : PalmSample} {c0 : FanCaller (representative x.2.1.1.1)} (h0 : finiteCaller x [] = some c0) :
    ∀ (a : List ℕ), (∀ b, b <+: a → b ≠ [] → ∀ c, finiteCaller x (sideAddress false b) = some c → c.fresh = false) →
      ∀ c, finiteCaller x (sideAddress false a) = some c → c.poolKey = c0.poolKey ∧ c.originalRim = c0.originalRim := by
  intro a
  induction a using List.reverseRecOn with
  | nil =>
    intro _ c hc
    obtain rfl := Option.some.inj (h0.symm.trans hc)
    exact ⟨rfl, rfl⟩
  | append_singleton a i ih =>
    intro hf c hc
    have hfc := hf _ List.prefix_rfl (by simp) c hc
    have e : sideAddress false (a ++ [i]) = P873.child (sideAddress false a) i := by
      cases a <;> simp [sideAddress, P873.child]
    rw [e, P873.finiteCaller_child] at hc
    obtain ⟨d, hd, hc⟩ := Option.bind_eq_some_iff.1 hc
    obtain ⟨k1, k2⟩ := ih (fun b hb => hf b (hb.trans (List.prefix_append _ _))) d hd
    rcases P1232.child_shape (List.mem_of_getElem? hc) with ⟨h, -⟩ | ⟨-, h1, h2⟩
    · rw [h] at hfc; cases hfc
    · exact ⟨h1.trans k1, h2.trans k2⟩

theorem target_same {k : ℕ} {x : FiniteSample k} {c c' : FanCaller (representative x.1.1)} (h1 : c.poolKey = c'.poolKey)
    (h2 : c.originalRim = c'.originalRim) (j : ℕ) : c.targetAt x j = c'.targetAt x j := by
  unfold FanCaller.targetAt; rw [h1, h2]

end CriticalFK.P1378
#print axioms CriticalFK.P1378.ring_touch
#print axioms CriticalFK.P1378.same_list
