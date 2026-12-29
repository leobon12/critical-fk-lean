import CriticalFK.P1401Child
import CriticalFK.P580Read
import CriticalFK.P587Observe

/-! P1401: which parts of a sample the buffers and the retained record read. Two samples with
the same past of a run have the same buffers and the same record up to the helper's marks. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1401
open I01 F14 S19 P577

/-! ### Paths read raw increments only -/

def coordSum (v : List S08.RawMove) (a : Fin 2) : ℤ :=
  (v.map fun m => if m.1 = (if a = 0 then Side.left else .right) then m.2 else 0).sum

lemma path_prim (T : SegmentTrace) (t : ℤ) (a : Fin 2) :
    T.path t a = coordSum ((prim T.steps).take t.toNat) a := by
  unfold SegmentTrace.path coordSum prim
  rw [← List.map_take, List.map_map]
  rfl

lemma trace_prim {T T' : SegmentTrace} (hp : T.perimeter = T'.perimeter)
    (hs : prim T.steps = prim T'.steps) :
    T.height = T'.height ∧ T.floor = T'.floor ∧ T.steps.length = T'.steps.length := by
  have h1 : T.path = T'.path := by funext t a; rw [path_prim, path_prim, hs]
  refine ⟨by funext u; simp only [SegmentTrace.height, h1],
    by funext u; simp only [SegmentTrace.floor, h1, hp], ?_⟩
  rw [← prim_length, ← prim_length, hs]

lemma run_path (r : HelperRun) (tail : List S08.RawMove) {t : ℤ}
    (ht : t.toNat ≤ r.trace.steps.length) (a : Fin 2) :
    r.path tail t a = coordSum ((prim r.trace.steps).take t.toNat) a := by
  unfold HelperRun.path
  generalize t.toNat = n at ht ⊢
  induction n with
  | zero => simp [coordSum]
  | succ n ih =>
    have hn : n < r.trace.steps.length := by omega
    have hn' : n < (prim r.trace.steps).length := by rw [prim_length]; exact hn
    have h1 : r.increment tail n = (prim r.trace.steps)[n] := by
      simp [HelperRun.increment, List.getElem?_eq_getElem hn, prim]
    rw [Finset.sum_range_succ, ih (by omega), h1, List.take_succ_eq_append_getElem hn']
    unfold coordSum
    rw [List.map_append, List.sum_append]
    congr 1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

/-! ### Twin charges -/

/-- Everything which a record reads from a charge, except the marks of its run. -/
structure ChargeTwin (q q' : Charge) : Prop where
  aperture : q.aperture = q'.aperture
  slot : q.slot = q'.slot
  before : P587.Same q.before q'.before
  key : q.run.key = q'.run.key
  size : q.run.filling.1 = q'.run.filling.1
  start : q.run.slot = q'.run.slot
  position : q.position = q'.position
  perimeter : q.run.trace.perimeter = q'.run.trace.perimeter
  moves : prim q.run.trace.steps = prim q'.run.trace.steps

/-- Two views with the same main word, base and aperture, and twin charges. -/
structure ViewTwin (w w' : PassageView) (q q' : Charge) : Prop where
  perimeter : w.trace.perimeter = w'.trace.perimeter
  words : w.trace.steps.map Prod.fst = w'.trace.steps.map Prod.fst
  base : w.base = w'.base
  aperture : w.aperture = w'.aperture
  child : (w.trace.fillingAt w.aperture.step).1 = (w'.trace.fillingAt w.aperture.step).1
  charge : w.charge = some q
  charge' : w'.charge = some q'
  twin : ChargeTwin q q'

variable {e : PassageCase} {r P : ℝ} {w w' : PassageView} {q q' : Charge}

lemma ViewTwin.facts (h : ViewTwin w w' q q') : w.trace.path = w'.trace.path ∧
    w.trace.height = w'.trace.height ∧ w.trace.floor = w'.trace.floor ∧
    w.trace.label = w'.trace.label ∧ w.trace.apertureSlot = w'.trace.apertureSlot ∧
    w.trace.steps.length = w'.trace.steps.length := by
  obtain ⟨h1,h2,h3⟩ := P574.label_congr h.perimeter h.words
  exact ⟨P574.path_congr h.words,h1,h2,h3,P574.slot_congr h.perimeter h.words,
    by simpa using congrArg List.length h.words⟩

lemma offset_twin (h : ChargeTwin q q') : q.offset = q'.offset := by
  unfold Charge.offset Charge.leftDepth Charge.rightDepth
  rw [h.size, h.start, h.position]

theorem buffers_twin (h : ViewTwin w w' q q') (g : ℕ)
    (hl : helperInner e r ≤ q.run.trace.steps.length) :
    buffersOf e r P g w = buffersOf e r P g w' := by
  obtain ⟨h1,h2,h3,h4,-,h6⟩ := h.facts
  obtain ⟨g1,g2,g3⟩ := trace_prim h.twin.perimeter h.twin.moves
  have hL : w.label e = w'.label e := by unfold PassageView.label; rw [h4, h.base]
  have hfit : w.Fits e ↔ w'.Fits e := by
    unfold PassageView.Fits; rw [h.aperture, h.charge, h.charge']; rfl
  have hm : ∀ b, q.before.margin (w.trace.fillingAt w.aperture.step) q.slot b =
      q'.before.margin (w'.trace.fillingAt w.aperture.step) q'.slot b := fun b => by
    rw [h.twin.slot]
    exact P587.margin_congr h.twin.before h.child _ _
  have hosc : (Finset.range (helperInner e r + 1)).sup (fun j =>
      (Finset.univ : Finset (Fin 2)).sup fun a => (q.run.path q.tail j a).natAbs) =
      (Finset.range (helperInner e r + 1)).sup fun j =>
      (Finset.univ : Finset (Fin 2)).sup fun a => (q'.run.path q'.tail j a).natAbs := by
    refine Finset.sup_congr rfl fun j hj => Finset.sup_congr rfl fun a _ => ?_
    have hj' : j ≤ helperInner e r := by have := Finset.mem_range.1 hj; omega
    rw [run_path _ _ (by simpa using hj'.trans hl), run_path _ _ (by
      rw [← g3]; simpa using hj'.trans hl), h.twin.moves]
  unfold buffersOf
  by_cases hf : w.Fits e
  · have hf' := hfit.1 hf
    simp only [hf, hf', not_true, ite_false, h.charge, h.charge', hL]
    rw [← h.base, ← h.aperture, h1, h2, h3, h6]
    by_cases hh : e.hasHelper = true
    · simp only [hh, ite_true, Option.map_some, Option.getD_some, hm, hosc, offset_twin h.twin, g1, g2, g3]
    · simp only [hh, ite_false, Option.map_none, Option.getD_none, Bool.false_eq_true]
  · have hf' : ¬ w'.Fits e := fun h' => hf (hfit.2 h')
    simp only [hf, hf', not_false_eq_true, ite_true]

/-- With a helper, the buffers need a run up to the outer cut. -/
theorem run_long (hv : e.regime.Valid) (hh : e.hasHelper = true) (hc : w.charge = some q) {g : ℕ}
    (hb : S20.Buffered e.regime r P (buffersOf e r P g w) e.hasHelper (decide (e.kind ≠ .none)) false) :
    helperOuterCut e r ≤ q.run.trace.steps.length := by
  by_contra hcon
  have hkind : e.kind ≠ .none := by
    intro h0
    simp [PassageCase.hasHelper, h0] at hh
  obtain ⟨-,hP,-,-,hcl,h4,-⟩ := hb
  have hex : (0:ℝ) < e.regime.exterior := by
    have h1 : (0:ℚ) < e.regime.exterior := by
      obtain ⟨-,-,-,-,h1,h2,h3,-⟩ := hv; linarith
    exact_mod_cast h1
  have hsep : (0:ℝ) < e.regime.separation := by
    have h1 : (0:ℚ) < e.regime.separation := by
      obtain ⟨-,-,-,-,h1,h2,-,h3,-⟩ := hv; linarith
    exact_mod_cast h1
  by_cases hf : w.Fits e
  · have h5 := (h4 (by simpa using hkind)).2.2
    unfold buffersOf at h5
    simp only [hf, not_true, ite_false, hh, ite_true, hc, not_le.1 hcon, Nat.cast_zero,
      Bool.false_eq_true, add_zero] at h5
    exact absurd h5 (not_lt.2 (mul_pos hsep hP).le)
  · have h5 := hcl 0
    unfold buffersOf at h5
    simp only [hf, not_false_eq_true, ite_true, failedBuffers, Int.cast_zero, Bool.false_eq_true,
      ite_false, add_zero] at h5
    exact absurd h5 (not_lt.2 (mul_pos hex hP).le)

theorem buffers_charge (hv : e.regime.Valid) (hh : e.hasHelper = true) {g : ℕ}
    (hb : S20.Buffered e.regime r P (buffersOf e r P g w) e.hasHelper (decide (e.kind ≠ .none)) false) :
    w.Fits e ∧ ∃ q, w.charge = some q := by
  by_cases hf : w.Fits e
  · exact ⟨hf, Option.isSome_iff_exists.1 (hf.2 hh)⟩
  · obtain ⟨-,hP,-,-,hcl,-⟩ := hb
    have hex : (0:ℝ) < e.regime.exterior := by
      have h1 : (0:ℚ) < e.regime.exterior := by
        obtain ⟨-,-,-,-,h1,h2,h3,-⟩ := hv; linarith
      exact_mod_cast h1
    have h5 := hcl 0
    unfold buffersOf at h5
    simp only [hf, not_false_eq_true, ite_true, failedBuffers, Int.cast_zero, Bool.false_eq_true,
      ite_false, add_zero] at h5
    exact absurd h5 (not_lt.2 (mul_pos hex hP).le)

/-! ### Records -/

/-- The retained main blocks see the same fillings. -/
def BlocksSame (e : PassageCase) (r : ℝ) (w w' : PassageView) : Prop :=
  (w.trace.steps.drop (w.base - outerCut e r false)).take (outerCut e r false - innerCut e r) =
    (w'.trace.steps.drop (w.base - outerCut e r false)).take (outerCut e r false - innerCut e r) ∧
  (w.trace.steps.drop (w.base + innerCut e r)).take (outerCut e r true - innerCut e r) =
    (w'.trace.steps.drop (w.base + innerCut e r)).take (outerCut e r true - innerCut e r)

/-- The marked steps of the helper in its retained window. -/
def window (e : PassageCase) (r : ℝ) (q : Charge) : List Content :=
  (q.run.trace.steps.drop (helperInner e r)).take (helperOuterCut e r - helperInner e r)

lemma prim_slice (L : List Content) (a n : ℕ) :
    prim ((L.drop a).take n) = ((prim L).drop a).take n := by
  simp [prim, List.map_take, List.map_drop]

lemma block_moves (l : List Content) :
    (l.map plainMove).map (fun m => S08.forgetStep m.step) = prim l := by
  rw [List.map_map]; rfl

theorem record_twin (hh : e.hasHelper = true) (h : ViewTwin w w' q q') (hb : BlocksSame e r w w')
    (hl : helperInner e r ≤ q.run.trace.steps.length) :
    helperWords (passageRecord e r P w) = helperWords (passageRecord e r P w') ∧
      (window e r q = window e r q' → passageRecord e r P w = passageRecord e r P w') := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h.facts
  obtain ⟨-,-,g3⟩ := trace_prim h.twin.perimeter h.twin.moves
  have hL : w.label e = w'.label e := by unfold PassageView.label; rw [h4, h.base]
  have e1 : w.trace.block (w.base - outerCut e r false) (outerCut e r false - innerCut e r)
      (-(outerCut e r false : ℤ)) = w'.trace.block (w'.base - outerCut e r false)
      (outerCut e r false - innerCut e r) (-(outerCut e r false : ℤ)) := by
    unfold SegmentTrace.block
    rw [← h.base, hb.1]
  have e2 : w.trace.block (w.base + innerCut e r) (outerCut e r true - innerCut e r)
      (innerCut e r) = w'.trace.block (w'.base + innerCut e r)
      (outerCut e r true - innerCut e r) (innerCut e r) := by
    unfold SegmentTrace.block
    rw [← h.base, hb.2]
  have e3 : w.trace.seam = w'.trace.seam := by
    funext u H
    have hu : w.trace.steps[u]?.map Prod.fst = w'.trace.steps[u]?.map Prod.fst := by
      simpa only [List.getElem?_map] using congrArg (fun l : List Step => l[u]?) h.words
    unfold SegmentTrace.seam
    rw [hu, h2, h3]
  have e4 : ∀ L b, q.anchorDistance w.trace L b = q'.anchorDistance w'.trace L b := by
    intro L b
    unfold Charge.anchorDistance
    rw [h5, h.twin.aperture, h.twin.before.place, h.twin.key, h.twin.size, h.twin.start]
  have e5 : ∀ a, q.run.path q.tail (helperInner e r) a = q'.run.path q'.tail (helperInner e r) a := by
    intro a
    rw [run_path _ _ (by simpa using hl), run_path _ _ (by rw [← g3]; simpa using hl), h.twin.moves]
  have e6 : (passageRecord e r P w).helper = some ⟨helperInner e r, (window e r q).map plainMove⟩ := by
    simp only [passageRecord, hh, ite_true, h.charge, Option.map_some]; rfl
  have e6' : (passageRecord e r P w').helper =
      some ⟨helperInner e r, (window e r q').map plainMove⟩ := by
    simp only [passageRecord, hh, ite_true, h.charge', Option.map_some]; rfl
  have e7 : ∀ R : PassageRecord, R = ⟨R.before,R.after,R.mainOffsets,R.seam,R.directIntervals,
      R.helper,R.helperOffsets,R.tags⟩ := fun R => rfl
  have f1 : (passageRecord e r P w).before = (passageRecord e r P w').before := e1
  have f2 : (passageRecord e r P w).after = (passageRecord e r P w').after := e2
  have f3 : (passageRecord e r P w).mainOffsets = (passageRecord e r P w').mainOffsets := by
    simp only [passageRecord, h1, h.base]
  have f4 : (passageRecord e r P w).seam = (passageRecord e r P w').seam := by
    simp only [passageRecord, e3, hL, h.aperture]
  have f5 : (passageRecord e r P w).helperOffsets = (passageRecord e r P w').helperOffsets := by
    simp only [passageRecord, hh, ite_true, h.charge, h.charge', Option.map_some, Option.getD_some,
      hL, e4, e5]
  constructor
  · have f6 : (passageRecord e r P w).helper.map primitiveBlock =
        (passageRecord e r P w').helper.map primitiveBlock := by
      rw [e6, e6']
      simp only [Option.map_some, primitiveBlock, block_moves]
      unfold window
      rw [prim_slice, prim_slice, h.twin.moves]
    unfold helperWords mainContents
    rw [f1, f2, f3, f4, f5, f6]
    rfl
  · intro hw
    have f6 : (passageRecord e r P w).helper = (passageRecord e r P w').helper := by
      rw [e6, e6', hw]
    rw [e7 (passageRecord e r P w), e7 (passageRecord e r P w'), f1, f2, f3, f4, f5, f6]
    rfl

theorem record_helper (hh : e.hasHelper = true) (hc : w.charge = some q) :
    (passageRecord e r P w).helper = some ⟨helperInner e r, (window e r q).map plainMove⟩ := by
  simp only [passageRecord, hh, ite_true, hc, Option.map_some]; rfl

/-! ### The regular set reads raw increments only -/

lemma moves_sum (l : List (S20.RetainedMove S20.DiskPayload)) (a : Fin 2) :
    movesSum l a = coordSum (l.map fun m => S08.forgetStep m.step) a := by
  unfold movesSum coordSum
  rw [List.map_map]
  rfl

theorem regular_words {R R' : PassageRecord} (h : helperWords R = helperWords R')
    (hR : RegularRecord e r P R) : RegularRecord e r P R' := by
  obtain ⟨B,A,o,s,di,H,ho,tg⟩ := R
  obtain ⟨B',A',o',s',di',H',ho',tg'⟩ := R'
  simp only [helperWords, mainContents, Prod.mk.injEq] at h
  obtain ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,hH,rfl⟩ := h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := hR
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,?_⟩
  by_cases hh : e.hasHelper = true
  · rw [ite_eq_left hh] at h12 ⊢
    obtain ⟨b,rfl,k1,k2,k3,k4⟩ := h12
    obtain ⟨b',hb',hbb⟩ := Option.map_eq_some_iff.1 hH.symm
    subst hb'
    have m1 : b'.first = b.first := congrArg Prod.fst hbb
    have m2 : b'.moves.map (fun m => S08.forgetStep m.step) =
        b.moves.map fun m => S08.forgetStep m.step := congrArg Prod.snd hbb
    have m3 : b'.moves.length = b.moves.length := by simpa using congrArg List.length m2
    have m4 : ∀ i a, movesSum (b'.moves.take i) a = movesSum (b.moves.take i) a := by
      intro i a
      rw [moves_sum, moves_sum, List.map_take, List.map_take, m2]
    refine ⟨b',rfl,m1.trans k1,m3.trans k2,k3,fun a => ?_⟩
    simp only [m3, m4]
    exact k4 a
  · rw [ite_eq_right hh] at h12 ⊢
    refine ⟨?_,h12.2⟩
    have := h12.1
    dsimp only at this ⊢
    subst this
    simpa using hH.symm

end CriticalFK.P1401
