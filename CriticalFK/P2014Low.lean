import CriticalFK.P1986Low

/-! P2014. A row: charts which agree in all but the births of the callers which are kept whole, and whose keys tend to a typical scale.
The lengths of the sides of a caller at its cuts, and their least values, minus the first length, are combinations of recorded integers. The proofs
are those of `P1986Low`, which asks for equal births. -/
noncomputable section
open Set Filter Topology
open scoped Classical NNReal BigOperators
namespace CriticalFK.P2014
open I01 P1402 P1893 P1957 P1986
open P1302 (callers childStep readsTarget)
open P1751 (requests)
open P965 (IsCut sideLen low jumpAt)
open P865 (isRing outerAt innerAt rings)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {a : S12.Address}

/-- `P1893.SameKind` without the ranks and without the births of the callers which no request reads. -/
structure Core (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (P' : ℝ) (m' : MosaicMarks) (y : PalmSample) : Prop where
  side : (H22.layout c P' m' y).map Prod.fst = (H22.layout c P m x).map Prod.fst
  birth : ∀ a, readsTarget c a → poolBirth y a = poolBirth x a
  order : ∀ a ∈ callers c, ∀ t u, IsCut c.key.requests a t → IsCut c.key.requests a u →
    (stp c P' m' y a t < stp c P' m' y a u ↔ stp c P m x a t < stp c P m x a u)
  child : ∀ b ∈ callers c, b ≠ [] → b ≠ [0] → ∀ i < (requests c).length,
    (childStep y b = designatedStep y P' (requests c) m' b.dropLast i ↔ childStep x b = designatedStep x P (requests c) m b.dropLast i)

/-- A sequence of charts which agree in this sense, with integers free of relations. -/
structure Row (c : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (s : ChartScales) : Prop where
  draft : ∀ j, Draft c (Q j) (M j) (X j)
  core : ∀ i j, Core c (Q i) (M i) (X i) (Q j) (M j) (X j)
  free : Free Q (RR c Q M X ∅) (lims c s)

/-- The side of a designated jump. -/
theorem side_kind {P' : ℝ} {m' : MosaicMarks} {y : PalmSample} (K : Core c P m x P' m' y) {i r} (hr : (requests c)[i]? = some r)
    (hj : r.isJump = true) {e e'} (he : (pcs c P m x i r).events = [e]) (he' : (pcs c P' m' y i r).events = [e']) : e.step.side = e'.step.side := by
  have h := congrArg (fun l : List (List F14.Side) => l[i]?) K.side
  have key : ∀ {P m x e}, (pcs c P m x i r).events = [e] → ((H22.layout c P m x).map Prod.fst)[i]? = some [e.step.side] := by
    intro P m x e he
    have h1 : (P1751.piecesOf c P m x)[i]? = some (pcs c P m x i r) := P1302.piece_at (x := x) (P := P) (m := m) hr
    have h2 : (pcs c P m x i r).request.isJump = true := by rw [P562.readMosaicPiece_request]; exact hj
    rw [H22.layout, List.map_map, List.getElem?_map, h1]
    simp only [Option.map_some, Function.comp_apply, h2, ite_true, he, List.map_cons, List.map_nil]
  simp only [key he, key he', Option.some.injEq, List.cons.injEq, and_true] at h
  exact h.symm

variable {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {s : ChartScales} {E : Set BirthMark}

namespace Row
variable (H : Row c Q M X s)
include H

theorem lt_iff (ha : a ∈ callers c) {t u} (ht : IsCut c.key.requests a t) (hu : IsCut c.key.requests a u) (i j : ℕ) :
    stp c (Q i) (M i) (X i) a t < stp c (Q i) (M i) (X i) a u ↔ stp c (Q j) (M j) (X j) a t < stp c (Q j) (M j) (X j) a u :=
  (H.core j i).order a ha t u ht hu
theorem le_iff (ha : a ∈ callers c) {t u} (ht : IsCut c.key.requests a t) (hu : IsCut c.key.requests a u) (i j : ℕ) :
    stp c (Q i) (M i) (X i) a t ≤ stp c (Q i) (M i) (X i) a u ↔ stp c (Q j) (M j) (X j) a t ≤ stp c (Q j) (M j) (X j) a u := by
  rw [← not_lt, ← not_lt, H.lt_iff ha hu ht i j]
theorem eq_iff (ha : a ∈ callers c) {t u} (ht : IsCut c.key.requests a t) (hu : IsCut c.key.requests a u) (i j : ℕ) :
    stp c (Q i) (M i) (X i) a t = stp c (Q i) (M i) (X i) a u ↔ stp c (Q j) (M j) (X j) a t = stp c (Q j) (M j) (X j) a u := by
  rw [le_antisymm_iff, le_antisymm_iff, H.le_iff ha ht hu i j, H.le_iff ha hu ht i j]

theorem jump_mem {i : ℕ} {r : MosaicRequest} (hr : (requests c)[i]? = some r) (hj : r.isJump = true) : r.address ∈ callers c := by
  obtain ⟨-, -, -, -, -, h⟩ := (st' (H.draft 0)).jump_data hr hj; exact h

theorem ringSet_eq {i : ℕ} {r : MosaicRequest} (hr : (requests c)[i]? = some r) (hj : r.isJump = true) (j j' : ℕ) :
    ringSet c (Q j) (M j) (X j) r.address i = ringSet c (Q j') (M j') (X j') r.address i := by
  refine Finset.filter_congr fun i' hi' => ?_
  obtain ⟨r', h1, h2, h3⟩ := P865.mem_rings.1 hi'
  rw [first_stp (H.draft j) hr hj, first_stp (H.draft j') hr hj, first_stp (H.draft j) h1 (jump_of_ring h2), first_stp (H.draft j') h1 (jump_of_ring h2), h3]
  exact H.eq_iff (H.jump_mem hr hj) (.before h1 h3 (jump_of_ring h2)) (.before hr rfl hj) j j'

end Row

/-- The length of a ring of the caller a. -/
theorem ring_cb (H : Row c Q M X s) {i r} (hr : (requests c)[i]? = some r) (hu : isRing r = true) (ha : r.address = a)
    {N : ℕ → ℕ} (hN : ∀ᶠ j in atTop, ∃ z e σ runs, jumpAt (X j) (Q j) c.key.requests (M j) a i z e ∧ e.step = .face σ runs ∧ N j = runs.length) :
    Cb c Q M X ∅ E fun j => (N j : ℤ) := by
  subst ha
  have hj := jump_of_ring hu
  refine (Comb.sum (ringSet c (Q 0) (M 0) (X 0) r.address i) (f := fun i' j => outerAt (X j) (Q j) (M j) (requests c) i') fun i' hi' => ?_).congr
    (hN.mono fun j ⟨z, e, σ, runs, h1, h2, h3⟩ => ?_)
  · obtain ⟨r', h1, h2, h3, -⟩ := ringSet_mem hi'
    exact cb_outer h1 (P865.chunk_of_ring h2) (notMem_empty _)
  · rw [h3, H.ringSet_eq hr hj 0 j, (ring_two (H.draft j) hr hj hu h1 h2).1]

/-- **One move** changes the lengths by a combination. -/
theorem move_cb (H : Row c Q M X s) {i t u} (hm : Move c a i t u) (σ : F14.Side) :
    Cb c Q M X ∅ E fun j => (sideLen (X j) a (stp c (Q j) (M j) (X j) a u) σ : ℤ) - sideLen (X j) a (stp c (Q j) (M j) (X j) a t) σ := by
  cases hm with
  | sweep hi =>
    have e1 : ∀ j, mosaicFirstValue (X j) (Q j) c.key.requests (M j) (if σ = .left then .sweepLeft (sweepRank (requests c) i) else .sweepRight (sweepRank (requests c) i)) =
        (sideLen (X j) a (stp c (Q j) (M j) (X j) a u) σ : ℤ) - sideLen (X j) a (stp c (Q j) (M j) (X j) a t) σ := fun j => by
      have h1 : ∀ l, (sideLen (X j) a l σ : ℤ) = (((mosaicState (X j) a l).map fun z => z.frame.lengths).getD (⟨0, 0⟩ : S08.SideLengths)).get σ := fun l => by
        unfold sideLen
        cases mosaicState (X j) a l <;> cases σ <;> rfl
      rw [h1, h1]
      cases σ <;> simp only [reduceCtorEq, ite_true, ite_false, mosaicFirstValue, P865.sweep_value hi rfl] <;> rfl
    refine (cb_first (P881.key_mem hi ?_ ?_) ?_ ?_).congr (.of_forall fun j => (e1 j).symm)
    · cases σ <;> simp [requestCoordinates]
    · cases σ <;> simp
    · cases σ <;> simp
    · cases σ <;> simp
  | @jump r hr ha hj =>
    subst ha
    have hs := fun j => jump_see (H.draft j) hr hj
    choose z e h1 h2 h3 using hs
    have hst : ∀ j, (sideLen (X j) r.address (stp c (Q j) (M j) (X j) r.address (.afterJump i)) σ : ℤ) -
        sideLen (X j) r.address (stp c (Q j) (M j) (X j) r.address (.beforeJump i)) σ = if (e j).step.side = σ then (e j).step.increment else 0 := fun j => by
      obtain ⟨g1, g2, -⟩ := jump_stp (H.draft j) hr hj
      rw [g2, ← g1, side_step (h1 j).2]; ring
    have hside : ∀ j, (e j).step.side = (e 0).step.side := fun j => side_kind (H.core j 0) hr hj (h2 j) (h2 0)
    by_cases hσ : (e 0).step.side = σ
    swap
    · exact (Comb.const _ _ 0).congr (.of_forall fun j => by rw [hst, hside, ite_eq_right hσ])
    have hinc : Cb c Q M X ∅ E fun j => (e j).step.increment := by
      cases hu : P1923.isUp r with
      | false =>
        obtain ⟨n, ε, rfl⟩ := not_up hj hu
        refine ((cb_bridge (i := i) hr).neg.subc 2).congr (.of_forall fun j => ?_)
        have h4 := h3 j
        simp only [hu, Bool.false_eq_true, ite_false] at h4
        obtain ⟨τ, k, h4⟩ := h4
        rw [P865.cutAt_eq hr (h2 j) h4, h4]; simp only [F14.Step.increment]
      | true =>
        have h4 : ∀ j, ∃ τ runs, (e j).step = .face τ runs := fun j => by simpa only [hu, ite_true] using h3 j
        choose τ runs h4 using h4
        refine ((ring_cb H hr (ring_up hj hu) rfl (N := fun j => (runs j).length)
          (.of_forall fun j => ⟨z j, e j, τ j, runs j, h1 j, h4 j, rfl⟩)).subc 2).congr (.of_forall fun j => ?_)
        rw [h4 j]; simp only [F14.Step.increment]
    exact hinc.congr (.of_forall fun j => by rw [hst, hside, ite_eq_left hσ])

/-- **The lengths of the sides at a cut.** -/
theorem side_cb (H : Row c Q M X s) (ha : a ∈ callers c) (σ : F14.Side) : ∀ (n : ℕ) (t : MosaicTime), IsCut c.key.requests a t →
    stp c (Q 0) (M 0) (X 0) a t = n → Cb c Q M X ∅ E fun j => (sideLen (X j) a (stp c (Q j) (M j) (X j) a t) σ : ℤ) - sideLen (X j) a 0 σ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t ht hn
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · refine (Comb.const _ _ 0).congr (.of_forall fun j => ?_)
      have : stp c (Q j) (M j) (X j) a t = 0 := (H.eq_iff ha ht .start 0 j).1 (hn.trans h0)
      rw [this]; ring
    · obtain ⟨i, l, u, hm, hu⟩ := cut_prev (H.draft 0) ht (by omega)
      have h1 := (move_lt (H.draft 0) hm).1
      have h2 := ih _ (by omega) l hm.cuts.1 rfl
      refine ((move_cb H hm σ).add h2).congr (.of_forall fun j => ?_)
      rw [(H.eq_iff ha hm.cuts.2 ht 0 j).1 hu]; ring

theorem min_cb (H : Row c Q M X s) {y y' z : ℕ → ℤ} (h : Cb c Q M X ∅ E fun j => y j - z j) (h' : Cb c Q M X ∅ E fun j => y' j - z j) :
    Cb c Q M X ∅ E fun j => min (y j) (y' j) - z j := (h.min (H.free) h').congr (.of_forall fun j => (min_sub_sub_right _ _ _).symm)

/-- **The least lengths of the sides between two cuts.** -/
theorem low_cb (H : Row c Q M X s) (ha : a ∈ callers c) (σ : F14.Side) {t} (ht : IsCut c.key.requests a t) :
    ∀ (n : ℕ) (u : MosaicTime), IsCut c.key.requests a u → stp c (Q 0) (M 0) (X 0) a t ≤ stp c (Q 0) (M 0) (X 0) a u →
    stp c (Q 0) (M 0) (X 0) a u = n → Cb c Q M X ∅ E fun j =>
      (low (X j) a (stp c (Q j) (M j) (X j) a t) (stp c (Q j) (M j) (X j) a u) σ : ℤ) - sideLen (X j) a 0 σ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hu htu hn
    rcases htu.eq_or_lt with h0 | h0
    · refine (side_cb H ha σ _ t ht rfl).congr (.of_forall fun j => ?_)
      rw [← (H.eq_iff ha ht hu 0 j).1 h0, P965.low_self]
    · obtain ⟨i, l, u', hm, hu'⟩ := cut_prev (H.draft 0) hu (by omega)
      have h1 := (move_lt (H.draft 0) hm).1
      have h2 : stp c (Q 0) (M 0) (X 0) a t ≤ stp c (Q 0) (M 0) (X 0) a l := (cut_out (H.draft 0) hm ht).resolve_right (by omega)
      have h3 := ih _ (by omega) l hm.cuts.1 h2 rfl
      have h4 : Cb c Q M X ∅ E fun j => (low (X j) a (stp c (Q j) (M j) (X j) a l) (stp c (Q j) (M j) (X j) a u') σ : ℤ) - sideLen (X j) a 0 σ := by
        have g1 := side_cb (E := E) H ha σ _ l hm.cuts.1 rfl
        have g2 := side_cb (E := E) H ha σ _ u' hm.cuts.2 rfl
        cases hm with
        | sweep hi => exact (g1.add (cb_low hi (ix σ))).congr (.of_forall fun j => by rw [low_sweep (H.draft j) hi]; ring)
        | jump hr ha' hj =>
          subst ha'
          exact (min_cb H g1 g2).congr (.of_forall fun j => by rw [low_jump (H.draft j) hr hj, Nat.cast_min])
      refine (min_cb H h3 h4).congr (.of_forall fun j => ?_)
      rw [← (H.eq_iff ha hm.cuts.2 hu 0 j).1 hu', low_split ((H.le_iff ha ht hm.cuts.1 0 j).1 h2) (move_lt (H.draft j) hm).1.le, Nat.cast_min]

end CriticalFK.P2014
