import CriticalFK.P1986Kin

/-! P1986. Along the cuts of one caller the lengths of the sides and their least values are the first length and a combination of
recorded integers without marks. -/
noncomputable section
open Set Filter Topology
open scoped Classical NNReal BigOperators
namespace CriticalFK.P1986
open I01 P1402 P1893 P1957
open P1302 (callers childStep readsTarget)
open P1751 (requests)
open P965 (IsCut sideLen low jumpAt)
open P865 (isRing outerAt innerAt)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {a : S12.Address}

theorem low_split {l k r : ℕ} (h1 : l ≤ k) (h2 : k ≤ r) (σ : F14.Side) : low x a l r σ = min (low x a l k σ) (low x a k r σ) := by
  induction r, h2 using Nat.le_induction with
  | base => rw [P965.low_self, min_eq_left]; exact P1649.low_le h1 le_rfl σ
  | succ r hr ih => rw [P965.low_succ (h1.trans hr), P965.low_succ hr, ih, min_assoc]

theorem low_sweep (h : Draft c P m x) {i t u} (hi : (requests c)[i]? = some (.sweep a t u)) (σ : F14.Side) :
    (low x a (stp c P m x a t) (stp c P m x a u) σ : ℤ) = sideLen x a (stp c P m x a t) σ +
      wl (keyWord c (keyOf c P m x) (sweepRank (requests c) i)) (ix σ) := by
  obtain ⟨h1, h2⟩ := sweep_lengths h hi
  have h3 := (move_lt h (Move.sweep hi)).1
  refine le_antisymm ?_ ?_
  · obtain ⟨k, h4, h5⟩ := wl_ex (keyWord c (keyOf c P m x) (sweepRank (requests c) i)) (ix σ)
    rw [h1] at h4
    rw [h5, ← h2 k h4 σ]
    exact_mod_cast P1649.low_le (by omega) (by omega) σ
  · obtain ⟨k, h4, h5, h6⟩ : ∃ k, stp c P m x a t ≤ k ∧ k ≤ stp c P m x a u ∧ low x a (stp c P m x a t) (stp c P m x a u) σ = sideLen x a k σ :=
      Nat.sInf_mem (s := {k | ∃ i, stp c P m x a t ≤ i ∧ i ≤ stp c P m x a u ∧ k = sideLen x a i σ}) ⟨_, _, le_rfl, h3.le, rfl⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h4
    rw [h6, h2 d (by omega) σ]
    linarith [wl_le (keyWord c (keyOf c P m x) (sweepRank (requests c) i)) (ix σ) (k := d) (by omega)]

theorem low_jump (h : Draft c P m x) {i r} (hr : (requests c)[i]? = some r) (hj : r.isJump = true) (σ : F14.Side) :
    low x r.address (stp c P m x r.address (.beforeJump i)) (stp c P m x r.address (.afterJump i)) σ =
      min (sideLen x r.address (stp c P m x r.address (.beforeJump i)) σ) (sideLen x r.address (stp c P m x r.address (.afterJump i)) σ) := by
  obtain ⟨h1, h2, -⟩ := jump_stp h hr hj
  rw [h2, h1, P965.low_succ le_rfl, P965.low_self]

/-- The side of a designated jump. -/
theorem side_kind {P' : ℝ} {m' : MosaicMarks} {y : PalmSample} (K : SameKind c P m x P' m' y) {i r} (hr : (requests c)[i]? = some r)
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

variable {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {s : ChartScales} {A : Set ℕ} {E : Set BirthMark}

theorem cb_bridge {i n ε} (hi : (requests c)[i]? = some (.bridge n ε)) :
    Cb c Q M X A E fun j => P865.cutAt (X j) (Q j) (M j) c.key.requests i := cb_first (P1960.bridge_mem hi) (by simp) (by simp)

/-- The slices which are cut out of a are counted from outside. -/
def Outside (c : FiniteChartCode) (a : S12.Address) (A : Set ℕ) : Prop :=
  ∀ i r, (requests c)[i]? = some r → isRing r = true → r.address = a → chunkRank (requests c) i ∉ A

/-- The length of a ring of the caller a. -/
theorem ring_cb (H : Run c Q M X s) (hA : Outside c a A) {i r} (hr : (requests c)[i]? = some r) (hu : isRing r = true) (ha : r.address = a)
    {N : ℕ → ℕ} (hN : ∀ᶠ j in atTop, ∃ z e σ runs, jumpAt (X j) (Q j) c.key.requests (M j) a i z e ∧ e.step = .face σ runs ∧ N j = runs.length) :
    Cb c Q M X A E fun j => (N j : ℤ) := by
  subst ha
  have hj := jump_of_ring hu
  refine (Comb.sum (ringSet c (Q 0) (M 0) (X 0) r.address i) (f := fun i' j => outerAt (X j) (Q j) (M j) (requests c) i') fun i' hi' => ?_).congr
    (hN.mono fun j ⟨z, e, σ, runs, h1, h2, h3⟩ => ?_)
  · obtain ⟨r', h1, h2, h3, -⟩ := ringSet_mem hi'
    exact cb_outer h1 (P865.chunk_of_ring h2) (hA _ _ h1 h2 h3)
  · rw [h3, H.ringSet_eq hr hj 0 j, (ring_two (H.draft j) hr hj hu h1 h2).1]

/-- **One move** changes the lengths by a combination. -/
theorem move_cb (H : Run c Q M X s) (hA : Outside c a A) {i t u} (hm : Move c a i t u) (σ : F14.Side) :
    Cb c Q M X A E fun j => (sideLen (X j) a (stp c (Q j) (M j) (X j) a u) σ : ℤ) - sideLen (X j) a (stp c (Q j) (M j) (X j) a t) σ := by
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
    have hside : ∀ j, (e j).step.side = (e 0).step.side := fun j => side_kind (H.kind j 0) hr hj (h2 j) (h2 0)
    by_cases hσ : (e 0).step.side = σ
    swap
    · exact (Comb.const _ _ 0).congr (.of_forall fun j => by rw [hst, hside, ite_eq_right hσ])
    have hinc : Cb c Q M X A E fun j => (e j).step.increment := by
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
        refine ((ring_cb H hA hr (ring_up hj hu) rfl (N := fun j => (runs j).length)
          (.of_forall fun j => ⟨z j, e j, τ j, runs j, h1 j, h4 j, rfl⟩)).subc 2).congr (.of_forall fun j => ?_)
        rw [h4 j]; simp only [F14.Step.increment]
    exact hinc.congr (.of_forall fun j => by rw [hst, hside, ite_eq_left hσ])

/-- **The lengths of the sides at a cut.** -/
theorem side_cb (H : Run c Q M X s) (ha : a ∈ callers c) (hA : Outside c a A) (σ : F14.Side) : ∀ (n : ℕ) (t : MosaicTime), IsCut c.key.requests a t →
    stp c (Q 0) (M 0) (X 0) a t = n → Cb c Q M X A E fun j => (sideLen (X j) a (stp c (Q j) (M j) (X j) a t) σ : ℤ) - sideLen (X j) a 0 σ := by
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
      refine ((move_cb H hA hm σ).add h2).congr (.of_forall fun j => ?_)
      rw [(H.eq_iff ha hm.cuts.2 ht 0 j).1 hu]; ring

theorem min_cb (H : Run c Q M X s) {y y' z : ℕ → ℤ} (h : Cb c Q M X A E fun j => y j - z j) (h' : Cb c Q M X A E fun j => y' j - z j) :
    Cb c Q M X A E fun j => min (y j) (y' j) - z j := (h.min (H.free A) h').congr (.of_forall fun j => (min_sub_sub_right _ _ _).symm)

/-- **The least lengths of the sides between two cuts.** -/
theorem low_cb (H : Run c Q M X s) (ha : a ∈ callers c) (hA : Outside c a A) (σ : F14.Side) {t} (ht : IsCut c.key.requests a t) :
    ∀ (n : ℕ) (u : MosaicTime), IsCut c.key.requests a u → stp c (Q 0) (M 0) (X 0) a t ≤ stp c (Q 0) (M 0) (X 0) a u →
    stp c (Q 0) (M 0) (X 0) a u = n → Cb c Q M X A E fun j =>
      (low (X j) a (stp c (Q j) (M j) (X j) a t) (stp c (Q j) (M j) (X j) a u) σ : ℤ) - sideLen (X j) a 0 σ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hu htu hn
    rcases htu.eq_or_lt with h0 | h0
    · refine (side_cb H ha hA σ _ t ht rfl).congr (.of_forall fun j => ?_)
      rw [← (H.eq_iff ha ht hu 0 j).1 h0, P965.low_self]
    · obtain ⟨i, l, u', hm, hu'⟩ := cut_prev (H.draft 0) hu (by omega)
      have h1 := (move_lt (H.draft 0) hm).1
      have h2 : stp c (Q 0) (M 0) (X 0) a t ≤ stp c (Q 0) (M 0) (X 0) a l := (cut_out (H.draft 0) hm ht).resolve_right (by omega)
      have h3 := ih _ (by omega) l hm.cuts.1 h2 rfl
      have h4 : Cb c Q M X A E fun j => (low (X j) a (stp c (Q j) (M j) (X j) a l) (stp c (Q j) (M j) (X j) a u') σ : ℤ) - sideLen (X j) a 0 σ := by
        have g1 := side_cb (E := E) H ha hA σ _ l hm.cuts.1 rfl
        have g2 := side_cb (E := E) H ha hA σ _ u' hm.cuts.2 rfl
        cases hm with
        | sweep hi => exact (g1.add (cb_low hi (ix σ))).congr (.of_forall fun j => by rw [low_sweep (H.draft j) hi]; ring)
        | jump hr ha' hj =>
          subst ha'
          exact (min_cb H g1 g2).congr (.of_forall fun j => by rw [low_jump (H.draft j) hr hj, Nat.cast_min])
      refine (min_cb H h3 h4).congr (.of_forall fun j => ?_)
      rw [← (H.eq_iff ha hm.cuts.2 hu 0 j).1 hu', low_split ((H.le_iff ha ht hm.cuts.1 0 j).1 h2) (move_lt (H.draft j) hm).1.le, Nat.cast_min]

end CriticalFK.P1986
