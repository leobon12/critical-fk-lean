import CriticalFK.P1986
import CriticalFK.P1988Places

/-! P2089. Lengths of the sides before a bridge do not contain the size of this bridge: the combinations of `P1986Low` with a set S of excluded
bridges (request numbers). All slices are counted from outside. -/
noncomputable section
open Set Filter Topology
open scoped Classical NNReal BigOperators
namespace CriticalFK.P2089
open I01 P1402 P1893 P1957 P1986
open P1302 (callers childStep readsTarget)
open P1751 (requests)
open P965 (IsCut sideLen low jumpAt rimLen)
open P865 (isRing outerAt)

variable {c : FiniteChartCode} {a : S12.Address} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {s : ChartScales} {S S' : Set ℕ}

/-- The coordinates of the bridges in S. -/
def Zx (c : FiniteChartCode) (S : Set ℕ) : Set (Ix c) := {i | ∃ q, i = .inl q ∧ ∃ k ∈ S, c.key.schema.first[q] = .bridge k}

/-- One combination of the integers of the keys without the bridges in S. -/
abbrev Cz (c : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (S : Set ℕ) (y : ℕ → ℤ) : Prop :=
  Comb (RR c Q M X ∅) (Zx c S) y

theorem Cz.mono {y : ℕ → ℤ} (h : Cz c Q M X S y) (hS : S' ⊆ S) : Cz c Q M X S' y :=
  Comb.mono h fun _ ⟨q, h1, k, h2, h3⟩ => ⟨q, h1, k, hS h2, h3⟩

theorem corr_none {P : ℝ} {m : MosaicMarks} {x : PalmSample} (K : S12.CoordinateKey) : corr c P m x ∅ K = 0 := by
  cases K <;> simp [corr]

theorem cz_first {K : S12.CoordinateKey} (hK : K ∈ c.key.schema.first) (hf : ∀ b n, K ≠ .freshMark b n) (hS : ∀ k ∈ S, K ≠ .bridge k) :
    Cz c Q M X S fun j => mosaicFirstValue (X j) (Q j) c.key.requests (M j) K := by
  obtain ⟨q, hq⟩ := P1960.keyForm_one hK
  refine (Comb.base (i := (.inl q : Ix c)) ?_).congr (.of_forall fun j => ?_)
  · rintro ⟨q', h1, k, h2, h3⟩
    cases h1
    rw [hq] at h3; exact hS _ h2 h3
  · simp only [RR, rawOf, hq, corr_none, add_zero, chartCoordinates]

theorem cz_low {i a t u} (hi : (requests c)[i]? = some (.sweep a t u)) (α : Fin 2) :
    Cz c Q M X S fun j => wl (keyWord c (keyOf c (Q j) (M j) (X j)) (sweepRank (requests c) i)) α := by
  have hlt : sweepRank (requests c) i < c.key.schema.sweeps :=
    (List.getElem?_eq_some_iff.mp (P865.filter_get MosaicRequest.isSweep _ hi rfl)).1
  exact Comb.base (R := RR c Q M X ∅) (i := (.inr (⟨_, hlt⟩, α) : Ix c)) fun ⟨_, h, _⟩ => by cases h

theorem cz_outer {i r} (hi : (requests c)[i]? = some r) (hr : r.isChunk = true) :
    Cz c Q M X S fun j => outerAt (X j) (Q j) (M j) (requests c) i := by
  refine (cz_first (P1960.outer_mem' hi hr) (by simp) (by simp)).congr (.of_forall fun j => ?_)
  simp [mosaicFirstValue, P865.outer_value hi hr, P865.outerAt, P865.pieceAt, hi]

theorem cz_bridge {i n ε} (hi : (requests c)[i]? = some (.bridge n ε)) (hS : i ∉ S) :
    Cz c Q M X S fun j => P865.cutAt (X j) (Q j) (M j) c.key.requests i :=
  cz_first (P1960.bridge_mem hi) (by simp) fun k hk h => hS (by injection h with h; rwa [h])

/-- The size of a bridge is a coordinate. -/
theorem bridge_ix {i n ε} (hi : (requests c)[i]? = some (.bridge n ε)) (hS : i ∈ S) : ∃ q ∈ Zx c S, ∀ j,
    RR c Q M X ∅ q j = P865.cutAt (X j) (Q j) (M j) c.key.requests i := by
  obtain ⟨q, hq⟩ := P1960.keyForm_one (P1960.bridge_mem hi)
  exact ⟨.inl q, ⟨q, rfl, i, hS, hq⟩, fun j => by simp only [RR, rawOf, hq, corr_none, add_zero, chartCoordinates, P865.cutAt]⟩

/-- **One move**, if it is no bridge in S. -/
theorem move_cz (H : Run c Q M X s) {i t u} (hm : Move c a i t u) (hS : ∀ r, (requests c)[i]? = some r → r.isJump = true → i ∉ S) (σ : F14.Side) :
    Cz c Q M X S fun j => (sideLen (X j) a (stp c (Q j) (M j) (X j) a u) σ : ℤ) - sideLen (X j) a (stp c (Q j) (M j) (X j) a t) σ := by
  cases hm with
  | sweep hi =>
    have e1 : ∀ j, mosaicFirstValue (X j) (Q j) c.key.requests (M j) (if σ = .left then .sweepLeft (sweepRank (requests c) i) else .sweepRight (sweepRank (requests c) i)) =
        (sideLen (X j) a (stp c (Q j) (M j) (X j) a u) σ : ℤ) - sideLen (X j) a (stp c (Q j) (M j) (X j) a t) σ := fun j => by
      have h1 : ∀ l, (sideLen (X j) a l σ : ℤ) = (((mosaicState (X j) a l).map fun z => z.frame.lengths).getD (⟨0, 0⟩ : S08.SideLengths)).get σ := fun l => by
        unfold sideLen
        cases mosaicState (X j) a l <;> cases σ <;> rfl
      rw [h1, h1]
      cases σ <;> simp only [reduceCtorEq, ite_true, ite_false, mosaicFirstValue, P865.sweep_value hi rfl] <;> rfl
    refine (cz_first (P881.key_mem hi ?_ ?_) ?_ ?_).congr (.of_forall fun j => (e1 j).symm)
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
    have hinc : Cz c Q M X S fun j => (e j).step.increment := by
      cases hu : P1923.isUp r with
      | false =>
        obtain ⟨n, ε, rfl⟩ := not_up hj hu
        refine ((cz_bridge (i := i) hr (hS _ hr hj)).neg.subc 2).congr (.of_forall fun j => ?_)
        have h4 := h3 j
        simp only [hu, Bool.false_eq_true, ite_false] at h4
        obtain ⟨τ, k, h4⟩ := h4
        rw [P865.cutAt_eq hr (h2 j) h4, h4]; simp only [F14.Step.increment]
      | true =>
        have h4 : ∀ j, ∃ τ runs, (e j).step = .face τ runs := fun j => by simpa only [hu, ite_true] using h3 j
        choose τ runs h4 using h4
        refine ((Comb.sum (ringSet c (Q 0) (M 0) (X 0) r.address i) (f := fun i' j => outerAt (X j) (Q j) (M j) (requests c) i') fun i' hi' => ?_).subc 2).congr
          (.of_forall fun j => ?_)
        · obtain ⟨r', g1, g2, -⟩ := ringSet_mem hi'
          exact cz_outer g1 (P865.chunk_of_ring g2)
        · rw [H.ringSet_eq hr hj 0 j, (ring_two (H.draft j) hr hj (ring_up hj hu) (h1 j) (h4 j)).1, h4 j]; simp only [F14.Step.increment]
    exact hinc.congr (.of_forall fun j => by rw [hst, hside, ite_eq_left hσ])

/-- No bridge in S before the step n of the caller a. -/
def Clear (c : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (S : Set ℕ) (a : S12.Address) (n : ℕ) : Prop :=
  ∀ i r, (requests c)[i]? = some r → r.address = a → r.isJump = true → stp c (Q 0) (M 0) (X 0) a (.beforeJump i) < n → i ∉ S

theorem clear_move (H : Run c Q M X s) {n i l u} (hC : Clear c Q M X S a n) (hm : Move c a i l u) (h : stp c (Q 0) (M 0) (X 0) a u ≤ n) :
    ∀ r, (requests c)[i]? = some r → r.isJump = true → i ∉ S := by
  intro r hr hj
  have h1 := (move_lt (H.draft 0) hm).1
  cases hm with
  | sweep hi => cases hr.symm.trans hi; simp [MosaicRequest.isJump] at hj
  | jump hr' ha hj' => exact hC i _ hr' ha hj' (h1.trans_le h)

/-- **The lengths of the sides at a cut.** -/
theorem side_cz (H : Run c Q M X s) (ha : a ∈ callers c) (σ : F14.Side) : ∀ (n : ℕ) (t : MosaicTime), IsCut c.key.requests a t →
    stp c (Q 0) (M 0) (X 0) a t = n → Clear c Q M X S a n →
    Cz c Q M X S fun j => (sideLen (X j) a (stp c (Q j) (M j) (X j) a t) σ : ℤ) - sideLen (X j) a 0 σ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t ht hn hC
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · refine (Comb.const _ _ 0).congr (.of_forall fun j => ?_)
      have : stp c (Q j) (M j) (X j) a t = 0 := (H.eq_iff ha ht .start 0 j).1 (hn.trans h0)
      rw [this]; ring
    · obtain ⟨i, l, u, hm, hu⟩ := cut_prev (H.draft 0) ht (by omega)
      have h1 := (move_lt (H.draft 0) hm).1
      have h2 := ih _ (by omega) l hm.cuts.1 rfl fun i r h3 h4 h5 h6 => hC i r h3 h4 h5 (by omega)
      refine ((move_cz H hm (clear_move H hC hm (by omega)) σ).add h2).congr (.of_forall fun j => ?_)
      rw [(H.eq_iff ha hm.cuts.2 ht 0 j).1 hu]; ring

theorem min_cz (H : Run c Q M X s) {y y' z : ℕ → ℤ} (h : Cz c Q M X S fun j => y j - z j) (h' : Cz c Q M X S fun j => y' j - z j) :
    Cz c Q M X S fun j => min (y j) (y' j) - z j := (h.min (H.free ∅) h').congr (.of_forall fun j => (min_sub_sub_right _ _ _).symm)

/-- **The least lengths of the sides since the start.** -/
theorem low_cz (H : Run c Q M X s) (ha : a ∈ callers c) (σ : F14.Side) :
    ∀ (n : ℕ) (u : MosaicTime), IsCut c.key.requests a u → stp c (Q 0) (M 0) (X 0) a u = n → Clear c Q M X S a n → Cz c Q M X S fun j =>
      (low (X j) a 0 (stp c (Q j) (M j) (X j) a u) σ : ℤ) - sideLen (X j) a 0 σ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hu hn hC
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · refine (Comb.const _ _ 0).congr (.of_forall fun j => ?_)
      have : stp c (Q j) (M j) (X j) a u = 0 := (H.eq_iff ha hu .start 0 j).1 (hn.trans h0)
      rw [this, P965.low_self]; ring
    · obtain ⟨i, l, u', hm, hu'⟩ := cut_prev (H.draft 0) hu (by omega)
      have h1 := (move_lt (H.draft 0) hm).1
      have hl : Clear c Q M X S a (stp c (Q 0) (M 0) (X 0) a l) := fun i r h3 h4 h5 h6 => hC i r h3 h4 h5 (by omega)
      have h3 := ih _ (by omega) l hm.cuts.1 rfl hl
      have h4 : Cz c Q M X S fun j => (low (X j) a (stp c (Q j) (M j) (X j) a l) (stp c (Q j) (M j) (X j) a u') σ : ℤ) - sideLen (X j) a 0 σ := by
        have g1 := side_cz H ha σ _ l hm.cuts.1 rfl hl
        have g2 := side_cz H ha σ _ u' hm.cuts.2 rfl (by rw [hu', hn]; exact hC)
        cases hm with
        | sweep hi => exact (g1.add (cz_low hi (ix σ))).congr (.of_forall fun j => by rw [low_sweep (H.draft j) hi]; ring)
        | jump hr ha' hj =>
          subst ha'
          exact (min_cz H g1 g2).congr (.of_forall fun j => by rw [low_jump (H.draft j) hr hj, Nat.cast_min])
      refine (min_cz H h3 h4).congr (.of_forall fun j => ?_)
      rw [← (H.eq_iff ha hm.cuts.2 hu 0 j).1 hu', low_split (Nat.zero_le _) (move_lt (H.draft j) hm).1.le, Nat.cast_min]

end CriticalFK.P2089
