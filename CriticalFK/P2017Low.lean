import CriticalFK.P2017Ports

/-! P2017: side lengths and side minima of a caller do not use the size of a bridge which is no move up to the cut. The proofs are those of
`P1986Atoms` and `P1986Low`; the coordinate which is left out is the size of the bridge number i₀ in place of marks. -/
noncomputable section
open Set Filter Topology
open scoped Classical NNReal BigOperators
namespace CriticalFK.P2017
open I01 P1402 P1893 P1957 P1986
open P1302 (callers childStep readsTarget)
open P1751 (requests)
open P965 (IsCut sideLen low jumpAt)
open P865 (isRing outerAt innerAt)

variable {c : FiniteChartCode} {a : S12.Address} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {s : ChartScales} {A : Set ℕ} {i₀ : ℕ}

/-- The coordinate of the size of the bridge number i₀. -/
def Fb (c : FiniteChartCode) (i₀ : ℕ) : Set (Ix c) := {i | ∃ q, i = .inl q ∧ c.key.schema.first[q] = .bridge i₀}

/-- One combination without the size of the bridge number i₀. -/
abbrev Cf (c : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (A : Set ℕ) (i₀ : ℕ) (y : ℕ → ℤ) : Prop :=
  Comb (RR c Q M X A) (Fb c i₀) y

/-- The request number i₀ is no move of the clock a up to the step N. -/
def Spare (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (a : S12.Address) (N i₀ : ℕ) : Prop :=
  ∀ i t u, Move c a i t u → stp c P m x a u ≤ N → i ≠ i₀

theorem cf_first {K : S12.CoordinateKey} (hK : K ∈ c.key.schema.first) (hf : ∀ b n, K ≠ .freshMark b n) (hA : ∀ k ∈ A, K ≠ .outer k) (h0 : K ≠ .bridge i₀) :
    Cf c Q M X A i₀ fun j => mosaicFirstValue (X j) (Q j) c.key.requests (M j) K := by
  obtain ⟨q, hq⟩ := P1960.keyForm_one hK
  refine (Comb.base (i := (.inl q : Ix c)) ?_).congr (.of_forall fun j => ?_)
  · rintro ⟨q', h1, h2⟩
    cases h1
    rw [hq] at h2; exact h0 h2
  · have h1 : corr c (Q j) (M j) (X j) A K = 0 := by
      cases K with
      | outer k => exact ite_eq_right fun h => hA k h rfl
      | _ => rfl
    simp only [RR, rawOf, hq, h1, add_zero, chartCoordinates]

theorem cf_low {i a t u} (hi : (requests c)[i]? = some (.sweep a t u)) (α : Fin 2) :
    Cf c Q M X A i₀ fun j => wl (keyWord c (keyOf c (Q j) (M j) (X j)) (sweepRank (requests c) i)) α := by
  have hlt : sweepRank (requests c) i < c.key.schema.sweeps :=
    (List.getElem?_eq_some_iff.mp (P865.filter_get MosaicRequest.isSweep _ hi rfl)).1
  exact Comb.base (R := RR c Q M X A) (i := (.inr (⟨_, hlt⟩, α) : Ix c)) fun ⟨_, h, _⟩ => by cases h

theorem cf_outer {i r} (hi : (requests c)[i]? = some r) (hr : r.isChunk = true) (hA : chunkRank (requests c) i ∉ A) :
    Cf c Q M X A i₀ fun j => P865.outerAt (X j) (Q j) (M j) (requests c) i := by
  refine (cf_first (P1960.outer_mem' hi hr) (by simp) (fun k hk h => ?_) (by simp)).congr (.of_forall fun j => ?_)
  · injection h with h; exact hA (h ▸ hk)
  · simp [mosaicFirstValue, P865.outer_value hi hr, P865.outerAt, P865.pieceAt, hi]

theorem cf_bridge {i n ε} (hi : (requests c)[i]? = some (.bridge n ε)) (h0 : i ≠ i₀) :
    Cf c Q M X A i₀ fun j => P865.cutAt (X j) (Q j) (M j) c.key.requests i := cf_first (P1960.bridge_mem hi) (by simp) (by simp) (by simpa using h0)

/-- The length of a ring of the caller a. -/
theorem ring_cb' (H : Run c Q M X s) (hA : Outside c a A) {i r} (hr : (requests c)[i]? = some r) (hu : isRing r = true) (ha : r.address = a)
    {N : ℕ → ℕ} (hN : ∀ᶠ j in atTop, ∃ z e σ runs, jumpAt (X j) (Q j) c.key.requests (M j) a i z e ∧ e.step = .face σ runs ∧ N j = runs.length) :
    Cf c Q M X A i₀ fun j => (N j : ℤ) := by
  subst ha
  have hj := jump_of_ring hu
  refine (Comb.sum (ringSet c (Q 0) (M 0) (X 0) r.address i) (f := fun i' j => outerAt (X j) (Q j) (M j) (requests c) i') fun i' hi' => ?_).congr
    (hN.mono fun j ⟨z, e, σ, runs, h1, h2, h3⟩ => ?_)
  · obtain ⟨r', h1, h2, h3, -⟩ := ringSet_mem hi'
    exact cf_outer h1 (P865.chunk_of_ring h2) (hA _ _ h1 h2 h3)
  · rw [h3, H.ringSet_eq hr hj 0 j, (ring_two (H.draft j) hr hj hu h1 h2).1]

/-- **One move** changes the lengths by a combination. -/
theorem move_cb' (H : Run c Q M X s) (hA : Outside c a A) {i t u} (hm : Move c a i t u) (h0 : i ≠ i₀) (σ : F14.Side) :
    Cf c Q M X A i₀ fun j => (sideLen (X j) a (stp c (Q j) (M j) (X j) a u) σ : ℤ) - sideLen (X j) a (stp c (Q j) (M j) (X j) a t) σ := by
  cases hm with
  | sweep hi =>
    have e1 : ∀ j, mosaicFirstValue (X j) (Q j) c.key.requests (M j) (if σ = .left then .sweepLeft (sweepRank (requests c) i) else .sweepRight (sweepRank (requests c) i)) =
        (sideLen (X j) a (stp c (Q j) (M j) (X j) a u) σ : ℤ) - sideLen (X j) a (stp c (Q j) (M j) (X j) a t) σ := fun j => by
      have h1 : ∀ l, (sideLen (X j) a l σ : ℤ) = (((mosaicState (X j) a l).map fun z => z.frame.lengths).getD (⟨0, 0⟩ : S08.SideLengths)).get σ := fun l => by
        unfold sideLen
        cases mosaicState (X j) a l <;> cases σ <;> rfl
      rw [h1, h1]
      cases σ <;> simp only [reduceCtorEq, ite_true, ite_false, mosaicFirstValue, P865.sweep_value hi rfl] <;> rfl
    refine (cf_first (P881.key_mem hi ?_ ?_) ?_ ?_ ?_).congr (.of_forall fun j => (e1 j).symm)
    · cases σ <;> simp [requestCoordinates]
    · cases σ <;> simp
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
    have hinc : Cf c Q M X A i₀ fun j => (e j).step.increment := by
      cases hu : P1923.isUp r with
      | false =>
        obtain ⟨n, ε, rfl⟩ := not_up hj hu
        refine ((cf_bridge (i := i) hr h0).neg.subc 2).congr (.of_forall fun j => ?_)
        have h4 := h3 j
        simp only [hu, Bool.false_eq_true, ite_false] at h4
        obtain ⟨τ, k, h4⟩ := h4
        rw [P865.cutAt_eq hr (h2 j) h4, h4]; simp only [F14.Step.increment]
      | true =>
        have h4 : ∀ j, ∃ τ runs, (e j).step = .face τ runs := fun j => by simpa only [hu, ite_true] using h3 j
        choose τ runs h4 using h4
        refine ((ring_cb' H hA hr (ring_up hj hu) rfl (N := fun j => (runs j).length)
          (.of_forall fun j => ⟨z j, e j, τ j, runs j, h1 j, h4 j, rfl⟩)).subc 2).congr (.of_forall fun j => ?_)
        rw [h4 j]; simp only [F14.Step.increment]
    exact hinc.congr (.of_forall fun j => by rw [hst, hside, ite_eq_left hσ])

/-- **The lengths of the sides at a cut.** -/
theorem side_cb' (H : Run c Q M X s) (ha : a ∈ callers c) (hA : Outside c a A) (σ : F14.Side) {N : ℕ} (hN : Spare c (Q 0) (M 0) (X 0) a N i₀) :
    ∀ (n : ℕ) (t : MosaicTime), IsCut c.key.requests a t → stp c (Q 0) (M 0) (X 0) a t ≤ N → stp c (Q 0) (M 0) (X 0) a t = n → Cf c Q M X A i₀ fun j => (sideLen (X j) a (stp c (Q j) (M j) (X j) a t) σ : ℤ) - sideLen (X j) a 0 σ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t ht hle hn
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · refine (Comb.const _ _ 0).congr (.of_forall fun j => ?_)
      have : stp c (Q j) (M j) (X j) a t = 0 := (H.eq_iff ha ht .start 0 j).1 (hn.trans h0)
      rw [this]; ring
    · obtain ⟨i, l, u, hm, hu⟩ := cut_prev (H.draft 0) ht (by omega)
      have h1 := (move_lt (H.draft 0) hm).1
      have h2 := ih _ (by omega) l hm.cuts.1 (by omega) rfl
      refine ((move_cb' H hA hm (hN _ _ _ hm (by omega)) σ).add h2).congr (.of_forall fun j => ?_)
      rw [(H.eq_iff ha hm.cuts.2 ht 0 j).1 hu]; ring

theorem min_cb' (H : Run c Q M X s) {y y' z : ℕ → ℤ} (h : Cf c Q M X A i₀ fun j => y j - z j) (h' : Cf c Q M X A i₀ fun j => y' j - z j) :
    Cf c Q M X A i₀ fun j => min (y j) (y' j) - z j := (h.min (H.free A) h').congr (.of_forall fun j => (min_sub_sub_right _ _ _).symm)

/-- **The least lengths of the sides between two cuts.** -/
theorem low_cb' (H : Run c Q M X s) (ha : a ∈ callers c) (hA : Outside c a A) (σ : F14.Side) {N : ℕ} (hN : Spare c (Q 0) (M 0) (X 0) a N i₀)
    {t} (ht : IsCut c.key.requests a t) : ∀ (n : ℕ) (u : MosaicTime), IsCut c.key.requests a u → stp c (Q 0) (M 0) (X 0) a u ≤ N → stp c (Q 0) (M 0) (X 0) a t ≤ stp c (Q 0) (M 0) (X 0) a u →
    stp c (Q 0) (M 0) (X 0) a u = n → Cf c Q M X A i₀ fun j =>
      (low (X j) a (stp c (Q j) (M j) (X j) a t) (stp c (Q j) (M j) (X j) a u) σ : ℤ) - sideLen (X j) a 0 σ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hu hle htu hn
    rcases htu.eq_or_lt with h0 | h0
    · refine (side_cb' H ha hA σ hN _ t ht (by omega) rfl).congr (.of_forall fun j => ?_)
      rw [← (H.eq_iff ha ht hu 0 j).1 h0, P965.low_self]
    · obtain ⟨i, l, u', hm, hu'⟩ := cut_prev (H.draft 0) hu (by omega)
      have h1 := (move_lt (H.draft 0) hm).1
      have h2 : stp c (Q 0) (M 0) (X 0) a t ≤ stp c (Q 0) (M 0) (X 0) a l := (cut_out (H.draft 0) hm ht).resolve_right (by omega)
      have h3 := ih _ (by omega) l hm.cuts.1 (by omega) h2 rfl
      have h4 : Cf c Q M X A i₀ fun j => (low (X j) a (stp c (Q j) (M j) (X j) a l) (stp c (Q j) (M j) (X j) a u') σ : ℤ) - sideLen (X j) a 0 σ := by
        have g1 := side_cb' H ha hA σ hN _ l hm.cuts.1 (by omega) rfl
        have g2 := side_cb' H ha hA σ hN _ u' hm.cuts.2 (by omega) rfl
        cases hm with
        | sweep hi => exact (g1.add (cf_low hi (ix σ))).congr (.of_forall fun j => by rw [low_sweep (H.draft j) hi]; ring)
        | jump hr ha' hj =>
          subst ha'
          exact (min_cb' H g1 g2).congr (.of_forall fun j => by rw [low_jump (H.draft j) hr hj, Nat.cast_min])
      refine (min_cb' H h3 h4).congr (.of_forall fun j => ?_)
      rw [← (H.eq_iff ha hm.cuts.2 hu 0 j).1 hu', low_split ((H.le_iff ha ht hm.cuts.1 0 j).1 h2) (move_lt (H.draft j) hm).1.le, Nat.cast_min]

end CriticalFK.P2017
