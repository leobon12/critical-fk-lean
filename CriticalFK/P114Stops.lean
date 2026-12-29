import CriticalFK.P101Window

/-! P114: the first jump of a pair of lengths above a threshold which is constant on the
pieces `(c k, c (k+1)]` of a bounded interval. Deterministic part: the first jump is
attained, and "it has occurred by time t" is an event of the path up to t. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P114
open CriticalFK.S05

variable {c : ℕ → ℝ≥0} {δ : ℕ → ℝ} {L : ℝ≥0}

/-- The jump times which are large for the piece in which they lie. -/
def hits (c : ℕ → ℝ≥0) (δ : ℕ → ℝ) (z : LengthPath) : Set ℝ≥0 :=
  {s | ∃ k, s ∈ Ioc (c k) (c (k + 1)) ∧ ∃ i, δ k < |sideValue (jump z s) i|}

/-- The first of them, or `L` if there is none. -/
def firstHit (c : ℕ → ℝ≥0) (δ : ℕ → ℝ) (L : ℝ≥0) (z : LengthPath) : ℝ≥0 :=
  if (hits c δ z).Nonempty then sInf (hits c δ z) else L

theorem hits_finite (hc : Monotone c) (hδ : ∀ k, 0 < δ k) (z : LengthPath) (k : ℕ) :
    (hits c δ z ∩ Iic (c (k + 1))).Finite := by
  have h1 : (⋃ l ∈ Finset.range (k + 1),
      Prod.fst '' jumpWindow z (c (k + 1)) (δ l)).Finite :=
    (Finset.range (k + 1)).finite_toSet.biUnion fun l _ =>
      (P101.window_finite z _ (hδ l)).image _
  refine h1.subset ?_
  rintro s ⟨⟨l, hl, i, hi⟩, hs⟩
  have hlk : l < k + 1 := by
    by_contra h
    exact absurd (hl.1.trans_le hs) (not_lt.2 (hc (not_lt.1 h)))
  exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hlk))
    ⟨(s, i), ⟨⟨(zero_le).trans_lt hl.1, hs⟩, hi⟩, rfl⟩

/-- The first large jump is a large jump. -/
theorem sInf_mem_hits (hc : Monotone c) (hδ : ∀ k, 0 < δ k) (z : LengthPath)
    (h : (hits c δ z).Nonempty) : sInf (hits c δ z) ∈ hits c δ z := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨k, hk, -⟩ := id hs
  have hf := hits_finite hc hδ z k
  obtain ⟨m, hm, hmin⟩ := hf.exists_minimal ⟨s, hs, hk.2⟩
  have hle : ∀ t ∈ hits c δ z, m ≤ t := fun t ht => by
    rcases le_total m t with h1 | h1
    · exact h1
    · exact hmin ⟨ht, h1.trans hm.2⟩ h1
  have : sInf (hits c δ z) = m :=
    le_antisymm (csInf_le (OrderBot.bddBelow _) hm.1) (le_csInf ⟨m, hm.1⟩ hle)
  rw [this]; exact hm.1

theorem hits_lt (hL : ∀ k, c k < L) {z : LengthPath} {s : ℝ≥0} (h : s ∈ hits c δ z) : s < L := by
  obtain ⟨k, hk, -⟩ := h
  exact hk.2.trans_lt (hL _)

theorem firstHit_le (hL : ∀ k, c k < L) (z : LengthPath) : firstHit c δ L z ≤ L := by
  unfold firstHit
  split_ifs with h
  · obtain ⟨s, hs⟩ := h
    exact (csInf_le (OrderBot.bddBelow _) hs).trans (hits_lt hL hs).le
  · exact le_rfl

theorem firstHit_le_iff (hc : Monotone c) (hδ : ∀ k, 0 < δ k) {t : ℝ≥0} (ht : t < L)
    (z : LengthPath) : firstHit c δ L z ≤ t ↔ ∃ s ∈ hits c δ z, s ≤ t := by
  unfold firstHit
  split_ifs with h
  · exact ⟨fun h1 => ⟨_, sInf_mem_hits hc hδ z h, h1⟩,
      fun ⟨s, hs, h1⟩ => (csInf_le (OrderBot.bddBelow _) hs).trans h1⟩
  · exact ⟨fun h1 => absurd h1 (not_le.2 ht), fun ⟨s, hs, _⟩ => absurd ⟨s, hs⟩ h⟩

/-- **The first large jump is a stopping time** for the paths of the lengths. -/
theorem measurableSet_firstHit (hc : Monotone c) (hδ : ∀ k, 0 < δ k) (hL : ∀ k, c k < L)
    (t : ℝ≥0) : MeasurableSet[prefixSigma t] {z | firstHit c δ L z ≤ t} := by
  rcases le_or_gt L t with h | h
  · have : {z : LengthPath | firstHit c δ L z ≤ t} = univ :=
      eq_univ_of_forall fun z => (firstHit_le hL z).trans h
    rw [this]; exact @MeasurableSet.univ _ (prefixSigma t)
  have e : {z : LengthPath | firstHit c δ L z ≤ t} = ⋃ k : ℕ, ⋃ i : Bool,
      {z | ∃ u ∈ Ioc (c k) (min (c (k + 1)) t), δ k < |sideValue (jump z u) i|} := by
    ext z
    simp only [mem_ofPred_eq, firstHit_le_iff hc hδ h, mem_iUnion]
    constructor
    · rintro ⟨s, ⟨k, hk, i, hi⟩, hs⟩
      exact ⟨k, i, s, ⟨hk.1, le_min hk.2 hs⟩, hi⟩
    · rintro ⟨k, i, s, hs, hi⟩
      exact ⟨s, ⟨k, ⟨hs.1, hs.2.trans (min_le_left _ _)⟩, i, hi⟩, hs.2.trans (min_le_right _ _)⟩
  rw [e]
  exact @MeasurableSet.iUnion _ _ (prefixSigma t) _ _ fun k =>
    @MeasurableSet.iUnion _ _ (prefixSigma t) _ _ fun i =>
      P101.measurableSet_jump (c k) (min_le_right _ _) (hδ k) i

end CriticalFK.P114
