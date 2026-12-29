import CriticalFK.S07StatementsTilingCanonical
import CriticalFK.ST3Topology
import CriticalFK.P140Slots
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! One Borel enumeration of the occurrences of all loop collections. The loops
of one size level form a finite multiset; they are ordered by a Borel embedding
of the loop space in the line, and slots are read off from counting observables. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P140
open CriticalFK.ST3

theorem loop_diameter_continuous : Continuous Loop.diameter :=
  (LipschitzWith.of_dist_le_mul (K := 2) fun a b => diameter_lipschitz a b).continuous

theorem nonconstant_standard : StandardBorelSpace NonconstantLoop := by
  have := loop_polish
  exact (measurableSet_lt measurable_const loop_diameter_continuous.measurable).standardBorel

/-- The size level of a loop. -/
def level (a : NonconstantLoop) : ℕ := ⌊1 / a.val.diameter⌋₊

theorem level_measurable : Measurable level :=
  Nat.measurable_floor.comp
    (measurable_const.div (loop_diameter_continuous.measurable.comp measurable_subtype_coe))

theorem level_finite (Γ : LoopCollection) (k : ℕ) :
    {a | level a = k ∧ Γ.multiplicity a ≠ 0}.Finite := by
  refine (Γ.locallyFinite (1 / ((k : ℝ) + 1)) (by positivity)).subset ?_
  rintro a ⟨ha, hm⟩
  refine ⟨?_, hm⟩
  have h : 1 / a.val.diameter < (k : ℝ) + 1 := ha ▸ Nat.lt_floor_add_one _
  exact (one_div_lt a.property (by positivity)).1 h

def atoms (Γ : LoopCollection) (k : ℕ) : Finset NonconstantLoop := (level_finite Γ k).toFinset

theorem mem_atoms {Γ : LoopCollection} {k : ℕ} {a : NonconstantLoop} :
    a ∈ atoms Γ k ↔ level a = k ∧ Γ.multiplicity a ≠ 0 := by
  simp [atoms]

/-- The place of a loop in the line. -/
def place : NonconstantLoop → ℝ :=
  @embeddingReal NonconstantLoop _ nonconstant_standard

theorem place_embedding : MeasurableEmbedding place :=
  @measurableEmbedding_embeddingReal NonconstantLoop _ nonconstant_standard

theorem occurrence_tsum (Γ : LoopCollection) (φ : NonconstantLoop → ℝ≥0∞) :
    ∑' i : Occurrence Γ, φ i.val.1 = ∑' a, (Γ.multiplicity a : ℝ≥0∞) * φ a := by
  let e : (Σ a : NonconstantLoop, Fin (Γ.multiplicity a)) ≃ Occurrence Γ :=
    { toFun := fun x => ⟨(x.1, x.2.val), x.2.isLt⟩
      invFun := fun i => ⟨i.val.1, ⟨i.val.2, i.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e.tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun a => ?_
  show ∑' _ : Fin (Γ.multiplicity a), φ a = _
  rw [tsum_fintype]
  simp

def levelSet (k : ℕ) (s : ℝ) : Set NonconstantLoop := {a | level a = k ∧ place a ≤ s}

theorem count_eq (Γ : LoopCollection) (k : ℕ) (s : ℝ) :
    loopSum Γ ((Subtype.val '' levelSet k s).indicator 1) =
      (upTo (atoms Γ k) Γ.multiplicity place s : ℝ≥0∞) := by
  have h1 : loopSum Γ ((Subtype.val '' levelSet k s).indicator 1) =
      ∑' i : Occurrence Γ, (levelSet k s).indicator (1 : NonconstantLoop → ℝ≥0∞) i.val.1 := by
    refine tsum_congr fun i => ?_
    show (Subtype.val '' levelSet k s).indicator (1 : Loop → ℝ≥0∞) i.val.1.val = _
    simp only [indicator, Subtype.val_injective.mem_set_image]
    rfl
  rw [h1, occurrence_tsum, tsum_eq_sum (s := atoms Γ k)]
  · rw [upTo, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a ha => ?_
    have := (mem_atoms.1 ha).1
    by_cases hs : place a ≤ s <;> simp [indicator, levelSet, this, hs]
  · intro a ha
    by_cases h0 : Γ.multiplicity a = 0
    · simp [h0]
    · have : a ∉ levelSet k s := fun h => ha (mem_atoms.2 ⟨h.1, h0⟩)
      simp [this]

/-- The counts are Borel functions of the collection. -/
theorem count_measurable (k : ℕ) (s : ℝ) :
    Measurable fun Γ : LoopCollection => upTo (atoms Γ k) Γ.multiplicity place s := by
  have hB : MeasurableSet (levelSet k s) :=
    (level_measurable (measurableSet_singleton k)).inter
      (place_embedding.measurable measurableSet_Iic)
  have hpos : MeasurableSet {a : Loop | 0 < a.diameter} :=
    measurableSet_lt measurable_const loop_diameter_continuous.measurable
  have h := loopSum_measurable ((Subtype.val '' levelSet k s).indicator 1)
    (measurable_one.indicator (hpos.subtype_image hB))
  simp only [count_eq] at h
  refine measurable_to_countable' fun n => ?_
  have := h (measurableSet_singleton (n : ℝ≥0∞))
  convert this using 1
  ext Γ
  simp

/-- The occurrence in the slot `i` of the level `k`. -/
def Slot (Γ : LoopCollection) (k i : ℕ) (p : NonconstantLoop × ℕ) : Prop :=
  InSlot (atoms Γ k) Γ.multiplicity place i p

def slotLoop (k i : ℕ) (Γ : LoopCollection) : Option (NonconstantLoop × ℕ) :=
  if h : ∃ p, Slot Γ k i p then some h.choose else none

theorem slotLoop_eq_some {k i : ℕ} {Γ : LoopCollection} {p : NonconstantLoop × ℕ} :
    slotLoop k i Γ = some p ↔ Slot Γ k i p := by
  unfold slotLoop
  constructor
  · intro h
    split_ifs at h with hc
    exact Option.some.inj h ▸ hc.choose_spec
  · intro h
    have hc : ∃ p, Slot Γ k i p := ⟨p, h⟩
    rw [dite_eq_left hc]
    exact congrArg some (InSlot.unique place_embedding.injective hc.choose_spec h)

theorem filled_iff {k i : ℕ} {Γ : LoopCollection} :
    (∃ p, Slot Γ k i p) ↔ ∃ n : ℕ, i < upTo (atoms Γ k) Γ.multiplicity place n := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (place p.1)
    exact ⟨n, (InSlot.lt_iff hp _).2 hn⟩
  · rintro ⟨n, hn⟩
    exact exists_inSlot place_embedding.injective hn

theorem filled_measurable (k i : ℕ) : MeasurableSet {Γ : LoopCollection | ∃ p, Slot Γ k i p} := by
  simp only [filled_iff, ofPred_exists]
  exact MeasurableSet.iUnion fun n => measurableSet_lt measurable_const (count_measurable k n)

/-- Real coordinate and rank of the slot, zero for an empty slot. -/
def slotPlace (k i : ℕ) (Γ : LoopCollection) : ℝ :=
  if h : ∃ p, Slot Γ k i p then place h.choose.1 else 0
def slotBefore (k i : ℕ) (Γ : LoopCollection) : ℕ :=
  if h : ∃ p, Slot Γ k i p then before (atoms Γ k) Γ.multiplicity place h.choose.1 else 0

theorem slotPlace_measurable (k i : ℕ) : Measurable (slotPlace k i) := by
  refine measurable_of_Iic fun s => ?_
  have : slotPlace k i ⁻¹' Iic s =
      ({Γ | ∃ p, Slot Γ k i p} ∩ {Γ | i < upTo (atoms Γ k) Γ.multiplicity place s}) ∪
        ({Γ | ∃ p, Slot Γ k i p}ᶜ ∩ {_Γ | (0 : ℝ) ≤ s}) := by
    ext Γ
    by_cases h : ∃ p, Slot Γ k i p
    · have := InSlot.lt_iff h.choose_spec s
      have hl : slotPlace k i Γ = place h.choose.1 := dite_eq_left h
      simp only [mem_preimage, mem_Iic, hl, mem_union, mem_inter_iff,
        mem_ofPred_eq, mem_compl_iff, h, this, true_and, not_true, false_and, or_false]
    · have hl : slotPlace k i Γ = 0 := dite_eq_right h
      simp only [mem_preimage, mem_Iic, hl, mem_union, mem_inter_iff,
        mem_ofPred_eq, mem_compl_iff, h, true_and, not_false_iff, false_and, false_or]
  rw [this]
  exact ((filled_measurable k i).inter
    (measurableSet_lt measurable_const (count_measurable k s))).union
      ((filled_measurable k i).compl.inter (MeasurableSet.const _))

theorem slotBefore_measurable (k i : ℕ) : Measurable (slotBefore k i) := by
  refine measurable_of_Iic fun n => ?_
  have : slotBefore k i ⁻¹' Iic n =
      ({Γ | ∃ p, Slot Γ k i p} ∩ ⋂ q : ℚ, ({Γ | i < upTo (atoms Γ k) Γ.multiplicity place q} ∪
        {Γ | upTo (atoms Γ k) Γ.multiplicity place q ≤ n})) ∪ {Γ | ∃ p, Slot Γ k i p}ᶜ := by
    ext Γ
    by_cases h : ∃ p, Slot Γ k i p
    · have := InSlot.before_le_iff h.choose_spec n
      have hl : slotBefore k i Γ = before (atoms Γ k) Γ.multiplicity place h.choose.1 :=
        dite_eq_left h
      simp only [mem_preimage, mem_Iic, hl, mem_union, mem_inter_iff,
        mem_ofPred_eq, mem_compl_iff, h, this, true_and, not_true, or_false, mem_iInter]
    · have hl : slotBefore k i Γ = 0 := dite_eq_right h
      simp only [mem_preimage, mem_Iic, hl, mem_union, mem_inter_iff,
        mem_ofPred_eq, mem_compl_iff, h, not_false_iff, or_true, Nat.zero_le]
  rw [this]
  exact ((filled_measurable k i).inter (MeasurableSet.iInter fun q : ℚ =>
    (measurableSet_lt measurable_const (count_measurable k q)).union
      (measurableSet_le (count_measurable k q) measurable_const))).union
        (filled_measurable k i).compl

theorem slotLoop_measurable (k i : ℕ) : Measurable (slotLoop k i) := by
  have hE : MeasurableEmbedding (Prod.map place (id : ℕ → ℕ)) :=
    place_embedding.prodMap MeasurableEmbedding.id
  have hg : Measurable fun Γ => (slotPlace k i Γ, i - slotBefore k i Γ) :=
    (slotPlace_measurable k i).prodMk (measurable_const.sub (slotBefore_measurable k i))
  refine measurable_generateFrom fun B hB => ?_
  rcases hB with rfl | ⟨A, hA, rfl⟩
  · convert (filled_measurable k i).compl using 1
    ext Γ
    by_cases h : ∃ p, Slot Γ k i p
    · have hl : slotLoop k i Γ = some h.choose := dite_eq_left h
      rw [mem_preimage, hl]
      exact ⟨fun hx => absurd hx (by simp), fun hx => absurd h hx⟩
    · have hl : slotLoop k i Γ = none := dite_eq_right h
      rw [mem_preimage, hl]
      exact ⟨fun _ => h, fun _ => rfl⟩
  · convert (filled_measurable k i).inter (hg (hE.measurableSet_image.2 hA)) using 1
    ext Γ
    by_cases h : ∃ p, Slot Γ k i p
    · have hs := h.choose_spec
      have he : (slotPlace k i Γ, i - slotBefore k i Γ) = Prod.map place id h.choose := by
        have h2 := hs.2.2
        refine Prod.ext (dite_eq_left h) ?_
        have hb : slotBefore k i Γ = before (atoms Γ k) Γ.multiplicity place h.choose.1 :=
          dite_eq_left h
        simp only [hb, Prod.map_snd, id]
        omega
      have hl : slotLoop k i Γ = some h.choose := dite_eq_left h
      rw [mem_preimage, hl, mem_inter_iff, mem_preimage, he, hE.injective.mem_set_image,
        (Option.some_injective _).mem_set_image]
      exact ⟨fun hx => ⟨h, hx⟩, fun hx => hx.2⟩
    · have hl : slotLoop k i Γ = none := dite_eq_right h
      rw [mem_preimage, hl]
      exact ⟨fun ⟨_, _, hx⟩ => absurd hx (by simp), fun hx => absurd hx.1 h⟩

/-- The enumerator: a pair of level and slot for each index. -/
def enumerator : CriticalFK.S07.LoopEnumerator :=
  fun Γ n => slotLoop n.unpair.1 n.unpair.2 Γ

theorem enumerator_spec : CriticalFK.S07.IsLoopEnumerator enumerator := by
  refine ⟨measurable_pi_iff.2 fun n => slotLoop_measurable _ _, fun Γ => ⟨fun p => ?_, ?_⟩⟩
  · constructor
    · intro hp
      refine ⟨Nat.pair (level p.1) (before (atoms Γ (level p.1)) Γ.multiplicity place p.1 + p.2), ?_⟩
      simp only [enumerator, Nat.unpair_pair]
      exact slotLoop_eq_some.2 ⟨mem_atoms.2 ⟨rfl, by omega⟩, hp, rfl⟩
    · rintro ⟨n, hn⟩
      exact (slotLoop_eq_some.1 hn).2.1
  · intro n k p hn hk
    have h1 := slotLoop_eq_some.1 hn
    have h2 := slotLoop_eq_some.1 hk
    have e1 : n.unpair.1 = k.unpair.1 := (mem_atoms.1 h1.1).1.symm.trans (mem_atoms.1 h2.1).1
    have e2 : n.unpair.2 = k.unpair.2 := by
      have a1 := h1.2.2
      have a2 := h2.2.2
      rw [e1] at a1
      exact a1.trans a2.symm
    rw [← Nat.pair_unpair n, ← Nat.pair_unpair k, e1, e2]

/-- No other statement is used. -/
theorem LoopEnumeration_exists_of : CriticalFK.S07.LoopEnumeration_exists := by
  have h : ∃ e, CriticalFK.S07.IsLoopEnumerator e := ⟨enumerator, enumerator_spec⟩
  show CriticalFK.S07.IsLoopEnumerator CriticalFK.S07.loopEnumerator
  rw [CriticalFK.S07.loopEnumerator, dite_eq_left h]
  exact h.choose_spec

end CriticalFK.P140
#print axioms CriticalFK.P140.LoopEnumeration_exists_of
