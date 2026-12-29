import CriticalFK.P2243Text
import CriticalFK.P1987Sound
import CriticalFK.P595Test

/-! P2243, Way B: which chunk of a block begins at the marked link is seen in the reference recipe (its first mass has the factor `headBias`), so in the number of the local type. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P2243
open I01 P1402

/-- The first entry of the run list number j of a raw stage. -/
abbrev lead {s t : ℕ} (a : ReferenceRaw s t) (j : Fin t) : ℕ := (a.2.2 j).headD 0

/-- The recipe marks the chunk number n. -/
def Marks {s t d u : ℕ} (R : S13.ReferenceRecipe (ReferenceRaw s t) (Fin d → ℤ) (Fin u → S13.TaggedDisk)) (n : ℕ) : Prop :=
  ∃ a a' : ReferenceRaw s t, S13.rawReferenceMass stepDecorationMass 2 a ≠ 0 ∧ S13.rawReferenceMass stepDecorationMass 2 a' ≠ 0 ∧
    (∀ j, lead a j = 0) ∧ (∀ j, lead a' j = if j.val = n then 1 else 0) ∧ n < t ∧
    R.firstMass 2 a' * S13.rawReferenceMass stepDecorationMass 2 a = 2 * (R.firstMass 2 a * S13.rawReferenceMass stepDecorationMass 2 a')

theorem marks_heq {s t d u s' t' d' u' : ℕ} (hs : s = s') (ht : t = t') (hd : d = d') (hu : u = u')
    {R : S13.ReferenceRecipe (ReferenceRaw s t) (Fin d → ℤ) (Fin u → S13.TaggedDisk)}
    {R' : S13.ReferenceRecipe (ReferenceRaw s' t') (Fin d' → ℤ) (Fin u' → S13.TaggedDisk)} (h : HEq R R') (n : ℕ) : Marks R n ↔ Marks R' n := by
  subst hs ht hd hu
  rw [eq_of_heq h]

theorem raw_top {s t : ℕ} (a : ReferenceRaw s t) : S13.rawReferenceMass stepDecorationMass 2 a ≠ ∞ := by
  have h := (P562.rawReferenceMass_total_lt_top P1298.raw_law s t 2 (by norm_num)).ne
  rw [P309.atomicLaw_univ] at h
  exact ne_top_of_le_ne_top h (ENNReal.le_tsum a)

theorem raw_exists (s t : ℕ) : ∃ a : ReferenceRaw s t, S13.rawReferenceMass stepDecorationMass 2 a ≠ 0 := by
  by_contra h
  push Not at h
  have h0 : ∑' a : ReferenceRaw s t, S13.rawReferenceMass stepDecorationMass 2 a ≠ 0 := by
    rw [P966.stage_total]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => P966.total_pos (P163.clock_pos (by norm_num)))
      (Finset.prod_ne_zero_iff.2 fun _ _ => P966.total_pos (by norm_num))
  exact h0 (by simp [h])

/-- The leading entries can be chosen. -/
theorem raw_lead {s t : ℕ} (v : Fin t → ℕ) : ∃ a : ReferenceRaw s t, S13.rawReferenceMass stepDecorationMass 2 a ≠ 0 ∧ ∀ j, lead a j = v j := by
  obtain ⟨a, ha⟩ := raw_exists s t
  refine ⟨(a.1, ⟨a.2.1, fun j => v j :: List.replicate (a.2.1 j - 1) 0⟩), ?_, fun j => rfl⟩
  unfold S13.rawReferenceMass at ha ⊢
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 ha
  refine mul_ne_zero h1 (Finset.prod_ne_zero_iff.2 fun j hj => ?_)
  obtain ⟨h3, -⟩ := mul_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 h2 j hj)
  refine mul_ne_zero h3 ?_
  have h4 : a.2.1 j ≠ 0 := fun h => h3 (by rw [h, S13.positiveCountMass_zero])
  have hg : ∀ r, S13.geometricRunMass r ≠ 0 := fun r => by
    simp only [S13.geometricRunMass, S03.geometricMass, ne_eq]
    exact pow_ne_zero _ (by simp)
  have h5 : (v j :: List.replicate (a.2.1 j - 1) 0).length = a.2.1 j := by simp; omega
  simp only [S13.chunkMass, h5, ite_true]
  exact List.prod_ne_zero fun h => by
    obtain ⟨r, -, hr⟩ := List.mem_map.1 h
    exact hg r hr

/-- **The recipe marks the slice which begins at the marked link, and no other.** -/
theorem marks_iff (c : FiniteChartCode) (b : Fin c.blocks) (n : ℕ) : Marks (chartReferenceRecipe c b) n ↔
    ∃ h : n < (compiledLayout c b).chunks.length, (compiledLayout c b).chunks[n] ∈ (compiledLayout c b).heads := by
  set l := compiledLayout c b with hl
  have bias : ∀ (a a' : ReferenceRaw l.sweeps.length l.chunks.length) (hn : n < l.chunks.length), (∀ j, lead a j = 0) →
      (∀ j, lead a' j = if j.val = n then 1 else 0) → headBias l a' = headBias l a * if l.chunks[n] ∈ l.heads then 2 else 1 := by
    intro a a' hn h h'
    rw [headBias_eq, headBias_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨n, hn⟩ : Fin l.chunks.length)),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨n, hn⟩ : Fin l.chunks.length))]
    have e1 : ∀ j ∈ Finset.univ.erase (⟨n, hn⟩ : Fin l.chunks.length), runFactor (l.chunks[j] ∈ l.heads) (a'.2.2 j) = runFactor (l.chunks[j] ∈ l.heads) (a.2.2 j) := by
      intro j hj
      have h1 : j.val ≠ n := fun e => (Finset.mem_erase.1 hj).1 (Fin.ext e)
      have h2 := h j; have h3 := h' j
      rw [ite_eq_right h1] at h3
      simp only [runFactor, h2, h3]
    rw [Finset.prod_congr rfl e1]
    have h2 := h ⟨n, hn⟩; have h3 := h' ⟨n, hn⟩
    simp only [ite_true] at h3
    simp only [runFactor, h2, h3, Fin.getElem_fin]
    split_ifs
    · rw [mul_right_comm]
      congr 1
      rw [Nat.cast_zero, zero_add, Nat.cast_one, one_add_one_eq_two, ENNReal.div_mul_cancel (by norm_num) (by norm_num),
        ENNReal.div_self (by norm_num) (by norm_num)]
    · simp
  constructor
  · rintro ⟨a, a', h1, h2, h3, h4, hn, h5⟩
    refine ⟨hn, ?_⟩
    by_contra hc
    change S13.rawReferenceMass stepDecorationMass 2 a' * headBias l a' * _ = 2 * (S13.rawReferenceMass stepDecorationMass 2 a * headBias l a * _) at h5
    rw [bias a a' hn h3 h4, ite_eq_right hc, mul_one] at h5
    have hb0 := headBias_ne_zero l a
    have hbt : headBias l a ≠ ∞ := by
      rw [headBias_eq]
      refine ENNReal.prod_ne_top fun j _ => ?_
      unfold runFactor
      split_ifs <;> finiteness
    set X := S13.rawReferenceMass stepDecorationMass 2 a' * headBias l a * S13.rawReferenceMass stepDecorationMass 2 a with hX
    have e : X = 2 * X := by
      calc X = _ := h5
        _ = 2 * X := by rw [hX]; ring
    have h0 : X ≠ 0 := mul_ne_zero (mul_ne_zero h2 hb0) h1
    have ht : X ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (raw_top _) hbt) (raw_top _)
    have : (1:ℝ≥0∞) * X = 2 * X := by rw [one_mul]; exact e
    have := (ENNReal.mul_left_inj h0 ht).1 this
    norm_num at this
  · rintro ⟨hn, hc⟩
    obtain ⟨a, h1, h3⟩ := raw_lead (s := l.sweeps.length) (t := l.chunks.length) fun _ => 0
    obtain ⟨a', h2, h4⟩ := raw_lead (s := l.sweeps.length) (t := l.chunks.length) fun j => if j.val = n then 1 else 0
    refine ⟨a, a', h1, h2, h3, h4, hn, ?_⟩
    change S13.rawReferenceMass stepDecorationMass 2 a' * headBias l a' * _ = 2 * (S13.rawReferenceMass stepDecorationMass 2 a * headBias l a * _)
    rw [bias a a' hn h3 h4, ite_eq_left hc]
    ring

theorem find_val {t : ℕ} (p : Fin t → Bool) : ((List.finRange t).find? p).map (·.val) =
    (List.range t).find? fun n => decide (∃ h : n < t, p ⟨n, h⟩ = true) := by
  rw [← List.map_coe_finRange_eq_range, List.find?_map]
  congr 1
  refine congrArg (fun q => List.find? q (List.finRange t)) (funext fun i => ?_)
  simp

/-- **Blocks of the same local type have the head in the same slot.** -/
theorem slot_same {q q' : LocalChartType} (h : SameLocal q q') : headSlot q.1 q.2 = headSlot q'.1 q'.2 := by
  obtain ⟨-, -, h3, h4, h5, h6, h7⟩ := h
  have hd : q.1.dim q.2 = q'.1.dim q'.2 := by
    have := congrArg List.length h3
    simp only [List.length_map] at this
    exact this
  have key : ∀ n, (∃ h : n < (compiledLayout q.1 q.2).chunks.length, (compiledLayout q.1 q.2).chunks[n] ∈ (compiledLayout q.1 q.2).heads) ↔
      ∃ h : n < (compiledLayout q'.1 q'.2).chunks.length, (compiledLayout q'.1 q'.2).chunks[n] ∈ (compiledLayout q'.1 q'.2).heads := fun n => by
    rw [← marks_iff, ← marks_iff]
    exact marks_heq h4 h5 hd h6 h7 n
  unfold headSlot
  rw [find_val, find_val]
  have key' : (fun n => decide (∃ h : n < (compiledLayout q.1 q.2).chunks.length,
        decide ((compiledLayout q.1 q.2).chunks[(⟨n, h⟩ : Fin _)] ∈ (compiledLayout q.1 q.2).heads) = true)) =
      fun n => decide (∃ h : n < (compiledLayout q'.1 q'.2).chunks.length,
        decide ((compiledLayout q'.1 q'.2).chunks[(⟨n, h⟩ : Fin _)] ∈ (compiledLayout q'.1 q'.2).heads) = true) := by
    funext n
    refine decide_eq_decide.2 ?_
    simp only [decide_eq_true_eq, Fin.getElem_fin]
    exact key n
  exact congrArg₂ (fun f l => List.find? f (List.range l)) key' h5

end CriticalFK.P2243
