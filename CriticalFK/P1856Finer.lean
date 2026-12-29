import CriticalFK.P1856Squeeze

/-! P1856: almost surely every test with a small buffer in a protected zone has a visible copy. At finite size a copy with hint h can only fail to have the mark
if some other candidate is glued in another way; by `Case.Exact` this has small mass, for all hints at once. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1856
open I01 P705

namespace Case
variable (C : Case) {see : ℕ → ℕ → Set (LocalSignature × BlockPayload)} {rule : ℕ → ℕ → Data × BlockSeeds → List Entry}

theorem stable (hF : C.F = stageReaders (reading rule) C.T) (bound : ℕ) :
    P595.Stable C.law (finiteChartEvent C.x.primary C.c bound) (stableChartEvent C.x.primary C.c bound)
      (markedReading C.x C.T) C.finiteAt C.limitAt := by
  have h := C.blocks
  rw [hF] at h
  have h1 := P595.surface_stable h C.c bound
  rw [← hF] at h1
  exact h1

theorem finer (hF : C.F = stageReaders (reading rule) C.T) (hE : C.Exact) (hs : C.Settles) (hT : ∀ e, Transfers e)
    (hf : Finds see rule) {q k : ℕ} (hk : 1 ≤ k) (hg : Good q k) (bound : ℕ) :
    ∀ᵐ s ∂C.law.restrict (stableChartEvent C.x.primary C.c bound), s ∈ C.Protects (Zone q k) →
      ∃ m, C.sight s ∈ visible see q k m := by
  have hS := C.stable hF bound
  have := (P1290.nice_joint C.c).bo
  have := (P1290.nice_joint C.c).pm
  have hh : ∀ᵐ s ∂C.law.restrict (stableChartEvent C.x.primary C.c bound), s ∈ C.Protects (Zone q k) →
      ∀ n, ∃ h, C.sight s ∈ see n h :=
    (ae_allCharts C.x.primary C.c _).1 (hf.hint C (Zone q k) (zone_compact hg)) bound
  obtain ⟨η₁, hη₁, hB⟩ := settled_of hT hk hg
  rw [ae_iff]
  refine P595.null_of_le 3 fun ε hε _ => ?_
  obtain ⟨η₀, hη₀, hbad⟩ := hE (Zone q (2*k)) (Zone q k) (zone_inside hg (by omega)) bound ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hη₀ hη₁)
  have hn0 : 1 / ((n : ℝ) + 1) ≤ η₀ := hn.le.trans (min_le_left _ _)
  have hn1 : 1 / ((n : ℝ) + 1) ≤ η₁ := hn.le.trans (min_le_right _ _)
  let f : ℕ → BlockJoint C.c → ℝ≥0∞ := fun h => slotOf C.b (place (code n h q k) 0 2)
  let V : ℕ → Set (C.Ω × MosaicMarks) := fun h => {s | s ∈ C.Protects (Zone q k) ∧ C.sight s ∈ see n h}
  let B : ℕ → ℕ → Set (C.Ω × MosaicMarks) := fun h j => {s | ¬ (s ∈ C.Protects (Zone q k) ∧
      C.scene j s ∈ Candidates n q k (C.scene j s).data (rule n h (C.raw j s)))}
  let P : ℕ → Set (C.Ω × MosaicMarks) := fun H =>
    {s | ∃ h < H, s ∈ V h ∧ markedReading C.x C.T s ∈ (univ : Set MarkedReading) ∧ C.limitAt s ∈ f h ⁻¹' Iio 1}
  have hP (H : ℕ) : C.law.restrict (stableChartEvent C.x.primary C.c bound) (P H) ≤ (3 : ℕ) * ε := by
    obtain ⟨l, hb, h1, h2⟩ := P595.boxes_of_secure (V := V) (B := B) (fun h => f h ⁻¹' Iio 1)
      (fun h => isOpen_Iio.preimage (slotOf_continuous _ _)) MeasurableSet.univ H (fun h _ => C.candidate hs hf hg n h bound) ε hε
    have h3 : C.law.restrict (stableChartEvent C.x.primary C.c bound) (P595.hits l (markedReading C.x C.T) C.limitAt) ≤ ε + ε := by
      refine hS.hits_le hb ?_
      filter_upwards [h2, hbad] with j a b
      refine (measure_mono (?_ : (_ : Set (C.Ω × MosaicMarks)) ⊆ _ ∪ _)).trans ((measure_union_le _ _).trans (add_le_add a b))
      intro s hs'
      by_cases hc : s ∈ {z | ∃ h < H, markedReading C.x C.T z ∈ (univ : Set MarkedReading) ∧ C.finiteAt j z ∈ f h ⁻¹' Iio 1 ∧ z ∉ B h j}
      · obtain ⟨h, _, _, c1, c2⟩ := hc
        simp only [B, mem_ofPred_eq, not_not] at c2
        have c3 : slotOf C.b (place (code n h q k) 0 2) (C.finiteAt j s) < 1 := c1
        rw [C.slot_finite hF, entry_mark] at c3
        simp only [codeN_code, codeH_code] at c3
        have c4 : ¬ Settled n q k (C.scene j s).data (rule n h (C.raw j s)) := fun hc => by
          rw [ite_eq_left hc] at c3; exact lt_irrefl _ c3
        have c5 := mt (hB n _ _ (C.scene j s) hn1 c2.2) c4
        push Not at c5
        obtain ⟨S', d1, d2⟩ := c5
        exact Or.inr ⟨c2.1, _, S', Scene.Certified.mono hn0 c2.2, Scene.Certified.mono hn0 d1, d2⟩
      · exact Or.inl ⟨hs', hc⟩
    calc _ ≤ C.law.restrict (stableChartEvent C.x.primary C.c bound)
          ((P H \ P595.hits l (markedReading C.x C.T) C.limitAt) ∪ P595.hits l (markedReading C.x C.T) C.limitAt) := by
          refine measure_mono fun s hs => ?_
          by_cases hl : s ∈ P595.hits l (markedReading C.x C.T) C.limitAt
          · exact Or.inr hl
          · exact Or.inl ⟨hs, hl⟩
      _ ≤ ε + (ε + ε) := (measure_union_le _ _).trans (add_le_add h1 h3)
      _ = (3 : ℕ) * ε := by push_cast; ring
  have hm : Monotone P := fun a b hab s ⟨h, h1, h2⟩ => ⟨h, h1.trans_le hab, h2⟩
  have hU : C.law.restrict (stableChartEvent C.x.primary C.c bound) (⋃ H, P H) ≤ (3 : ℕ) * ε := by
    rw [hm.measure_iUnion]
    exact iSup_le hP
  rw [ae_iff] at hh
  refine (measure_mono (?_ : _ ⊆ _ ∪ ⋃ H, P H)).trans ((measure_union_le _ _).trans ((add_le_add hh.le hU).trans_eq (zero_add _)))
  intro s hs'
  by_cases ha : s ∈ C.Protects (Zone q k) → ∀ n, ∃ h, C.sight s ∈ see n h
  · refine Or.inr ?_
    simp only [mem_ofPred_eq, Classical.not_imp, not_exists] at hs'
    obtain ⟨h, hh'⟩ := ha hs'.1 n
    refine mem_iUnion.2 ⟨h + 1, h, Nat.lt_succ_self h, ⟨hs'.1, hh'⟩, mem_univ _, ?_⟩
    have h1 := hs'.2 (code n h q k)
    have h2 : ¬ 1/2 < ((C.sight s).2.1 (place (code n h q k) 0 2)).2.2.2 := fun hc =>
      h1 ⟨⟨hg, by simp, by simp⟩, by simpa using hh', hc⟩
    exact (not_lt.1 h2).trans_lt (by simp)
  · exact Or.inl ha

end Case
end CriticalFK.P1856
