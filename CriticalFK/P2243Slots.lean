import CriticalFK.P2243Reader
import CriticalFK.P1856Limit

/-! P2243, Way B: the slots of the payload on a surface, for the reader with a head (after `P1856Squeeze`, `P1856Finer`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2243
open I01 P705 P1856

section
variable (C : Case) {see : ℕ → ℕ → Set (LocalSignature × BlockPayload)} {rule : ℕ → ℕ → Data × BlockSeeds → List Entry} {read : Data × BlockSeeds → ℕ}

/-- The slots at finite size. -/
theorem slot_finite (hF : C.F = stageReaders (reading read rule) C.T) (m l r j : ℕ) (s : C.Ω × MosaicMarks) :
    slotOf C.b (place m l r) (C.finiteAt j s) = entryOf (fun a => C.T.passage a j,fun a => C.T.length a j) m l r
      (C.scene j s).data (read (C.raw j s)) (rule (codeN m) (codeH m) (C.raw j s)) := by
  have h : slotOf C.b (place m l r) (C.finiteAt j s) =
      C.F j C.c C.b (actualBlockAtom C.c C.b (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2,
        actualBlockSeeds C.c C.b (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2) (place m l r) := rfl
  rw [h, hF]
  have h2 : (place m l r).unpair.1 = m := by simp [place]
  have h3 : (place m l r).unpair.2.unpair.1 = l := by simp [place]
  have h4 : (place m l r).unpair.2.unpair.2 = r := by simp [place]
  simp only [stageReaders, reading, readBlock, h2, h3, h4]
  rfl

theorem reads_secure (hr : Reads read C) (V : Set (C.Ω × MosaicMarks)) (bound : ℕ) :
    C.Secure bound V fun j => {s | read (C.raw j s) ≠ P2052.head (C.scene j s)} := fun ε hε =>
  ⟨univ, univ, .univ, isOpen_univ, by simp, (hr bound ε hε).mono fun j hj => (measure_mono inter_subset_right).trans hj⟩

/-- Where a test can be seen, the actual scene is a candidate, for large sizes. -/
theorem candidate (hs : C.Settles) (hc : Shuts C) (hr : Reads read C) (hf : Finds see rule) {q k : ℕ} (hg : Good q k) (n h bound : ℕ) :
    C.Secure bound {s | s ∈ C.Protects (Zone q k) ∧ C.sight s ∈ see n h} fun j => {s | ¬ (s ∈ C.Protects (Zone q k) ∧
      C.scene j s ∈ Candidates n q k (C.scene j s).data (read (C.raw j s)) (rule n h (C.raw j s)))} := by
  have h1 := (hs (Zone q k) (zone_compact hg) (1 / ((n : ℝ) + 1)) (by positivity) bound).mono
    (V' := {s | s ∈ C.Protects (Zone q k) ∧ C.sight s ∈ see n h}) (fun s hs => hs.1) fun j => subset_rfl
  have h2 := (closed_secure hs hc (zone_compact hg) bound).mono (V' := {s | s ∈ C.Protects (Zone q k) ∧ C.sight s ∈ see n h}) (fun s hs => hs.1) fun j => subset_rfl
  refine (((h1.union (hf.right C (Zone q k) (zone_compact hg) n h bound)).union (reads_secure C hr _ bound)).union h2).mono subset_rfl fun j s hs => ?_
  by_contra hn
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hn
  exact hs ⟨hn.1.1.1.1, ⟨hn.1.1.1.2.1, rfl, hn.1.1.1.2.2.1, hn.1.1.1.2.2.2, hn.1.1.2⟩, hn.1.2.symm, hn.2⟩

/-- A visible test costs at most as much as some test of the surface which contains the image of q. -/
theorem below_secure (hF : C.F = stageReaders (reading read rule) C.T) (hs : C.Settles) (hc : Shuts C) (hr : Reads read C) (hf : Finds see rule) (q k m l : ℕ) (e : Bool)
    (bound : ℕ) : ∃ q' k', TestInto C.z C.a (testCode q) (testCode q') ∧ C.Secure bound (C.Seen see q k m) fun j =>
      {s | P595.side e (surfaceValues C.g C.x C.T j s.1 l q' k') < slotOf C.b (place m l (if e then 1 else 0)) (C.finiteAt j s)} := by
  obtain ⟨q', k', h1, h2⟩ := C.below q (4*k+3)
  refine ⟨q', k', h1, ?_⟩
  by_cases hm : Good q k ∧ codeQ m = q ∧ codeK m = k
  · obtain ⟨hg, hq, hk⟩ := hm
    refine (candidate C hs hc hr hf hg (codeN m) (codeH m) bound).mono (fun s hs => ⟨hs.1, hs.2.2.1⟩) fun j s hs hn => ?_
    rw [mem_ofPred_eq] at hs
    refine absurd hs (not_lt.2 ?_)
    rw [slot_finite C hF]
    have hmc : m = code (codeN m) (codeH m) q k := by rw [← hq, ← hk]; simp [code, codeN, codeH, codeQ, codeK]
    have h3 := entry_le hn.2 (fun a => C.T.passage a j,fun a => C.T.length a j) (codeH m) l e
    rw [← hmc] at h3
    refine h3.trans ?_
    have h4 := h2 j s l e
    unfold unitOf at h4
    exact h4
  · refine secure_void (eq_empty_of_forall_notMem fun s hs => hm hs.2.1) _

/-- A visible test with a small buffer costs at least as much as any given test of the surface which contains the image of q. -/
theorem above_secure (hF : C.F = stageReaders (reading read rule) C.T) (hs : C.Settles) (hc : Shuts C) (hr : Reads read C) (hf : Finds see rule) {q q' : ℕ}
    (h : TestInto C.z C.a (testCode q) (testCode q')) (k' l : ℕ) (e : Bool) (bound : ℕ) : ∃ k₁, ∀ k ≥ k₁, ∀ m,
      C.Secure bound (C.Seen see q k m) fun j =>
        {s | slotOf C.b (place m l (if e then 1 else 0)) (C.finiteAt j s) < P595.side e (surfaceValues C.g C.x C.T j s.1 l q' k')} := by
  obtain ⟨k₁, h1⟩ := C.above h
  refine ⟨k₁, fun k hk m => ?_⟩
  by_cases hm : Good q k ∧ codeQ m = q ∧ codeK m = k
  · obtain ⟨hg, hq, hk'⟩ := hm
    have hO : IsOpen {X : BlockJoint C.c | 1/2 < slotOf C.b (place m 0 2) X} :=
      isOpen_Ioi.preimage (slotOf_continuous C.b (place m 0 2))
    have h2 : C.Secure bound (C.Seen see q k m) fun j =>
        {s | C.finiteAt j s ∉ {X : BlockJoint C.c | 1/2 < slotOf C.b (place m 0 2) X}} := secure_open hO fun s hs => hs.2.2.2
    refine (((candidate C hs hc hr hf hg (codeN m) (codeH m) bound).mono (V' := C.Seen see q k m) (fun s hs => ⟨hs.1, hs.2.2.1⟩)
      fun j => subset_rfl).union h2).mono subset_rfl fun j s hs => ?_
    by_contra hn
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hn
    rw [mem_ofPred_eq] at hs
    refine absurd hs (not_lt.2 ?_)
    have hmc : m = code (codeN m) (codeH m) q k := by rw [← hq, ← hk']; simp [code, codeN, codeH, codeQ, codeK]
    have h3 := hn.2
    rw [slot_finite C hF, hmc, entry_mark, ← hmc] at h3
    have hB : Settled (codeN m) q k (C.scene j s).data (read (C.raw j s)) (rule (codeN m) (codeH m) (C.raw j s)) := by
      by_contra hB
      rw [ite_eq_right hB] at h3
      exact absurd h3 (by simp)
    have h4 := le_entry hn.1.2 hB (fun a => C.T.passage a j,fun a => C.T.length a j) (codeH m) l e
    rw [← hmc] at h4
    rw [slot_finite C hF]
    refine le_trans ?_ h4
    have h5 := h1 (2*k+1) (by omega) k' j s l e
    unfold unitOf at h5
    exact h5
  · refine secure_void (eq_empty_of_forall_notMem fun s hs => hm hs.2.1) _

theorem stable (hF : C.F = stageReaders (reading read rule) C.T) (bound : ℕ) :
    P595.Stable C.law (finiteChartEvent C.x.primary C.c bound) (stableChartEvent C.x.primary C.c bound)
      (markedReading C.x C.T) C.finiteAt C.limitAt := by
  have h := C.blocks
  rw [hF] at h
  have h1 := P595.surface_stable h C.c bound
  rw [← hF] at h1
  exact h1

theorem finer (hF : C.F = stageReaders (reading read rule) C.T) (hE : P2052.ExactR C) (hs : C.Settles) (hc : Shuts C) (hr : Reads read C) (hT : ∀ e, Transfers e)
    (hf : Finds see rule) {q k : ℕ} (hk : 1 ≤ k) (hg : Good q k) (bound : ℕ) :
    ∀ᵐ s ∂C.law.restrict (stableChartEvent C.x.primary C.c bound), s ∈ C.Protects (Zone q k) →
      ∃ m, C.sight s ∈ visible see q k m := by
  have hS := stable C hF bound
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
      C.scene j s ∈ Candidates n q k (C.scene j s).data (read (C.raw j s)) (rule n h (C.raw j s)))}
  let P : ℕ → Set (C.Ω × MosaicMarks) := fun H =>
    {s | ∃ h < H, s ∈ V h ∧ markedReading C.x C.T s ∈ (univ : Set MarkedReading) ∧ C.limitAt s ∈ f h ⁻¹' Iio 1}
  have hP (H : ℕ) : C.law.restrict (stableChartEvent C.x.primary C.c bound) (P H) ≤ (3 : ℕ) * ε := by
    obtain ⟨l, hb, h1, h2⟩ := P595.boxes_of_secure (V := V) (B := B) (fun h => f h ⁻¹' Iio 1)
      (fun h => isOpen_Iio.preimage (slotOf_continuous _ _)) MeasurableSet.univ H (fun h _ => candidate C hs hc hr hf hg n h bound) ε hε
    have h3 : C.law.restrict (stableChartEvent C.x.primary C.c bound) (P595.hits l (markedReading C.x C.T) C.limitAt) ≤ ε + ε := by
      refine hS.hits_le hb ?_
      filter_upwards [h2, hbad] with j a b
      refine (measure_mono (?_ : (_ : Set (C.Ω × MosaicMarks)) ⊆ _ ∪ _)).trans ((measure_union_le _ _).trans (add_le_add a b))
      intro s hs'
      by_cases hc : s ∈ {z | ∃ h < H, markedReading C.x C.T z ∈ (univ : Set MarkedReading) ∧ C.finiteAt j z ∈ f h ⁻¹' Iio 1 ∧ z ∉ B h j}
      · obtain ⟨h, _, _, c1, c2⟩ := hc
        simp only [B, mem_ofPred_eq, not_not] at c2
        have c3 : slotOf C.b (place (code n h q k) 0 2) (C.finiteAt j s) < 1 := c1
        rw [slot_finite C hF, entry_mark] at c3
        simp only [codeN_code, codeH_code] at c3
        have c4 : ¬ Settled n q k (C.scene j s).data (read (C.raw j s)) (rule n h (C.raw j s)) := fun hc => by
          rw [ite_eq_left hc] at c3; exact lt_irrefl _ c3
        have c5 := mt (hB n _ _ _ (C.scene j s) hn1 c2.2) c4
        push Not at c5
        obtain ⟨S', d1, d2⟩ := c5
        exact Or.inr ⟨c2.1, _, S', Scene.Certified.mono hn0 c2.2.1, Scene.Certified.mono hn0 d1.1,
          fun h0 => d2 (h0 (c2.2.2.1.trans d1.2.1.symm) d1.2.2)⟩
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

end

end CriticalFK.P2243
