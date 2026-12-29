import CriticalFK.P1856Settle

/-! P1856: the slots of the payload on a surface. `below`, `above`: a visible test is squeezed between costs of the surface. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1856
open I01 P705

section Secure
variable {Z R X : Type} [MeasurableSpace Z] [MeasurableSpace R] [TopologicalSpace X]
  {ν : Measure Z} {E : ℕ → Set Z} {S : Set Z} {r : Z → R} {G : ℕ → Z → X} {F : Z → X}

theorem secure_void {V : Set Z} (hV : V = ∅) (B : ℕ → Set Z) : P595.Secure ν E S r G F V B := fun ε _ =>
  ⟨∅, ∅, .empty, isOpen_empty, by simp [hV], by simp⟩

theorem secure_open {V : Set Z} {O : Set X} (hO : IsOpen O) (h : ∀ z ∈ V, F z ∈ O) :
    P595.Secure ν E S r G F V fun j => {z | G j z ∉ O} := fun ε _ => by
  refine ⟨univ, O, .univ, hO, ?_, Eventually.of_forall fun j => ?_⟩
  · have : V \ {z | r z ∈ univ ∧ F z ∈ O} = ∅ := by
      ext z; simp only [Set.mem_sdiff, mem_ofPred_eq, mem_univ, true_and, mem_empty_iff_false, iff_false, not_and, not_not]
      exact h z
    rw [this]; simp
  · have : {z | r z ∈ univ ∧ G j z ∈ O} ∩ {z | G j z ∉ O} = ∅ := by
      ext z; simp only [mem_inter_iff, mem_ofPred_eq, mem_univ, true_and, mem_empty_iff_false, iff_false, not_and, not_not]
      exact id
    rw [this]; simp

end Secure

/-- The rules `see` and `rule` find all places of the block. -/
structure Finds (see : ℕ → ℕ → Set (LocalSignature × BlockPayload)) (rule : ℕ → ℕ → Data × BlockSeeds → List Entry) : Prop where
  seeBorel : ∀ n h, MeasurableSet (see n h)
  ruleBorel : ∀ n h, Measurable (rule n h)
  units : ∀ r : ℝ, 0 < r → ∀ n h σ u, (convertSignature r σ,convertPayload r u) ∈ see n h ↔ (σ,u) ∈ see n h
  hint : ∀ (C : Case) (Z : Set ℂ), IsCompact Z → ∀ᵐ s ∂allChartMeasure C.x.primary C.c, s ∈ C.Protects Z → ∀ n, ∃ h, C.sight s ∈ see n h
  right : ∀ (C : Case) (Z : Set ℂ), IsCompact Z → ∀ n h bound, C.Secure bound {s | s ∈ C.Protects Z ∧ C.sight s ∈ see n h}
    fun j => {s | ¬ (C.scene j s).Located (1 / (n + 1)) Z (fun _ _ => True) (rule n h (C.raw j s))}

theorem finds_of (h : Locates fun _ _ _ _ => True) : ∃ see rule, Finds see rule := by
  obtain ⟨see, rule, h1, h2, h3, h4⟩ := h
  exact ⟨see, rule, h1, h2, h3, fun C Z hZ => (h4 C Z hZ).1, fun C Z hZ => (h4 C Z hZ).2⟩

/-- The place in the payload. -/
def place (m l r : ℕ) : ℕ := Nat.pair m (Nat.pair l r)

/-- What signature and payload say: hint and mark of the test m are right, and m is a copy of the test q with buffer k. -/
def visible (see : ℕ → ℕ → Set (LocalSignature × BlockPayload)) (q k m : ℕ) : Set (LocalSignature × BlockPayload) :=
  {v | (Good q k ∧ codeQ m = q ∧ codeK m = k) ∧ v ∈ see (codeN m) (codeH m) ∧ 1/2 < (v.2.1 (place m 0 2)).2.2.2}

/-- The number in one slot of the joint reading of a chart. -/
def slotOf {c : FiniteChartCode} (b : Fin c.blocks) (i : ℕ) (X : BlockJoint c) : ℝ≥0∞ := ((X.2.1 b).2.1 i).2.2.2

theorem slotOf_continuous {c : FiniteChartCode} (b : Fin c.blocks) (i : ℕ) : Continuous (slotOf b i) := by
  have h1 : Continuous fun X : BlockJoint c => X.2.1 b := (continuous_apply b).comp continuous_snd.fst
  have h2 : Continuous fun X : BlockJoint c => (X.2.1 b).2.1 i := (continuous_apply _).comp h1.snd.fst
  exact h2.snd.snd.snd

namespace Case
variable (C : Case) {see : ℕ → ℕ → Set (LocalSignature × BlockPayload)} {rule : ℕ → ℕ → Data × BlockSeeds → List Entry}

abbrev finiteAt (j : ℕ) (s : C.Ω × MosaicMarks) : BlockJoint C.c := finiteJointAt C.x.primary C.F C.c j s
abbrev limitAt (s : C.Ω × MosaicMarks) : BlockJoint C.c := limitJointAt C.x.primary C.L C.c s

/-- The limit samples where the test m is a visible copy of (q, k). -/
def Seen (see : ℕ → ℕ → Set (LocalSignature × BlockPayload)) (q k m : ℕ) : Set (C.Ω × MosaicMarks) :=
  {s | s ∈ C.Protects (Zone q k) ∧ C.sight s ∈ visible see q k m}

theorem slot_limit (i : ℕ) (s : C.Ω × MosaicMarks) : slotOf C.b i (C.limitAt s) = ((C.sight s).2.1 i).2.2.2 := rfl

/-- The slots at finite size. -/
theorem slot_finite (hF : C.F = stageReaders (reading rule) C.T) (m l r j : ℕ) (s : C.Ω × MosaicMarks) :
    slotOf C.b (place m l r) (C.finiteAt j s) = entryOf (fun a => C.T.passage a j,fun a => C.T.length a j) m l r
      (C.scene j s).data (rule (codeN m) (codeH m) (C.raw j s)) := by
  have h : slotOf C.b (place m l r) (C.finiteAt j s) =
      C.F j C.c C.b (actualBlockAtom C.c C.b (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2,
        actualBlockSeeds C.c C.b (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2) (place m l r) := rfl
  rw [h, hF]
  have h2 : (place m l r).unpair.1 = m := by simp [place]
  have h3 : (place m l r).unpair.2.unpair.1 = l := by simp [place]
  have h4 : (place m l r).unpair.2.unpair.2 = r := by simp [place]
  simp only [stageReaders, reading, readBlock, h2, h3, h4]
  rfl

/-- Where a test can be seen, the actual scene is a candidate, for large sizes. -/
theorem candidate (hs : C.Settles) (hf : Finds see rule) {q k : ℕ} (hg : Good q k) (n h bound : ℕ) :
    C.Secure bound {s | s ∈ C.Protects (Zone q k) ∧ C.sight s ∈ see n h} fun j => {s | ¬ (s ∈ C.Protects (Zone q k) ∧
      C.scene j s ∈ Candidates n q k (C.scene j s).data (rule n h (C.raw j s)))} := by
  have h1 := (hs (Zone q k) (zone_compact hg) (1 / ((n : ℝ) + 1)) (by positivity) bound).mono
    (V' := {s | s ∈ C.Protects (Zone q k) ∧ C.sight s ∈ see n h}) (fun s hs => hs.1) fun j => subset_rfl
  refine (h1.union (hf.right C (Zone q k) (zone_compact hg) n h bound)).mono subset_rfl fun j s hs => ?_
  by_contra hn
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hn
  exact hs ⟨hn.1.1, ⟨hn.1.2.1, rfl, hn.1.2.2.1, hn.1.2.2.2, hn.2⟩⟩

/-- A visible test costs at most as much as some test of the surface which contains the image of q. -/
theorem below_secure (hF : C.F = stageReaders (reading rule) C.T) (hs : C.Settles) (hf : Finds see rule) (q k m l : ℕ) (e : Bool)
    (bound : ℕ) : ∃ q' k', TestInto C.z C.a (testCode q) (testCode q') ∧ C.Secure bound (C.Seen see q k m) fun j =>
      {s | P595.side e (surfaceValues C.g C.x C.T j s.1 l q' k') < slotOf C.b (place m l (if e then 1 else 0)) (C.finiteAt j s)} := by
  obtain ⟨q', k', h1, h2⟩ := C.below q (4*k+3)
  refine ⟨q', k', h1, ?_⟩
  by_cases hm : Good q k ∧ codeQ m = q ∧ codeK m = k
  · obtain ⟨hg, hq, hk⟩ := hm
    refine (C.candidate hs hf hg (codeN m) (codeH m) bound).mono (fun s hs => ⟨hs.1, hs.2.2.1⟩) fun j s hs hn => ?_
    rw [mem_ofPred_eq] at hs
    refine absurd hs (not_lt.2 ?_)
    rw [C.slot_finite hF]
    have hmc : m = code (codeN m) (codeH m) q k := by rw [← hq, ← hk]; simp [code, codeN, codeH, codeQ, codeK]
    have h3 := entry_le hn.2 (fun a => C.T.passage a j,fun a => C.T.length a j) (codeH m) l e
    rw [← hmc] at h3
    refine h3.trans ?_
    have h4 := h2 j s l e
    unfold unitOf at h4
    exact h4
  · refine secure_void (eq_empty_of_forall_notMem fun s hs => hm hs.2.1) _

/-- A visible test with a small buffer costs at least as much as any given test of the surface which contains the image of q. -/
theorem above_secure (hF : C.F = stageReaders (reading rule) C.T) (hs : C.Settles) (hf : Finds see rule) {q q' : ℕ}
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
    refine (((C.candidate hs hf hg (codeN m) (codeH m) bound).mono (V' := C.Seen see q k m) (fun s hs => ⟨hs.1, hs.2.2.1⟩)
      fun j => subset_rfl).union h2).mono subset_rfl fun j s hs => ?_
    by_contra hn
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hn
    rw [mem_ofPred_eq] at hs
    refine absurd hs (not_lt.2 ?_)
    have hmc : m = code (codeN m) (codeH m) q k := by rw [← hq, ← hk']; simp [code, codeN, codeH, codeQ, codeK]
    have h3 := hn.2
    rw [C.slot_finite hF, hmc, entry_mark, ← hmc] at h3
    have hB : Settled (codeN m) q k (C.scene j s).data (rule (codeN m) (codeH m) (C.raw j s)) := by
      by_contra hB
      rw [ite_eq_right hB] at h3
      exact absurd h3 (by simp)
    have h4 := le_entry hn.1.2 hB (fun a => C.T.passage a j,fun a => C.T.length a j) (codeH m) l e
    rw [← hmc] at h4
    rw [C.slot_finite hF]
    refine le_trans ?_ h4
    have h5 := h1 (2*k+1) (by omega) k' j s l e
    unfold unitOf at h5
    exact h5
  · refine secure_void (eq_empty_of_forall_notMem fun s hs => hm hs.2.1) _

end Case
end CriticalFK.P1856
