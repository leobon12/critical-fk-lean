import CriticalFK.P491RingFlagEquiv
import CriticalFK.P70CircleCoordinates

/-! Coordinates on the two interface segments at each slot of a central ring. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P491
open S48 S03 ST1 P70 P84

def ringParameter (b : Bool) (s : unitInterval) : unitInterval :=
  ⟨if b then 1 - s.val / 2 else s.val / 2, by
    obtain ⟨hs0,hs1⟩ := s.property
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith⟩

lemma ringParameter_continuous (b : Bool) : Continuous (ringParameter b) := by
  apply Continuous.subtype_mk
  cases b <;> dsimp [ringParameter] <;> fun_prop

lemma ringParameter_surjective :
    Function.Surjective (fun x : Bool × unitInterval => ringParameter x.1 x.2) := by
  intro s
  by_cases h : s.val ≤ 1/2
  · refine ⟨(false,⟨2*s.val,by constructor <;> linarith [s.property.1]⟩),?_⟩
    apply Subtype.ext; dsimp [ringParameter]; ring
  · refine ⟨(true,⟨2-2*s.val,by constructor <;> linarith [s.property.2]⟩),?_⟩
    apply Subtype.ext; dsimp [ringParameter]; ring

lemma ringParameter_eq (b c : Bool) (s r : unitInterval) :
    ringParameter b s = ringParameter c r ↔
      (b = c ∧ s = r) ∨ (s = 1 ∧ r = 1) := by
  obtain ⟨hs0,hs1⟩ := s.property
  obtain ⟨hr0,hr1⟩ := r.property
  cases b <;> cases c <;>
    simp only [ringParameter, Subtype.ext_iff, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, true_and, false_and, false_or, show ((1 : unitInterval) : ℝ) = 1 from rfl] <;>
    constructor
  all_goals intro h
  · left; linarith
  · rcases h with h | ⟨h,h'⟩ <;> linarith
  · constructor <;> linarith
  · obtain ⟨h,h'⟩ := h; linarith
  · constructor <;> linarith
  · obtain ⟨h,h'⟩ := h; linarith
  · left; linarith
  · rcases h with h | ⟨h,h'⟩ <;> linarith

lemma ringParameter_zero (b : Bool) (s : unitInterval) :
    ringParameter b s = 0 ↔ b = false ∧ s = 0 := by
  obtain ⟨hs0,hs1⟩ := s.property
  cases b <;>
    simp only [ringParameter, Subtype.ext_iff, Bool.true_eq_false, Bool.false_eq_true,
      ↓reduceIte, true_and, false_and, show ((0 : unitInterval) : ℝ) = 0 from rfl] <;>
    constructor <;> intro h <;> first | exact h.elim | linarith

lemma ringParameter_one (b : Bool) (s : unitInterval) :
    ringParameter b s = 1 ↔ b = true ∧ s = 0 := by
  obtain ⟨hs0,hs1⟩ := s.property
  cases b <;>
    simp only [ringParameter, Subtype.ext_iff, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, true_and, false_and, show ((0 : unitInterval) : ℝ) = 0 from rfl, show ((1 : unitInterval) : ℝ) = 1 from rfl] <;>
    constructor <;> intro h <;> first | exact h.elim | linarith

section
variable {D E B X : S08.Filling} {w : List Bool}
  {e : I01.FaceDart D.2 E.2 w.length ≃ DiskDart B.2}
  (he : IsJoin B (I01.faceFlip D.2 E.2) (I01.faceNext D.2 E.2 w)
    (I01.faceCrossed D.2 E.2) (.inl (.inr false)) e)
  {f : DiskDart B.2 → DiskDart X.2} (hf : DiskEmbedding B X f)
  (H : Frame X) (k : Fin w.length)

def ringSegment (a : (Fin w.length × Bool) × unitInterval) :
    LoopTrace (representative H.cap.sample.1) (centralLoop he hf H k) :=
  traceSegment _ _ (centralFlags he hf H k a.1,a.2)

lemma ringSegment_surjective : Function.Surjective (ringSegment he hf H k) := by
  intro z
  obtain ⟨⟨t,s⟩,rfl⟩ := traceSegment_surjective _ _ z
  refine ⟨((centralFlags he hf H k).symm t,s),?_⟩
  simp [ringSegment]

lemma ringSegment_continuous : Continuous (ringSegment he hf H k) := by
  apply (traceSegment_continuous _ _).comp
  exact (continuous_of_discreteTopology.comp continuous_fst).prodMk continuous_snd

lemma ringSegment_coordinate (i j : Fin w.length) (b c : Bool) (s r : unitInterval) :
    ringSegment he hf H k ((i,b),s) = ringSegment he hf H k ((j,c),r) ↔
      circleCoordinate i (ringParameter b s) = circleCoordinate j (ringParameter c r) := by
  have hm : 0 < w.length := Nat.zero_lt_of_lt k.isLt
  have inj : Function.Injective (fun x : Fin w.length × Bool => centralFlag he hf H x.1 x.2) := by
    intro x y h
    exact (centralFlags he hf H k).injective (Subtype.ext h)
  have hn (i : Fin w.length) : finiteSucc i = cyclicNext i := rfl
  have hs : ∀ i b, seam (representative H.cap.sample.1) (centralFlag he hf H i b) =
      centralFlag he hf H i (!b) := centralFlag_seam he hf H
  constructor
  · intro h
    have hh : flagInclusion (representative H.cap.sample.1).1.val (centralFlag he hf H i b)
        (segmentPoint (representative H.cap.sample.1).2 (centralFlag he hf H i b) s) =
      flagInclusion (representative H.cap.sample.1).1.val (centralFlag he hf H j c)
        (segmentPoint (representative H.cap.sample.1).2 (centralFlag he hf H j c) r) :=
      congrArg Subtype.val h
    obtain ⟨rfl,ht⟩ := (segment_fibers _ _ _ _ _).mp hh
    rcases ht with ht | ⟨rfl,ht⟩ | ⟨rfl,ht⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (inj ht)
      rfl
    · cases b with
      | true =>
        rw [centralFlag_link] at ht
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (inj ht)
        rw [(ringParameter_one true 0).mpr ⟨rfl,rfl⟩,
          (ringParameter_zero false 0).mpr ⟨rfl,rfl⟩]
        exact circleCoordinate_end i
      | false =>
        have hh := congrArg (across (representative H.cap.sample.1).1.val 1) ht
        rw [across_involutive] at hh
        cases c with
        | true =>
          rw [centralFlag_link] at hh
          obtain ⟨rfl,_⟩ := Prod.mk.inj (inj hh)
          rw [(ringParameter_one true 0).mpr ⟨rfl,rfl⟩,
            (ringParameter_zero false 0).mpr ⟨rfl,rfl⟩]
          exact (circleCoordinate_end j).symm
        | false =>
          have hbit := congrArg Prod.snd ht
          have hi := centralFlag_bits he hf H i j false false
          rw [across_bit] at hbit
          simp only [Bool.xor_false] at hi
          rw [hi] at hbit
          exact ((Bool.not_eq_self _).mp hbit).elim
    · rw [hs] at ht
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (inj ht)
      congr 1
      apply (ringParameter_eq _ _ _ _).mpr
      exact Or.inr ⟨rfl,rfl⟩
  · intro h
    apply Subtype.ext
    apply (segment_fibers _ _ _ _ _).mpr
    rcases circleCoordinate_fibers hm i j _ _ h with ⟨rfl,hp⟩ | ⟨hs,hr,rfl⟩ | ⟨hs,hr,rfl⟩
    · rcases (ringParameter_eq b c s r).mp hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨rfl,Or.inl rfl⟩
      · refine ⟨rfl,?_⟩
        cases b <;> cases c
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨rfl,centralFlag_seam he hf H i false⟩)
        · exact Or.inr (Or.inr ⟨rfl,centralFlag_seam he hf H i true⟩)
        · exact Or.inl rfl
    · obtain ⟨rfl,rfl⟩ := (ringParameter_one b s).mp hs
      obtain ⟨rfl,rfl⟩ := (ringParameter_zero c r).mp hr
      exact ⟨rfl,Or.inr (Or.inl ⟨rfl,centralFlag_link he hf H i⟩)⟩
    · obtain ⟨rfl,rfl⟩ := (ringParameter_zero b s).mp hs
      obtain ⟨rfl,rfl⟩ := (ringParameter_one c r).mp hr
      refine ⟨rfl,Or.inr (Or.inl ⟨rfl,?_⟩)⟩
      change across _ 1 (centralFlag he hf H (finiteSucc j) false) = centralFlag he hf H j true
      rw [hn,← centralFlag_link he hf H j,across_involutive]

end
end CriticalFK.P491
