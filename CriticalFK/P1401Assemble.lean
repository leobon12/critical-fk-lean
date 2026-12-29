import CriticalFK.P1401Ref
import CriticalFK.P1401Mix

/-! P1401: stage 4 costs at most stage 3 plus the mean over the levels of the conditional cost of
the marks and fillings in the helper window. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set InformationTheory
open scoped Classical ENNReal
namespace CriticalFK.P1401
open I01 F14 S19 P577

instance : DiscreteMeasurableSpace (Prior × Fill) := prod_discrete
instance : DiscreteMeasurableSpace (Head × Fill) := prod_discrete
instance : DiscreteMeasurableSpace (ℤ × Prior) := prod_discrete
instance : DiscreteMeasurableSpace ((ℤ × Prior) × Fill) := prod_discrete

variable {c : S20.ScaleParameters} {buffers : S19.Buffers}
  {s : ℕ → S20.LargeParameters} {interval : ℕ → ℕ}

/-- The two reveals at level `i`. -/
def priorLevel (c : S20.ScaleParameters) (s : S20.LargeParameters) (e : PassageCase)
    (a : Fin c.moment) (i : ℤ) (z : HelperSample × (Fin c.moment → ℤ)) : Prior :=
  priorAt e a z.2 (testGrid c s) (levelTime c s i) (levelPerimeter c s i) z.1
def fillLevel (c : S20.ScaleParameters) (s : S20.LargeParameters) (e : PassageCase)
    (a : Fin c.moment) (i : ℤ) (z : HelperSample × (Fin c.moment → ℤ)) : Fill :=
  fillAt e a z.2 (testGrid c s) (levelTime c s i) (levelPerimeter c s i) z.1

/-- Conditional cost of the helper contents at level `i`. -/
def cost (Λ : Measure (HelperSample × (Fin c.moment → ℤ))) (s : S20.LargeParameters)
    (e : PassageCase) (a : Fin c.moment) (i : ℤ) : ℝ≥0∞ :=
  klDiv (Λ.map fun z => (priorLevel c s e a i z, fillLevel c s e a i z))
    (Λ.map (priorLevel c s e a i) ⊗ₘ rawFill)

def readLevel (c : S20.ScaleParameters) (s : S20.LargeParameters) (e : PassageCase)
    (a : Fin c.moment) (w : ℤ × HelperSample × (Fin c.moment → ℤ)) : PaddedRecord :=
  if Mask e a w.2.2 (levelTime c s w.1) (levelPerimeter c s w.1) (testGrid c s) w.2.1 then
    some (w.1, record e a w.2.2 (levelTime c s w.1) (levelPerimeter c s w.1) w.2.1) else none

theorem padded_ext {μ ν : Measure PaddedRecord} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ A : Set LocatedRecord, μ (some '' A) = ν (some '' A)) : μ = ν := by
  refine Measure.ext_of_singleton fun z => ?_
  cases z with
  | some z => simpa using h {z}
  | none =>
    have e1 : ({none} : Set PaddedRecord) = (some '' univ)ᶜ := by
      ext z; cases z <;> simp
    rw [e1, prob_compl_eq_one_sub .of_discrete, prob_compl_eq_one_sub .of_discrete, h]

theorem Q_image (hf : PersistentFailure c buffers s interval) (e : PassageCase) (a : Fin c.moment)
    (n : ℕ) (hL : (S20.logLevels c (s n)).Nonempty) :
    Q c buffers s interval e a n = ((S20.uniformOn (S20.logLevels c (s n))).prod
      (S20.liftedLaw c (helperExperiment c buffers s interval) n)).map (readLevel c (s n) e a) := by
  have i1 := Q_probability hf e a n
  have i2 := actual_lift_probability hf n
  have i3 := P395.uniformOn_prob hL
  have i4 := P397.map_probability (μ := (S20.uniformOn (S20.logLevels c (s n))).prod
      (S20.liftedLaw c (helperExperiment c buffers s interval) n))
      (measurable_of_countable (readLevel c (s n) e a)).aemeasurable
  refine padded_ext fun A => ?_
  rw [Q, pad_some, averageLaw_apply, Measure.map_apply (measurable_of_countable _) .of_discrete,
    Measure.prod_apply .of_discrete, S20.uniformOn, lintegral_smul_measure,
    lintegral_finsetSum_measure, smul_eq_mul, div_eq_mul_inv, mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_dirac, Measure.restrict_apply .of_discrete, liftedRecords,
    Measure.map_apply (measurable_of_countable _) .of_discrete, Measure.restrict_apply .of_discrete]
  congr 1
  ext z
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
  unfold readLevel
  by_cases hm : Mask e a z.2 (levelTime c (s n) i) (levelPerimeter c (s n) i) (testGrid c (s n)) z.1
  · rw [ite_eq_left hm, (Option.some_injective _).mem_set_image]
    exact ⟨fun h => h.1.1,fun h => ⟨⟨h,hm.2⟩,hm.1⟩⟩
  · rw [ite_eq_right hm]
    refine iff_of_false (fun h => hm ⟨h.2,h.1.2⟩) ?_
    rintro ⟨q,-,h⟩; cases h

theorem split_inj : Function.Injective fun z : PaddedRecord => (headOf z, fillOf z) := by
  rintro (- | ⟨i,R⟩) (- | ⟨i',R'⟩) h
  · rfl
  · cases congrArg Prod.fst h
  · cases congrArg Prod.fst h
  · have h1 : (i, helperWords R) = (i', helperWords R') := Option.some.inj (congrArg Prod.fst h)
    have h2 : R.helper = R'.helper := congrArg Prod.snd h
    obtain ⟨B,A,o,q,di,H,ho,tg⟩ := R
    obtain ⟨B',A',o',q',di',H',ho',tg'⟩ := R'
    simp only [helperWords, mainContents, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,-,rfl⟩ := h1
    subst h2; rfl

theorem stage_bound (hf : PersistentFailure c buffers s interval) (e : PassageCase)
    (a : Fin c.moment) (n : ℕ) (hL : (S20.logLevels c (s n)).Nonempty) :
    stageEntropy 4 c buffers s interval e a n ≤ stageEntropy 3 c buffers s interval e a n +
      (∑ i ∈ S20.logLevels c (s n),
        cost (S20.liftedLaw c (helperExperiment c buffers s interval) n) (s n) e a i) /
          ((S20.logLevels c (s n)).card : ℝ≥0∞) := by
  have i1 := Q_probability hf e a n
  have i2 := P_probability c s e n
  have i3 := actual_lift_probability hf n
  have i4 := P395.uniformOn_prob hL
  have hQ := Q_image hf e a n hL
  have hP := reference_cond c s e n
  set Λ := S20.liftedLaw c (helperExperiment c buffers s interval) n
  set L := S20.logLevels c (s n)
  set q := Q c buffers s interval e a n
  set p := P c s e n
  let φ : PaddedRecord → Head × Fill := fun z => (headOf z, fillOf z)
  have hc : ∀ {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
      [Countable A] [DiscreteMeasurableSpace A] [Countable B] [DiscreteMeasurableSpace B]
      (μ : Measure A) (f : A → B) (g : B → C), (μ.map f).map g = μ.map fun x => g (f x) :=
    fun μ f g => Measure.map_map (measurable_of_countable _) (measurable_of_countable _)
  -- the full record is recovered from the head and the helper block
  have h1 : stageEntropy 4 c buffers s interval e a n ≤ klDiv (q.map φ) (p.map φ) := by
    let ψ : Head × Fill → CodedRecord := fun w => stageRead 4 (Function.invFun φ w)
    have hψ : ∀ z, ψ (φ z) = stageRead 4 z := fun z =>
      congrArg (stageRead 4) (Function.leftInverse_invFun split_inj z)
    have i5 := P397.map_probability (μ := q) (measurable_of_countable φ).aemeasurable
    have i6 := P397.map_probability (μ := p) (measurable_of_countable φ).aemeasurable
    have h := klDiv_map_le (q.map φ) (p.map φ) (g := ψ) (measurable_of_countable _)
    rw [hc, hc, show (fun z => ψ (φ z)) = stageRead 4 from funext hψ] at h
    exact h
  have hf1 : ∀ μ : Measure PaddedRecord, (μ.map φ).map Prod.fst = μ.map headOf := fun μ => hc _ _ _
  have h2 : klDiv (q.map φ) (p.map φ) = klDiv (q.map headOf) (p.map headOf) +
      klDiv (q.map φ) (q.map headOf ⊗ₘ headFill) := by
    have i5 := P397.map_probability (μ := q) (measurable_of_countable φ).aemeasurable
    have i6 := P397.map_probability (μ := p) (measurable_of_countable φ).aemeasurable
    have h := chain_step (q.map φ) (p.map φ) headFill (by rw [hf1]; exact hP)
    rwa [hf1, hf1] at h
  have h3 : klDiv (q.map headOf) (p.map headOf) ≤ stageEntropy 3 c buffers s interval e a n := by
    let ψ : CodedRecord → Head := fun w => w.bind fun w =>
      (countableDecode w.2 : Option HelperWords).map (Prod.mk w.1)
    have hψ : ∀ z, ψ (stageRead 3 z) = headOf z := by
      rintro (- | z)
      · rfl
      · simp [ψ, stageRead, stageCode, countableDecode_code, headOf]
    have i5 := P397.map_probability (μ := q) (measurable_of_countable (stageRead 3)).aemeasurable
    have i6 := P397.map_probability (μ := p) (measurable_of_countable (stageRead 3)).aemeasurable
    have h := klDiv_map_le (q.map (stageRead 3)) (p.map (stageRead 3)) (g := ψ)
      (measurable_of_countable _)
    rw [hc, hc, show (fun z => ψ (stageRead 3 z)) = headOf from funext hψ] at h
    exact h
  have h4 : klDiv (q.map φ) (q.map headOf ⊗ₘ headFill) ≤
      (∑ i ∈ L, cost Λ (s n) e a i) / (L.card : ℝ≥0∞) := by
    refine le_trans ?_ (mixture Λ L hL (priorLevel c (s n) e a) (fillLevel c (s n) e a) rawFill)
    let f : ℤ × Prior → Head := fun w => Option.map (Prod.mk w.1) w.2
    have g1 : ∀ w, headOf (readLevel c (s n) e a w) = f (w.1, priorLevel c (s n) e a w.1 w.2) := by
      intro w
      unfold readLevel priorLevel priorAt
      split_ifs <;> rfl
    have g2 : ∀ w, fillOf (readLevel c (s n) e a w) = fillLevel c (s n) e a w.1 w.2 := by
      intro w
      unfold readLevel fillLevel fillAt
      split_ifs <;> rfl
    have e1 : q.map φ = (((S20.uniformOn L).prod Λ).map fun w =>
        ((w.1, priorLevel c (s n) e a w.1 w.2), fillLevel c (s n) e a w.1 w.2)).map
          (Prod.map f id) := by
      rw [hQ, hc, hc]
      congr 1
      funext w
      exact Prod.ext (g1 w) (g2 w)
    have i5 := P397.map_probability (μ := (S20.uniformOn L).prod Λ) (measurable_of_countable
      fun w => (w.1, priorLevel c (s n) e a w.1 w.2)).aemeasurable
    have i6 := P397.map_probability (μ := (S20.uniformOn L).prod Λ) (measurable_of_countable
      fun w => ((w.1, priorLevel c (s n) e a w.1 w.2), fillLevel c (s n) e a w.1 w.2)).aemeasurable
    have e2 : q.map headOf ⊗ₘ headFill = ((((S20.uniformOn L).prod Λ).map fun w =>
        (w.1, priorLevel c (s n) e a w.1 w.2)) ⊗ₘ rawFill.comap Prod.snd measurable_snd).map
          (Prod.map f id) := by
      rw [push_kernel _ (rawFill.comap Prod.snd measurable_snd) f headFill, hQ, hc, hc]
      · congr 1
        congr 1
        funext w
        exact g1 w
      · rintro ⟨i,x⟩
        change rawFill x = rawFill (Option.map Prod.snd (Option.map (Prod.mk i) x))
        rw [Option.map_map]
        congr 1
        cases x <;> rfl
    rw [e1, e2]
    exact klDiv_map_le _ _ (measurable_of_countable _)
  exact h1.trans (h2.le.trans (add_le_add h3 h4))

end CriticalFK.P1401
