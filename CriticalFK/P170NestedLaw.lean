import CriticalFK.P170Graph
import Mathlib.MeasureTheory.Constructions.Projective

/-! P170: the soup description determines the law of the nested ensemble. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P170
open S08 ST3

/-- The clauses of `SoupNestedLaw` for the joint law of the construction. -/
structure Built (κ : ℝ) (U : Set ST3.Sphere) (P : Measure NestingSample) : Prop where
  prob : IsProbabilityMeasure P
  soup : ∀ n (f : Loop → ℝ≥0∞), Measurable f → ∀ A : Set (Fin n → Stage), MeasurableSet A →
      (∫⁻ ω in pastEvent n A, expNeg (loopSum (ω.1 n).1 f) ∂P) =
      ∫⁻ ω in pastEvent n A, expNeg (ENNReal.ofReal (centralCharge κ) * brownianLoopIntegral
          (stageDomain U ω.1 n) (fun η => 1 - expNeg (f η))) ∂P
  good : ∀ᵐ ω ∂P, (∀ n, IsOuterBoundaryCollection (ω.1 n).1 (ω.1 n).2 ∧ (ω.1 n).2.IsSimpleDisjoint ∧
      ∀ i : Occurrence (ω.1 n).2, (occurrenceLoop i).trace ⊆ stageDomain U ω.1 n) ∧
      IsAllGenerations ω.1 ω.2 ∧ ω.2.IsSimpleDisjoint

theorem nested_iff (κ : ℝ) (U : Set ST3.Sphere) (ν : Measure LoopCollection) :
    SoupNestedLaw κ U ν ↔ ∃ P, Built κ U P ∧ P.map Prod.snd = ν :=
  ⟨fun ⟨P, h1, h2, h3, h4⟩ => ⟨P, ⟨h1, h3, h4⟩, h2⟩, fun ⟨P, h, h2⟩ => ⟨P, h.prob, h2, h.soup, h.good⟩⟩

/-- The conditional intensity is a measurable function of the past. -/
theorem past_intensity (κ : ℝ) (U : Set ST3.Sphere) (n : ℕ) {f : Loop → ℝ≥0∞} (hf : Measurable f) :
    ∃ Ψ : (Fin n → Stage) → ℝ≥0∞, Measurable Ψ ∧ ∀ ω : NestingSample, (∀ k, (ω.1 k).2.IsSimpleDisjoint) →
      expNeg (ENNReal.ofReal (centralCharge κ) * brownianLoopIntegral (stageDomain U ω.1 n) f) = Ψ (past n ω) := by
  cases n with
  | zero => exact ⟨fun _ => expNeg (ENNReal.ofReal (centralCharge κ) * brownianLoopIntegral U f), measurable_const, fun ω _ => rfl⟩
  | succ n =>
    obtain ⟨Φ, hΦ, h⟩ := measurable_domIntegral hf
    refine ⟨fun x => expNeg (ENNReal.ofReal (centralCharge κ) * Φ (x (Fin.last n)).2),
      measurable_expNeg.comp ((hΦ.comp (measurable_snd.comp (measurable_pi_apply _))).const_mul _), fun ω hω => ?_⟩
    have e : stageDomain U ω.1 (n + 1) = dom (ω.1 n).2 := rfl
    rw [e, h _ (hω n)]
    rfl

variable {κ : ℝ} {U : Set ST3.Sphere} {P Q : Measure NestingSample}

theorem Built.soup_past (h : Built κ U P) (n : ℕ) {f : Loop → ℝ≥0∞} (hf : Measurable f)
    {Ψ : (Fin n → Stage) → ℝ≥0∞} (hΨ : Measurable Ψ) (hΨ2 : ∀ ω : NestingSample, (∀ k, (ω.1 k).2.IsSimpleDisjoint) →
      expNeg (ENNReal.ofReal (centralCharge κ) * brownianLoopIntegral (stageDomain U ω.1 n) (fun η => 1 - expNeg (f η))) = Ψ (past n ω))
    {A : Set (Fin n → Stage)} (hA : MeasurableSet A) :
    ∫⁻ ω in pastEvent n A, expNeg (loopSum (ω.1 n).1 f) ∂P = ∫⁻ x in A, Ψ x ∂(P.map (past n)) := by
  rw [h.soup n f hf A hA, setLIntegral_map hA hΨ (measurable_past n)]
  refine setLIntegral_congr_fun_ae ((measurable_past n) hA) ?_
  filter_upwards [h.good] with ω hω _
  exact hΨ2 ω fun k => (hω.1 k).2.1

theorem past_unique (hP : Built κ U P) (hQ : Built κ U Q) (n : ℕ) : P.map (past n) = Q.map (past n) := by
  have p1 := hP.prob
  have q1 := hQ.prob
  induction n with
  | zero =>
    have h1 : IsProbabilityMeasure (P.map (past 0)) := ⟨by rw [Measure.map_apply (measurable_past 0) MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have h2 : IsProbabilityMeasure (Q.map (past 0)) := ⟨by rw [Measure.map_apply (measurable_past 0) MeasurableSet.univ, preimage_univ, measure_univ]⟩
    refine Measure.ext fun s hs => ?_
    rcases Subsingleton.eq_empty_or_singleton (subsingleton_of_subsingleton (s := s)) with rfl | ⟨x, rfl⟩
    · simp
    · have : ({x} : Set (Fin 0 → Stage)) = univ := eq_univ_iff_forall.2 fun y => Subsingleton.elim y x
      rw [this, measure_univ, measure_univ]
  | succ n ih =>
    have mS : Measurable fun ω : NestingSample => (ω.1 n).1 :=
      measurable_fst.comp ((measurable_pi_apply n).comp measurable_fst)
    have mG : Measurable fun ω : NestingSample => (ω.1 n).2 :=
      measurable_snd.comp ((measurable_pi_apply n).comp measurable_fst)
    -- the law of the past with the next soup
    have e1 : P.map (fun ω => (past n ω, (ω.1 n).1)) = Q.map (fun ω => (past n ω, (ω.1 n).1)) := by
      refine Measure.ext_prod fun {A B} hA hB => ?_
      have e2 : (P.restrict (pastEvent n A)).map (fun ω => (ω.1 n).1) = (Q.restrict (pastEvent n A)).map fun ω => (ω.1 n).1 := by
        refine laplace_unique fun f hf => ?_
        have mf : Measurable fun Γ : LoopCollection => expNeg (loopSum Γ f) := measurable_expNeg.comp (measurable_loopSum hf)
        obtain ⟨Ψ, hΨ, hΨ2⟩ := past_intensity κ U n (f := fun η => 1 - expNeg (f η))
          (measurable_const.sub (measurable_expNeg.comp hf))
        rw [lintegral_map mf mS, lintegral_map mf mS, hP.soup_past n hf hΨ hΨ2 hA, hQ.soup_past n hf hΨ hΨ2 hA, ih]
      have e3 (R : Measure NestingSample) : R.map (fun ω => (past n ω, (ω.1 n).1)) (A ×ˢ B) =
          (R.restrict (pastEvent n A)).map (fun ω => (ω.1 n).1) B := by
        rw [Measure.map_apply ((measurable_past n).prodMk mS) (hA.prod hB), Measure.map_apply mS hB,
          Measure.restrict_apply (mS hB), inter_comm]
        rfl
      rw [e3, e3, e2]
    -- with the next generation
    have m3 : Measurable fun ω : NestingSample => ((past n ω, (ω.1 n).1), (ω.1 n).2) :=
      ((measurable_past n).prodMk mS).prodMk mG
    have e4 := graph_unique_map (R := fun (x : (Fin n → Stage) × LoopCollection) Γ => IsOuterBoundaryCollection x.2 Γ)
      (fun x Γ Γ' => outer_functional x.2 Γ Γ') ((measurable_past n).prodMk mS) mG
      (hP.good.mono fun ω h => (h.1 n).1) (hQ.good.mono fun ω h => (h.1 n).1) e1
    let J : ((Fin n → Stage) × LoopCollection) × LoopCollection → (Fin (n + 1) → Stage) :=
      fun x => Fin.snoc (α := fun _ => Stage) x.1.1 (x.1.2, x.2)
    have mJ : Measurable J := by
      refine measurable_pi_iff.2 fun i => ?_
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [J, Fin.snoc_last]
        exact (measurable_snd.comp measurable_fst).prodMk measurable_snd
      · simp only [J, Fin.snoc_castSucc]
        exact (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
    have hJ : past (n + 1) = J ∘ fun ω => ((past n ω, (ω.1 n).1), (ω.1 n).2) := by
      funext ω i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [J, Function.comp, Fin.snoc_last]; rfl
      · simp only [J, Function.comp, Fin.snoc_castSucc]; rfl
    rw [hJ, ← Measure.map_map mJ m3, ← Measure.map_map mJ m3, e4]

/-- The law of the whole construction is determined. -/
theorem built_unique (hP : Built κ U P) (hQ : Built κ U Q) : P = Q := by
  have p1 := hP.prob
  have q1 := hQ.prob
  have m1 : Measurable (Prod.fst : NestingSample → NestingHistory) := measurable_fst
  have h1 : P.map Prod.fst = Q.map Prod.fst := by
    refine IsProjectiveLimit.unique (P := fun I : Finset ℕ => (Q.map Prod.fst).map I.restrict) (fun I => ?_) fun I => rfl
    have hI : (I.restrict : NestingHistory → _) ∘ (Prod.fst : NestingSample → NestingHistory) =
        (fun (x : Fin (I.sup id + 1) → Stage) (i : I) => x ⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.2)⟩) ∘
          past (I.sup id + 1) := rfl
    have mI : Measurable fun (x : Fin (I.sup id + 1) → Stage) (i : I) =>
        x ⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.2)⟩ := measurable_pi_iff.2 fun i => measurable_pi_apply _
    have mR : Measurable (I.restrict : NestingHistory → _) := Finset.measurable_restrict I
    beta_reduce
    rw [Measure.map_map mR m1, Measure.map_map mR m1, hI, ← Measure.map_map mI (measurable_past _),
      ← Measure.map_map mI (measurable_past _), past_unique hP hQ]
  exact graph_unique (R := IsAllGenerations) generations_functional (hP.good.mono fun _ h => h.2.1)
    (hQ.good.mono fun _ h => h.2.1) h1

/-- **The description by loop soups determines the nested ensemble in a domain.** -/
theorem nested_unique {ν ν' : Measure LoopCollection} (h : SoupNestedLaw κ U ν) (h' : SoupNestedLaw κ U ν') : ν = ν' := by
  obtain ⟨P, hP, rfl⟩ := (nested_iff κ U ν).1 h
  obtain ⟨Q, hQ, rfl⟩ := (nested_iff κ U ν').1 h'
  rw [built_unique hP hQ]

end CriticalFK.P170
