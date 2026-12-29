import CriticalFK.P286Seq

/-! P286, 2: Poisson sequences: images, independent marks. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sk04
open scoped ENNReal NNReal Classical

namespace CriticalFK.P286

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-! ## Images and marks -/

variable [Inhabited X] [StandardBorelSpace Y] [Inhabited Y]

/-- The law of what does not see the enumeration, for the image of a Poisson sequence. -/
theorem image_law (μ : Measure X) [SigmaFinite μ] (μ' : Measure Y) [SigmaFinite μ'] {φ : X → Y} (hφ : Measurable φ) (h : μ.map φ = μ')
    {Q : (ℕ → Option Y) → Z} (hQ : Measurable Q) (hi : Inv Q) :
    (poissonSeq μ).map (fun r => Q fun n => (r n).map φ) = (poissonSeq μ').map Q := by
  have hr : Measurable fun r : ℕ → Option X => fun n => (r n).map φ :=
    measurable_pi_iff.2 fun n => (measurable_option_map hφ).comp (measurable_pi_apply n)
  refine (S04J1.law_of_samePoints hr.aemeasurable ?_ hQ hi).2
  simp only [S04C2B.pointMeasure_map _ hφ]
  exact h ▸ POIA.isPoisson_map (S04J0.isPoisson_poissonSeq μ) hφ

/-- The σ-algebra of the first coordinate. -/
@[instance_reducible] def sFst (A B : Type) [MeasurableSpace A] : MeasurableSpace (A × B) := MeasurableSpace.comap Prod.fst inferInstance

/-- **Independent marks on a Poisson sequence.** -/
theorem marks_law (ν : Measure X) [SigmaFinite ν] (κ : Measure Y) [IsProbabilityMeasure κ]
    [StandardBorelSpace X] {Q : RawChain (X × Y) → Z} (hQ : Measurable Q) (hi : Inv Q) :
    ((poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod ν)).prod (Measure.infinitePi fun _ : ℕ => κ)).map
        (fun p => Q fun n => (p.1 n).map fun q => (q.1, q.2, p.2 n)) =
      (poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod (ν.prod κ))).map Q := by
  set μ := (volume.restrict (Ioi (0 : ℝ))).prod ν
  let Ω := RawChain X × (ℕ → Y)
  set P : Measure Ω := (poissonSeq μ).prod (Measure.infinitePi fun _ : ℕ => κ)
  have hr : Measurable fun p : Ω => fun n => (p.1 n).map fun q : ℝ × X => (q.1, q.2, p.2 n) := by
    refine measurable_pi_iff.2 fun n => ?_
    have hE : MeasurableSet {p : Ω | (p.1 n) = none} := by
      have h1 : Measurable fun p : Ω => p.1 n := (measurable_pi_apply n).comp measurable_fst
      exact h1 (t := {none}) (MeasurableSpace.measurableSet_generateFrom (Or.inl rfl))
    have h2 : Measurable fun p : Ω => (p.1 n).elim (default : ℝ × X) id :=
      (S04J0.measurable_elim default measurable_id).comp ((measurable_pi_apply n).comp measurable_fst)
    have e : (fun p : Ω => (p.1 n).map fun q : ℝ × X => (q.1, q.2, p.2 n)) =
        fun p => if p.1 n = none then none else some (((p.1 n).elim (default : ℝ × X) id).1, ((p.1 n).elim (default : ℝ × X) id).2, p.2 n) := by
      funext p; cases h : p.1 n <;> simp
    rw [e]
    exact Measurable.ite hE measurable_const (measurable_some.comp (h2.fst.prodMk (h2.snd.prodMk ((measurable_pi_apply n).comp measurable_snd))))
  refine (S04J1.law_of_samePoints hr.aemeasurable ?_ hQ hi).2
  -- the marking theorem
  let E : ℕ → Set Ω := fun n => {p | (p.1 n).isSome}
  let x : ℕ → Ω → ℝ × X := fun n p => (p.1 n).elim default id
  let y : ℕ → Ω → Y := fun n p => p.2 n
  have hy : ∀ i, Measurable (y i) := fun i => (measurable_pi_apply i).comp measurable_snd
  have h𝓢 : sFst (RawChain X) (ℕ → Y) ≤ (Prod.instMeasurableSpace : MeasurableSpace Ω) :=
    measurable_iff_comap_le.1 (measurable_fst (α := RawChain X) (β := ℕ → Y))
  have mf : Measurable[sFst (RawChain X) (ℕ → Y)] (Prod.fst : Ω → RawChain X) := comap_measurable _
  have hs : MeasurableSet {o : Option (ℝ × X) | o.isSome} := by
    have e : {o : Option (ℝ × X) | o.isSome} = {none}ᶜ := by ext o; cases o <;> simp
    rw [e]; exact MeasurableSet.compl (MeasurableSpace.measurableSet_generateFrom (Or.inl rfl))
  have hE : ∀ i, MeasurableSet[sFst (RawChain X) (ℕ → Y)] (E i) := fun i => ((measurable_pi_apply i).comp mf) hs
  have hx : ∀ i, Measurable[sFst (RawChain X) (ℕ → Y)] (x i) := fun i => (S04J0.measurable_elim default measurable_id).comp ((measurable_pi_apply i).comp mf)
  have hp0 : Lev.IsPoisson (fun ω : Ω => pointMeasure ω.1) μ P :=
    POIA.isPoisson_of_identDistrib (S04J0.isPoisson_poissonSeq μ)
      ⟨S04J0.measurable_pointMeasure.aemeasurable, (S04J0.measurable_pointMeasure.comp measurable_fst).aemeasurable, by
        have h := Measure.map_map (μ := P) S04J0.measurable_pointMeasure measurable_fst
        rw [Measure.map_fst_prod, measure_univ, one_smul] at h
        exact h⟩
  have e0 : (fun ω : Ω => Measure.sum fun i => (E i).indicator (fun ω => Measure.dirac (x i ω)) ω) = fun ω => pointMeasure ω.1 := by
    funext ω
    unfold pointMeasure
    congr 1; funext i
    cases h : ω.1 i with
    | none => rw [indicator_of_notMem (by simp [E, h])]; simp
    | some p => rw [indicator_of_mem (by simp [E, h])]; simp [x, h]
  have hm := POIA.isPoisson_marked (M := μ) (K := Kernel.const _ κ) (P := P) h𝓢 hE hx hy (by rw [e0]; exact hp0) (by
    intro F A hA G hG _
    obtain ⟨G', hG', rfl⟩ := hG
    have e : (Prod.fst ⁻¹' G' ∩ {ω : Ω | ∀ i ∈ F, y i ω ∈ A i}) = G' ×ˢ (Set.pi (F : Set ℕ) A) := by
      ext ω; show (ω.1 ∈ G' ∧ ∀ i ∈ F, ω.2 i ∈ A i) ↔ (ω.1 ∈ G' ∧ ω.2 ∈ Set.pi (F : Set ℕ) A); simp [Set.mem_pi]
    rw [e, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => hA i)]
    simp only [Kernel.const_apply, lintegral_const, Measure.restrict_apply_univ]
    have e3 : P (Prod.fst ⁻¹' G') = poissonSeq μ G' := by
      have : (Prod.fst ⁻¹' G' : Set Ω) = G' ×ˢ univ := by ext ω; show ω.1 ∈ G' ↔ (ω.1 ∈ G' ∧ ω.2 ∈ univ); simp
      rw [this, Measure.prod_prod, measure_univ, mul_one]
    rw [e3, mul_comm])
  rw [Measure.compProd_const] at hm
  have h2 := POIA.isPoisson_map hm (φ := fun q : (ℝ × X) × Y => (q.1.1, q.1.2, q.2))
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have e4 : (μ.prod κ).map (fun q : (ℝ × X) × Y => (q.1.1, q.1.2, q.2)) = (volume.restrict (Ioi (0 : ℝ))).prod (ν.prod κ) :=
    (measurePreserving_prodAssoc (volume.restrict (Ioi (0 : ℝ))) ν κ).map_eq
  rw [e4] at h2
  have mφ : Measurable fun q : (ℝ × X) × Y => (q.1.1, q.1.2, q.2) := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have e5 : (fun ω : Ω => pointMeasure fun n => (ω.1 n).map fun q : ℝ × X => (q.1, q.2, ω.2 n)) =
      fun ω => (Measure.sum fun i => (E i).indicator (fun ω => Measure.dirac (x i ω, y i ω)) ω).map fun q : (ℝ × X) × Y => (q.1.1, q.1.2, q.2) := by
    funext ω
    rw [Measure.map_sum mφ.aemeasurable]
    unfold pointMeasure
    congr 1; funext i
    cases h : ω.1 i with
    | none =>
      rw [indicator_of_notMem (by simp [E, h])]
      show (Option.map _ (ω.1 i)).elim 0 Measure.dirac = _
      rw [h]; simp
    | some p =>
      rw [indicator_of_mem (by simp [E, h])]
      have hx' : x i ω = p := by simp [x, h]
      show (Option.map _ (ω.1 i)).elim 0 Measure.dirac = _
      rw [Measure.map_dirac' mφ, hx', h]; rfl
  rw [e5]
  exact h2

end CriticalFK.P286
