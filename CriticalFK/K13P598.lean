import CriticalFK.K13Law
import CriticalFK.P598Plan

/-! K13, test (C), first part: **new texts for `P598.Slice` and `P598.Gap4` to `P598.Gap8`**, with the root point ρ. `P598Tree` stays as it is: `SameChild` and
`SameEnd` compare sources and labels as fractions from the touching point; the touching point of a caller inside W is a point of the trunk of
its parent, so it is a matter of the PROOF of Gap8 (finitely many entrances), not of the text. Only ρ is new, because no parent shows it.
`Gap4` is proved: it is the clause. `P7_23_actual_plan` is the old assembly with the new texts; `hE` disappears when the clause stands in `IsSurface`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.K13
open I01
open P598 (ForSurfaces Inside FinitelyMany localOf onField SameClass Alike Rings Passages Ends)

section Pools
variable {Ω : Type} [MeasurableSpace Ω]

/-- `P598.jointInput` for `Data` in place of `Slice`: input with added field J, and its exploration. -/
def jointInput (x : RawSurfaceData Ω) (q : Kernel Input Data) : Measure (FieldInput × Data) :=
  fieldInputLaw .marks x ⊗ₘ q.comap Prod.fst measurable_fst

/-- `P598.IsJointPools`: private pools drawn from input and exploration, independent of both fields. -/
def IsJointPools (x : RawSurfaceData Ω) (q : Kernel Input Data) {P : Type} [MeasurableSpace P] (π : Measure P)
    (κ : Kernel (FieldInput × Data) P) : Prop :=
  IsMarkovKernel κ ∧ (jointInput x q ⊗ₘ κ).map (fun r => (inputFields .marks r.1.1,r.2)) =
    ((fieldInputLaw .marks x).map (inputFields .marks)).prod π

/-- `P598.averaged`: the pool as a function of the input alone. -/
def averaged (q : Kernel Input Data) {P : Type} [MeasurableSpace P] (κ : Kernel (FieldInput × Data) P) : Kernel FieldInput P :=
  κ ∘ₖ (Kernel.id ×ₖ q.comap Prod.fst measurable_fst)

/-- `P598.SameLocal` and the root point: it is the same if the central loop lies in O, and if one of the two points lies in V. -/
def SameLocal (V O : Window) (D E : Data) : Prop :=
  P598.SameLocal V O D.1 E.1 ∧
  (S11.wallTrace (S11.comparisonWalls D.1.1.1) D.1.1.2.2.1 ⊆ onSphere O ∨ D.2 ∈ onSphere V ∨ E.2 ∈ onSphere V → D.2 = E.2)

/-- `P598.Knows` with the root point, and only for connected O: J' has one height origin for all of O, and between two components of U
the difference of the heights is a sum of fresh coins, which no pool shows. For U not connected take one component at a time (`H24.split`). -/
def Knows (x : RawSurfaceData Ω) (q : Kernel Input Data) (U : Window) (κ : Kernel (FieldInput × Data) Seeds) : Prop :=
  ∀ [IsFiniteMeasure (jointInput x q ⊗ₘ κ)],
  let a : (FieldInput × Data) × Seeds → S15.LocalPair U × Seeds := fun r => (P599.localData .marks U r.1.1,r.2)
  ∀ᵐ l ∂(jointInput x q ⊗ₘ κ).map a, ∀ᵐ ω ∂P598.copies (P598.exterior (jointInput x q ⊗ₘ κ) a l),
    ∀ V O : Window, Inside V O → Inside O U → IsPreconnected (O : Set ℂ) →
      ∃ (m : ℕ) (c : ℕ → Fin m), ∀ s t, c s = c t → SameLocal V O (ω s).2 (ω t).2

end Pools

/-- `P598.FiniteClasses` over the new explorations. -/
def FiniteClasses (R : ReadChart → Set ℂ → Set (Input × Input)) : Prop :=
  ForSurfaces fun _ _ x _ g => ∀ q, IsExploration q (inputLaw x) →
    ∀ U : Window, LeavesRoom U → ∀ κ, IsJointPools x q seedsLaw κ → Knows x q U κ →
    ∀ W : Window, Inside W U → ∀ [IsFiniteMeasure (fieldInputLaw g x ⊗ₘ averaged q κ)],
      FinitelyMany (fieldInputLaw g x ⊗ₘ averaged q κ) (localOf g U) (onField (SameClass (R g (points W))))

/-- **`P598.Gap4` with the clause: proved.** -/
theorem Gap4 : ForSurfaces fun _ _ x _ _ => HasExploration (inputLaw x) → ∃ q, IsExploration q (inputLaw x) := fun _ _ _ _ _ _ _ h => h

/-- `P598.Gap5`, new text. The idea there stays. Added: the pool shows one candidate for ρ on every loop (as for the source of an inner caller, by `fresh`);
it counts only for the loop which wins the clock of the root ring. The directions of J' given both fields: `field`. Callers of kind 1 have sources and targets too (`fresh` speaks of all numbers), so `P598.SameLocal` can stay. -/
def Gap5 : Prop := ForSurfaces fun _ _ x _ _ => ∀ q, IsExploration q (inputLaw x) →
  ∀ (n : ℕ) (K : Fin n → Set ℂ) (U : Fin n → Window), IsPatches K U →
    ∃ κ : Kernel (FieldInput × Data) (Fin n → Seeds),
      IsJointPools x q (Measure.pi fun _ => seedsLaw) κ ∧ ∀ i, Knows x q (U i) (κ.map fun p => p i)

/-- `P598.Gap6`, new text: rings. `Realizes.tour` gives for every positive address the caller and its closed cell. -/
def Gap6 : Prop := FiniteClasses Rings
/-- `P598.Gap7`, new text: passages. `Shows.sides` and `Child` give sides and children of a passage from the branch; the trunk formula of the old
`Follows` is NOT a clause here: `P598.trunk` is read from `core` of small children, and these are the closed cells of their visits. -/
def Gap7 : Prop := FiniteClasses Passages
/-- `P598.Gap8`, new text: ends. One refinement more than in the old idea: the classes are divided by the touching points of the fresh callers
inside W. Such a point is `embed (trunk j.1)` for the branch of the parent (`Child`), and the parent has finitely many passages near W. For the roots it is ρ
(`SameLocal`). Then equal touching point and equal source give the same `sourceNumber`, with equal targets the same labels. -/
def Gap8 : Prop := FiniteClasses Ends

section Glue
variable {Ω : Type} [MeasurableSpace Ω]
variable (q : Kernel Input Data) [IsMarkovKernel q]

instance averaged_markov {P : Type} [MeasurableSpace P] (κ : Kernel (FieldInput × Data) P) [IsMarkovKernel κ] :
    IsMarkovKernel (averaged q κ) := by unfold averaged; infer_instance

theorem averaged_law (Λ : Measure FieldInput) [SFinite Λ] {P : Type} [MeasurableSpace P]
    (κ : Kernel (FieldInput × Data) P) [IsMarkovKernel κ] :
    Λ ⊗ₘ averaged q κ =
      ((Λ ⊗ₘ q.comap Prod.fst measurable_fst) ⊗ₘ κ).map fun r => (r.1.1,r.2) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hm : Measurable fun r : (FieldInput × Data) × P => (r.1.1,r.2) := by fun_prop
  have h1 : Measurable fun r : (FieldInput × Data) × P => f (r.1.1,r.2) := hf.comp hm
  rw [lintegral_map hf hm, Measure.lintegral_compProd hf, Measure.lintegral_compProd h1,
    Measure.lintegral_compProd h1.lintegral_kernel_prod_right']
  refine lintegral_congr fun v => ?_
  have h2 : Measurable fun p => f (v,p) := hf.comp measurable_prodMk_left
  unfold averaged
  rw [Kernel.lintegral_comp _ _ _ h2, Kernel.prod_apply, Kernel.id_apply,
    lintegral_prod _ (h2.lintegral_kernel (κ := κ)).aemeasurable, lintegral_dirac']
  exact ((h2.lintegral_kernel (κ := κ)).lintegral_prod_right')

theorem averaged_pools {x : RawSurfaceData Ω} [IsProbabilityMeasure (fieldInputLaw .marks x)] {n : ℕ}
    (κ : Kernel (FieldInput × Data) (Fin n → Seeds)) (h : IsJointPools x q (Measure.pi fun _ => seedsLaw) κ) :
    IsSourcePools .marks x (averaged q κ) := by
  have := h.1
  refine ⟨inferInstance,?_⟩
  have hi := P589.inputFields_measurable P589.gaugeTarget_measurable .marks
  have hm : Measurable fun v : FieldInput × (Fin n → Seeds) => (inputFields .marks v.1,v.2) :=
    (hi.comp measurable_fst).prodMk measurable_snd
  rw [averaged_law, Measure.map_map hm (by fun_prop)]
  exact h.2

omit [IsMarkovKernel q] in
theorem averaged_patch {n : ℕ} (κ : Kernel (FieldInput × Data) (Fin n → Seeds)) (i : Fin n) :
    patchPool (averaged q κ) i = averaged q (κ.map fun p => p i) := by
  unfold patchPool averaged
  rw [Kernel.map_comp]

instance joint_probability {x : RawSurfaceData Ω} [IsProbabilityMeasure (fieldInputLaw .marks x)] :
    IsProbabilityMeasure (jointInput x q) := by unfold jointInput; infer_instance

/-- The pool of one patch. -/
theorem joint_patch {x : RawSurfaceData Ω} {n : ℕ}
    [IsProbabilityMeasure (fieldInputLaw .marks x)]
    (κ : Kernel (FieldInput × Data) (Fin n → Seeds)) (h : IsJointPools x q (Measure.pi fun _ => seedsLaw) κ)
    (i : Fin n) : IsJointPools x q seedsLaw (κ.map fun p => p i) := by
  have := h.1
  have hs : IsProbabilityMeasure seedsLaw := by
    have : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
    unfold seedsLaw; infer_instance
  have he : Measurable fun p : Fin n → Seeds => p i := measurable_pi_apply i
  refine ⟨Kernel.IsMarkovKernel.map κ he,?_⟩
  have hi := P589.inputFields_measurable P589.gaugeTarget_measurable .marks
  have hm : Measurable fun r : (FieldInput × Data) × (Fin n → Seeds) => (inputFields .marks r.1.1,r.2) :=
    (hi.comp measurable_fst.fst).prodMk measurable_snd
  have hm' : Measurable fun r : (FieldInput × Data) × Seeds => (inputFields .marks r.1.1,r.2) :=
    (hi.comp measurable_fst.fst).prodMk measurable_snd
  have h1 := congrArg (Measure.map (Prod.map id fun p : Fin n → Seeds => p i)) h.2
  rw [Measure.map_map (measurable_id.prodMap he) hm] at h1
  have : IsProbabilityMeasure ((fieldInputLaw .marks x).map (inputFields .marks)) :=
    (Measure.isProbabilityMeasure_map_iff hi.aemeasurable).2 inferInstance
  rw [Measure.compProd_map he, Measure.map_map hm' (measurable_id.prodMap he)]
  refine h1.trans ?_
  rw [← Measure.map_prod_map _ _ measurable_id he, Measure.map_id, (measurePreserving_eval _ i).map_eq]

end Glue

/-- **The plan of P598 with the new texts.** -/
theorem P7_23_actual_plan (hE : ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x → HasExploration (inputLaw x))
    (h1 : I01.ChartsFromInput) (h2 : I01.FieldInputMeasurable) (g1 : P598.Gap1) (g2 : P598.Gap2)
    (g3 : P598.Gap3) (g5 : Gap5) (g6 : Gap6) (g7 : Gap7) (g8 : Gap8) : I01.P7_23_actual := by
  intro Ω _ x T F L hb _ n K U hP
  have hg : ReadChart.marks ≠ .finite := by decide
  obtain ⟨p1,p2,p3,p4,p5⟩ := h2 .free Ω x hb.1 .marks hg
  have i1 : IsProbabilityMeasure x.primary.law := by
    rw [← p2]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 p1
  have i2 : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff p3).2 p1
  obtain ⟨q,hq⟩ := Gap4 Ω _ x T F L hb (hE Ω x hb.1)
  have i3 := hq.markov
  obtain ⟨κ,hκ,hK⟩ := g5 Ω _ x T F L hb q hq n K U hP
  have i4 := hκ.1
  refine ⟨averaged q κ,averaged_pools q κ hκ,fun i => ?_⟩
  have i5 := (p5 (U i)).1
  let κ' : Kernel (FieldInput × Data) Seeds := κ.map fun p => p i
  have i6 : IsMarkovKernel κ' := Kernel.IsMarkovKernel.map κ (measurable_pi_apply i)
  have hj : IsJointPools x q seedsLaw κ' := joint_patch q κ hκ i
  obtain ⟨hKc,hKU,hroom⟩ := hP.1 i
  obtain ⟨W₀,hW₀,hKW,hWU,hWc⟩ := exists_open_between_and_isCompact_closure hKc (U i).isOpen hKU
  let W : Window := ⟨W₀,hW₀⟩
  have hin : P598.Inside W (U i) := ⟨hWc,hWU⟩
  obtain ⟨G,f,hr⟩ := P598.reading_exists h1 hb hg hKc (points W)
  obtain ⟨S,hS,hS'⟩ := g3 Ω _ x T F L hb (K i) (U i) W hKc hKW hin G f hr
  rw [averaged_patch]
  refine P598.chart_choice p2 p3 (averaged q κ') (g1 Ω _ x T F L hb) hr
    (P598.kernel_ne_zero p2 p3 hr (g2 Ω _ x T F L hb (K i) W hKc hKW hWc)) ?_
  exact P598.finitelyMany_blocks (averaged q κ') hS hS'
    (g6 Ω _ x T F L hb q hq (U i) hroom κ' hj (hK i) W hin)
    (g7 Ω _ x T F L hb q hq (U i) hroom κ' hj (hK i) W hin)
    (g8 Ω _ x T F L hb q hq (U i) hroom κ' hj (hK i) W hin)

end CriticalFK.K13
#print axioms CriticalFK.K13.P7_23_actual_plan
