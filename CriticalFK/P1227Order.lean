import CriticalFK.P1227Fibre

/-! P1227: the noise of a world, sorted: root disk, numbers and uniform of the root; numbers and uniforms below the children. The sample at the root:
its path is independent of the samples of its pieces. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1227
open S48 P908 P652

section order
variable {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
  (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D) [SFinite a] [SFinite b] [SFinite c] [SFinite d]

omit [SFinite a] in
theorem assoc' : MeasurePreserving (fun p : A × (B × C) => ((p.1, p.2.1), p.2.2)) (a.prod (b.prod c)) ((a.prod b).prod c) :=
  (measurePreserving_prodAssoc a b c).symm

theorem right_comm : MeasurePreserving (fun p : (A × B) × C => ((p.1.1, p.2), p.1.2)) ((a.prod b).prod c) ((a.prod c).prod b) :=
  ((assoc' a c b).comp ((MeasurePreserving.id a).prod Measure.measurePreserving_swap)).comp (measurePreserving_prodAssoc a b c)

theorem swap4 : MeasurePreserving (fun p : (A × B) × (C × D) => ((p.1.1, p.2.1), (p.1.2, p.2.2))) ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) :=
  ((measurePreserving_prodAssoc (a.prod c) b d).comp ((right_comm a b c).prod (MeasurePreserving.id d))).comp (assoc' (a.prod b) c d)

end order

/-! The noise of a world. -/

theorem list_split {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun x : List ℕ → X => (x [], fun (i : ℕ) (b : List ℕ) => x (i :: b))) (many (List ℕ) μ) (μ.prod (many ℕ (many (List ℕ) μ))) := by
  have h1 := many_split (ι := List ℕ) (κ := ℕ × List ℕ) μ [] (f := fun p => p.1 :: p.2)
    (by rintro ⟨i, b⟩ ⟨j, c⟩ h; exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2) (fun _ => List.cons_ne_nil _ _)
  exact ((MeasurePreserving.id μ).prod (many_curry (ι := List ℕ) (κ := ℕ) μ Function.injective_id)).comp h1

/-- Root disk, source number and list of the root, uniform of the root. -/
abbrev Base := (LoopDisk × (ℝ × (ℕ → ℝ))) × unitInterval
/-- Numbers and uniforms below the children, lists for the places outside of the windows. -/
abbrev Rest := ((ℕ → P660.Marks) × (ℕ → List ℕ → unitInterval)) × (ℕ → ℕ → ℝ)

def baseLaw : Measure Base := (unitLaw.prod (I01.seedLaw.prod listLaw)).prod volume
def restLaw : Measure Rest := ((many ℕ P660.marksLaw).prod (many ℕ noiseLaw)).prod (many ℕ listLaw)

def sort (q : World × (ℕ → ℕ → ℝ)) : Base × Rest :=
  (((q.1.1.1, (q.1.1.2 [] 0, fun k => q.1.1.2 [] (k + 1))), q.1.2 []), (((fun i b => q.1.1.2 (i :: b)), fun i b => q.1.2 (i :: b)), q.2))

theorem sort_law [IsProbabilityMeasure unitLaw] : MeasurePreserving sort (worldLaw.prod (many ℕ listLaw)) (baseLaw.prod restLaw) := by
  have h1 : MeasurePreserving (fun m : P660.Marks => (((m [] 0, fun k => m [] (k + 1)), fun (i : ℕ) (b : List ℕ) => m (i :: b)) :
      (ℝ × (ℕ → ℝ)) × (ℕ → P660.Marks))) P660.marksLaw ((I01.seedLaw.prod listLaw).prod (many ℕ P660.marksLaw)) :=
    ((many_split (ι := ℕ) I01.seedLaw 0 Nat.succ_injective Nat.succ_ne_zero).prod (MeasurePreserving.id (many ℕ P660.marksLaw))).comp
      (list_split (many ℕ I01.seedLaw))
  have h2 := (assoc' unitLaw (I01.seedLaw.prod listLaw) (many ℕ P660.marksLaw)).comp ((MeasurePreserving.id unitLaw).prod h1)
  have h3 := (swap4 (unitLaw.prod (I01.seedLaw.prod listLaw)) (many ℕ P660.marksLaw) (volume : Measure unitInterval) (many ℕ noiseLaw)).comp
    (h2.prod (list_split (volume : Measure unitInterval)))
  exact (measurePreserving_prodAssoc _ _ _).comp (h3.prod (MeasurePreserving.id (many ℕ listLaw)))

/-! The target of the root is drawn apart. -/

/-- Disk, target and uniform of the root; source number and list. -/
abbrev Apart := ((LoopDisk × ℝ) × unitInterval) × (ℝ × (ℕ → ℝ))

def apartLaw (lo hi : ℝ) : Measure Apart := ((unitLaw.prod (aimLaw lo hi)).prod volume).prod (I01.seedLaw.prod listLaw)

def join (lo hi : ℝ) (q : Apart) : Base := ((q.1.1.1, (q.2.1, hat lo hi q.1.1.2 q.2.2)), q.1.2)

theorem join_law [IsProbabilityMeasure unitLaw] {lo hi : ℝ} (h0 : 0 ≤ lo) (h1 : lo < hi) (h2 : hi ≤ 1) :
    MeasurePreserving (join lo hi) (apartLaw lo hi) baseLaw := by
  have := aim_prob h0 h1 h2
  have e1 := right_comm (unitLaw.prod (aimLaw lo hi)) (volume : Measure unitInterval) (I01.seedLaw.prod listLaw)
  have e2 := swap4 unitLaw (aimLaw lo hi) I01.seedLaw listLaw
  have e3 : MeasurePreserving (fun p : ℝ × (ℕ → ℝ) => hat lo hi p.1 p.2) ((aimLaw lo hi).prod listLaw) listLaw :=
    (hat_law h0 h1 h2).comp Measure.measurePreserving_swap
  have e4 := (measurePreserving_prodAssoc unitLaw I01.seedLaw listLaw).comp ((MeasurePreserving.id (unitLaw.prod I01.seedLaw)).prod e3)
  exact ((e4.comp e2).prod (MeasurePreserving.id _)).comp e1

/-! The sample at the root. -/

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {f : (LoopDisk × ℝ) → unitInterval → Ω}

/-- Path and pieces. -/
def parts (T : TreeSpace Ω) (ω : Ω) : S07.CornerPath × (ℕ → Ω) := (T.path ω, fun n => T.shift n ω)

theorem measurable_parts (hT : IsDiskTree T) : Measurable (parts T) := hT.2.2.1.prodMk (Measurable.of_eval hT.2.2.2.1)

/-- The law of the sample at the root. -/
def rootLaw (f : (LoopDisk × ℝ) → unitInterval → Ω) (lo hi : ℝ) : Measure Ω := ((unitLaw.prod (aimLaw lo hi)).prod volume).map fun q => f q.1 q.2

variable (hT : IsDiskTree T) (hF : TargetFree T) (hf : Measurable (Function.uncurry f)) {κ : Kernel (LoopDisk × ℝ) Ω} (hR : IsRedraw T κ)
  (hκ : ∀ q, κ q = volume.map (f q)) {lo hi : ℝ} (h0 : 0 ≤ lo) (h1 : lo < hi) (h2 : hi ≤ 1)
include hT hF hf hR hκ h0 h1 h2

/-- It is a sample of the tree under the condition that the target lies in the window. -/
theorem rootLaw_apply {B : Set Ω} (hB : MeasurableSet B) :
    rootLaw f lo hi B = (I01.seedLaw (Ioo lo hi))⁻¹ * T.law (P910.aim T ⁻¹' Ioo lo hi ∩ B) := by
  have := P660.unit_prob hT
  have := aim_prob h0 h1 h2
  have hfm : Measurable fun q : (LoopDisk × ℝ) × unitInterval => f q.1 q.2 := hf
  have mκ : Measurable fun q => κ q B := κ.measurable_coe hB
  unfold rootLaw
  rw [Measure.map_apply hfm hB, Measure.prod_apply (hfm hB)]
  have e : ∀ q : LoopDisk × ℝ, (volume : Measure unitInterval) (Prod.mk q ⁻¹' ((fun q : (LoopDisk × ℝ) × unitInterval => f q.1 q.2) ⁻¹' B)) = κ q B := fun q => by
    have hq : Measurable (f q) := hf.comp measurable_prodMk_left
    rw [hκ, Measure.map_apply hq hB]; rfl
  simp only [e]
  rw [lintegral_prod_symm' _ mκ]
  change ∫⁻ t, P910.avg κ B t ∂aimLaw lo hi = _
  have hs : I01.seedLaw.restrict (Ioo lo hi) = P910.unitTime.restrict (Ioo lo hi) := by
    have hsub : Ioo lo hi ⊆ Ioo 0 1 := Ioo_subset_Ioo h0 h2
    unfold I01.seedLaw P910.unitTime
    rw [Measure.restrict_restrict measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 hsub,
      inter_eq_left.2 (hsub.trans Ioo_subset_Ico_self)]
  unfold aimLaw
  rw [lintegral_smul_measure, smul_eq_mul, hs, P910.avg_int hT hF hR hB measurableSet_Ioo]

omit hF hR hκ in
theorem rootLaw_prob : IsProbabilityMeasure (rootLaw f lo hi) := by
  have := P660.unit_prob hT
  have := aim_prob h0 h1 h2
  have hfm : Measurable fun q : (LoopDisk × ℝ) × unitInterval => f q.1 q.2 := hf
  exact (Measure.isProbabilityMeasure_map_iff hfm.aemeasurable).2 inferInstance

theorem root_ac : rootLaw f lo hi ≪ T.law := by
  refine Measure.AbsolutelyContinuous.mk fun B hB h => ?_
  rw [rootLaw_apply hT hF hf hR hκ h0 h1 h2 hB, measure_mono_null inter_subset_right h, mul_zero]

theorem root_aim : ∀ᵐ ω ∂rootLaw f lo hi, P910.aim T ω ∈ Ioo lo hi := by
  have hm : MeasurableSet (P910.aim T ⁻¹' Ioo lo hi)ᶜ := (P910.aim_measurable hT measurableSet_Ioo).compl
  refine measure_eq_zero_iff_ae_notMem.1 ?_ |>.mono fun ω (h : ω ∉ (P910.aim T ⁻¹' Ioo lo hi)ᶜ) => not_not.1 h
  rw [rootLaw_apply hT hF hf hR hκ h0 h1 h2 hm, inter_compl_self, measure_empty, mul_zero]

/-- **The pieces of the root are free samples, independent of its path.** -/
theorem parts_law : MeasurePreserving (parts T) (rootLaw f lo hi) (((rootLaw f lo hi).map T.path).prod (many ℕ T.law)) := by
  have := hT.1
  have := rootLaw_prob hT hf h0 h1 h2
  have mp := measurable_parts hT
  have := P488.split_prob hT
  have hrule : ∀ {E : Set S07.CornerPath} {F : Set (ℕ → Ω)}, MeasurableSet E → MeasurableSet F →
      T.law (P910.aim T ⁻¹' Ioo lo hi ∩ parts T ⁻¹' (E ×ˢ F)) = T.law (P910.aim T ⁻¹' Ioo lo hi ∩ T.path ⁻¹' E) * many ℕ T.law F := by
    intro E F hE hF'
    have hE' : MeasurableSet ({v : S07.CornerPath | S07.sidePath v .left 0 ∈ Ioo lo hi} ∩ E) := ((P142.measurable_side .left 0) measurableSet_Ioo).inter hE
    have h := congrArg (fun μ => μ (({v : S07.CornerPath | S07.sidePath v .left 0 ∈ Ioo lo hi} ∩ E) ×ˢ F)) hT.2.2.2.2.2.2.1
    beta_reduce at h
    change (T.law.map (parts T)) _ = _ at h
    rw [Measure.map_apply mp (hE'.prod hF'), Measure.prod_prod, ← (P488.path_law hT).measure_preimage hE'.nullMeasurableSet] at h
    refine Eq.trans (congrArg T.law ?_) h
    ext ω; simp only [parts, P910.aim, mem_inter_iff, mem_preimage, mem_prod, mem_ofPred_eq]; tauto
  have : IsProbabilityMeasure ((rootLaw f lo hi).map (parts T)) := (Measure.isProbabilityMeasure_map_iff mp.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure ((rootLaw f lo hi).map T.path) := (Measure.isProbabilityMeasure_map_iff hT.2.2.1.aemeasurable).2 inferInstance
  refine ⟨mp, Measure.ext_prod fun {E F} hE hF' => ?_⟩
  rw [Measure.map_apply mp (hE.prod hF'), rootLaw_apply hT hF hf hR hκ h0 h1 h2 (mp (hE.prod hF')), hrule hE hF', Measure.prod_prod,
    Measure.map_apply hT.2.2.1 hE, rootLaw_apply hT hF hf hR hκ h0 h1 h2 (hT.2.2.1 hE), mul_assoc]

end CriticalFK.P1227
#print axioms CriticalFK.P1227.parts_law
