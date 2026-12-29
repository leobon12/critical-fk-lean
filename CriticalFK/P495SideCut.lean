import CriticalFK.P495JointWindow

/-! P495: the actual finite cut conditioned on one value of the fair side. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open S09 S48

def sideCutWindow (a b : ℝ) (side : Bool) (m : ℕ) : Set (P191.CutCode × Bool) :=
  {q | S03.scaleWindow a b (m + 1) (if side then q.1.1.2 else q.1.1.1) ∧ q.2 = side}

def finiteSideJoint (a b : ℝ) (side : Bool) (m : ℕ) : Measure (FiniteMarked × P191.CutCode) :=
  (cutJoint m).restrict (cutRead ⁻¹' sideCutWindow a b side m)

def finiteSideWindow (a b : ℝ) (side : Bool) (m : ℕ) : Measure FiniteMarked :=
  (finiteWindowLaw a b m).restrict {x | x.2.2 = side}

theorem measurable_finiteSide : Measurable (fun x : FiniteMarked => x.2.2) :=
  P191.measurable_of_code _ fun _ _ _ _ _ _ => rfl

theorem finiteSideJoint_fst (hRing : CriticalFK.S03.U3_ring) (a b : ℝ) (side : Bool) (m : ℕ) :
    (finiteSideJoint a b side m).map Prod.fst = finiteSideWindow a b side m := by
  have he : cutRead ⁻¹' sideCutWindow a b side m =
      (Prod.fst ⁻¹' {x : FiniteMarked | x.2.2 = side}) ∩
        (cutRead ⁻¹' codeSideWindow a b m) := by
    ext x
    simp only [sideCutWindow, codeSideWindow, cutRead, mem_preimage, mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩
      exact ⟨h, rfl⟩
  have hm : MeasurableSet {x : FiniteMarked | x.2.2 = side} :=
    measurable_finiteSide (measurableSet_singleton side)
  rw [finiteSideJoint, he, ← Measure.restrict_restrict (measurable_fst hm),
    ← Measure.restrict_map measurable_fst hm]
  change ((finiteJointWindow a b m).map Prod.fst).restrict _ = _
  rw [finiteJointWindow_fst hRing]
  rfl

theorem finiteSideJoint_snd (hRing : CriticalFK.S03.U3_ring) (a b : ℝ) (side : Bool) (m : ℕ) :
    (finiteSideJoint a b side m).map Prod.snd =
      (1 / 2 : ℝ≥0∞) • codeWindow a b side (m + 1) := by
  have hread : (finiteSideJoint a b side m).map cutRead =
      ((P191.fillingIntensity (m + 1)).prod S08.fairSide).restrict (sideCutWindow a b side m) := by
    rw [finiteSideJoint, ← Measure.restrict_map measurable_cutRead .of_discrete, cutJoint_read hRing]
  have h := congrArg (Measure.map Prod.fst) hread
  rw [Measure.map_map measurable_fst measurable_cutRead] at h
  change (finiteSideJoint a b side m).map Prod.snd = _ at h
  rw [h]
  ext S hS
  rw [Measure.map_apply measurable_fst hS, Measure.restrict_apply (measurable_fst hS)]
  have he : Prod.fst ⁻¹' S ∩ sideCutWindow a b side m =
      (S ∩ {c | S03.scaleWindow a b (m + 1) (if side then c.1.2 else c.1.1)}) ×ˢ {side} := by
    ext x
    simp only [sideCutWindow, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_prod,
      mem_singleton_iff]
    tauto
  rw [he, Measure.prod_prod, Measure.smul_apply, smul_eq_mul, codeWindow,
    Measure.restrict_apply hS]
  have hf : S08.fairSide {side} = 1 / 2 := by
    cases side <;> simp [S08.fairSide]
  rw [hf, mul_comm]

theorem finiteSideJoint_good (hRing : CriticalFK.S03.U3_ring) (a b : ℝ) (side : Bool) (m : ℕ) :
    ∀ᵐ x ∂finiteSideJoint a b side m,
      FiniteCut x.1 x.2 ∧ x.1.2.2 = side ∧ (x.1.1.1 : ℕ) = m + 1 := by
  have hm : MeasurableSet (cutRead ⁻¹' sideCutWindow a b side m) :=
    measurable_cutRead .of_discrete
  have hs : ∀ᵐ x ∂cutJoint m, (x.1.1.1 : ℕ) = m + 1 :=
    ae_of_ae_map measurable_fst.aemeasurable
      (p := fun x : FiniteMarked => (x.1.1 : ℕ) = m + 1)
      (cutJoint_fst hRing m ▸ finiteMarked_size m)
  filter_upwards [ae_restrict_of_ae (cutJoint_actual hRing m), ae_restrict_mem hm,
    ae_restrict_of_ae hs] with x hx hside hsize
  exact ⟨hx, hside.2, hsize⟩

theorem normalized_smul {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {c : ℝ≥0∞} (h0 : c ≠ 0) (ht : c ≠ ⊤) :
    normalizedFinite (c • μ) = normalizedFinite μ := by
  simp only [normalizedFinite, Measure.smul_apply, smul_eq_mul, smul_smul]
  rw [ENNReal.mul_inv (Or.inl h0) (Or.inl ht), mul_right_comm,
    ENNReal.inv_mul_cancel h0 ht, one_mul]

theorem normalized_finiteSideJoint_fst (hRing : CriticalFK.S03.U3_ring)
    (a b : ℝ) (side : Bool) (m : ℕ) :
    (normalizedFinite (finiteSideJoint a b side m)).map Prod.fst =
      normalizedFinite (finiteSideWindow a b side m) := by
  rw [map_normalized _ measurable_fst, finiteSideJoint_fst hRing]

theorem normalized_finiteSideJoint_snd (hRing : CriticalFK.S03.U3_ring)
    (a b : ℝ) (side : Bool) (m : ℕ) :
    (normalizedFinite (finiteSideJoint a b side m)).map Prod.snd =
      normalizedFinite (codeWindow a b side (m + 1)) := by
  rw [map_normalized _ measurable_snd, finiteSideJoint_snd hRing,
    normalized_smul _ (by norm_num) (by norm_num)]

#print axioms finiteSideJoint_fst
#print axioms finiteSideJoint_snd
#print axioms finiteSideJoint_good
#print axioms normalized_finiteSideJoint_snd
end CriticalFK.P495
