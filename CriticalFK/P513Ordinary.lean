import CriticalFK.P513Action
import CriticalFK.P192Cutoffs
import CriticalFK.P203FieldCoordinates
import CriticalFK.P11PoleCharts
import CriticalFK.I01StatementsOrdinaryProposals
import MoT.S04C3A
import CriticalFK.P705Paint

/-! P513: disintegration of the ordinary experiment over its two fields, and quasi-invariance of the
law of the two fields under a constant shift of the height. No hypotheses: if the companion kernel
did not exist, the extended law would be zero and both statements would be empty. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical ProbabilityTheory
namespace CriticalFK.P513
open I01

theorem companion_cases :
    IsMarkovKernel fieldCompanionKernel ∨ fieldCompanionKernel = 0 := by
  by_cases h : ∃ K, FieldCompanionKernelSpec K
  · left
    rw [fieldCompanionKernel, dite_eq_left h]
    exact h.choose_spec.1
  · right
    rw [fieldCompanionKernel, dite_eq_right h]

/-- The conditioning input of the companion kernel, read from the limit. -/
def limitTarget (z : S09.SphereMarked) : ST2.State × ST3.LoopCollection := normalized z.1

theorem measurable_limitTarget : Measurable limitTarget :=
  measurable_normalized.comp measurable_fst

/-- The two fields, read from limit, height and companion. -/
def readFields (p : (S09.SphereMarked × ℝ) × S10.WallSample) : PlaneField × S10.AuxiliaryField :=
  (shift (ST2.localField 2 (limitTarget p.1.1).1.1) p.1.2, p.2.1)

theorem measurable_readFields : Measurable readFields := by
  have h1 : Measurable (fun p : (S09.SphereMarked × ℝ) × S10.WallSample =>
      (limitTarget p.1.1).1.1) :=
    continuous_fst.measurable.comp (measurable_limitTarget.comp measurable_fst.fst).fst
  exact (Lib.N25_2.measurable_shiftMap.comp
    (((P11.measurable_localField 2).comp h1).prodMk measurable_fst.snd)).prodMk measurable_snd.fst

variable {Ω : Type} [MeasurableSpace Ω]

theorem ordinaryFieldTarget_eq (x : OrdinaryData Ω) :
    ordinaryFieldTarget x = limitTarget ∘ x.limit := rfl

theorem measurable_ordinaryFieldTarget (x : OrdinaryData Ω) (hl : Measurable x.limit) :
    Measurable (ordinaryFieldTarget x) := measurable_limitTarget.comp hl

theorem measurable_ordinaryFields (x : OrdinaryData Ω) (hl : Measurable x.limit)
    (hh : Measurable x.height) : Measurable (ordinaryFields x) := by
  have hr : Measurable (fun ω : OrdinaryFieldSample Ω => ((x.limit ω.1, x.height ω.1), ω.2)) :=
    ((hl.comp measurable_fst).prodMk (hh.comp measurable_fst)).prodMk measurable_snd
  have h := measurable_readFields.comp hr
  exact h

theorem bind_eq_compProd {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [SFinite μ] (K : Kernel A B) [IsSFiniteKernel K] :
    μ.bind (fun a => (K a).map (Prod.mk a)) = μ ⊗ₘ K := by
  let κ := (Kernel.deterministic (id : A → A) measurable_id) ×ₖ K
  have he : (fun a => (K a).map (Prod.mk a)) = κ := by
    funext a
    simp only [κ, Kernel.prod_apply, Kernel.deterministic_apply, id_eq, Measure.dirac_prod]
  have hm : Measurable (fun a => (K a).map (Prod.mk a)) := he ▸ κ.measurable
  ext s hs
  rw [Measure.bind_apply hs hm.aemeasurable, Measure.compProd_apply hs]
  exact lintegral_congr fun a => Measure.map_apply measurable_prodMk_left hs

/-- The auxiliary field is drawn, with its colours, from the marked limit sphere (`P705.paintedKernel`). -/
theorem fieldLaw_eq (x : OrdinaryData Ω) [SFinite x.law] (hl : Measurable x.limit)
    [IsSFiniteKernel fieldCompanionKernel] :
    ordinaryFieldLaw x = x.law ⊗ₘ (P705.paintedKernel .marks).comap x.limit hl :=
  P705.ordinaryFieldLaw_painted x hl

theorem fieldLaw_finite (x : OrdinaryData Ω) [IsProbabilityMeasure x.law]
    (hl : Measurable x.limit) : IsFiniteMeasure (ordinaryFieldLaw x) := by
  have : IsFiniteKernel fieldCompanionKernel := by
    rcases companion_cases with h | h
    · infer_instance
    · rw [h]; infer_instance
  rw [fieldLaw_eq x hl]
  infer_instance

/-- The disintegration, from the three clauses of `IsOrdinaryExtraction` which it needs. This theorem
does not name the finite uniformization, so its axioms show that the proof is complete. -/
theorem givenFields_of_clauses [StandardBorelSpace Ω] (x : OrdinaryData Ω)
    [IsProbabilityMeasure x.law] (hl : Measurable x.limit) (hh : Measurable x.height) :
    OrdinaryGivenFieldsSpec x (ordinaryGivenFields x) := by
  have : IsFiniteMeasure (ordinaryFieldLaw x) := fieldLaw_finite x hl
  have : Nonempty Ω := x.law.nonempty_of_neZero
  have : Nonempty (OrdinaryFieldSample Ω) := 
    ⟨(Classical.arbitrary Ω, (reduceField S10.commonPeriod 0, fun _ => none))⟩
  have hex : ∃ K, OrdinaryGivenFieldsSpec x K :=
    ⟨condDistrib id (ordinaryFields x) (ordinaryFieldLaw x), inferInstance,
      (compProd_map_condDistrib (measurable_ordinaryFields x hl hh).aemeasurable
        measurable_id.aemeasurable).symm⟩
  rw [ordinaryGivenFields, dite_eq_left hex]
  exact hex.choose_spec

/-- Goal 3. -/
theorem OrdinaryGivenFields_of : I01.OrdinaryGivenFields := by
  intro Ω _ _ x hx
  have : IsProbabilityMeasure x.law := hx.2.1
  exact givenFields_of_clauses x hx.2.2.2.1 hx.2.2.2.2.1

theorem gaussian_shift (b : ℝ) :
    (gaussianReal 0 1).map (fun t => t + b) ≪ gaussianReal 0 1 := by
  rw [gaussianReal_map_add_const]
  exact (gaussianReal_absolutelyContinuous _ one_ne_zero).trans
    (gaussianReal_absolutelyContinuous' _ one_ne_zero)

/-- The reference class of the ordinary limit is preserved by shifts of the height. -/
theorem class_shift (b : ℝ) :
    ordinaryContinuumClass.map (Prod.map id (fun t => t + b)) ≪ ordinaryContinuumClass := by
  have := P192.marked_sfinite
  unfold ordinaryContinuumClass
  have hb : Measurable (fun t : ℝ => t + b) := measurable_id.add_const b
  rw [← Measure.map_prod_map _ _ measurable_id hb, Measure.map_id]
  exact Measure.AbsolutelyContinuous.rfl.prod (gaussian_shift b)

/-- Quasi-invariance, from the clauses of `IsOrdinaryExtraction` which it needs (no uniformization). -/
theorem heightShift_of_clauses (x : OrdinaryData Ω) [IsProbabilityMeasure x.law]
    (hl : Measurable x.limit) (hh : Measurable x.height)
    (a1 : x.law.map (fun ω => (x.limit ω, x.height ω)) ≪ ordinaryContinuumClass)
    (a2 : ordinaryContinuumClass ≪ x.law.map (fun ω => (x.limit ω, x.height ω))) (b : ℝ) :
    (ordinaryFieldLaw x).map (fun ω => shiftedOrdinaryFields x ω b) ≪
      (ordinaryFieldLaw x).map (ordinaryFields x) := by
  rcases companion_cases with hK | hK
  swap
  · have h0 : ordinaryFieldLaw x = 0 := by
      have : IsFiniteKernel fieldCompanionKernel := by rw [hK]; infer_instance
      rw [fieldLaw_eq x hl, P705.paintedKernel_zero _ hK]
      ext s hs
      simp
    simp [h0]
  have := P192.marked_sfinite
  have : SFinite ordinaryContinuumClass := by unfold ordinaryContinuumClass; infer_instance
  let g : Ω → S09.SphereMarked × ℝ := fun ω => (x.limit ω, x.height ω)
  have hg : Measurable g := hl.prodMk hh
  let K : Kernel (S09.SphereMarked × ℝ) S10.WallSample :=
    (P705.paintedKernel .marks).comap Prod.fst measurable_fst
  let T : S09.SphereMarked × ℝ → S09.SphereMarked × ℝ := Prod.map id (fun t => t + b)
  have hT : Measurable T := measurable_id.prodMap (measurable_id.add_const b)
  have push (μ : Measure Ω) [SFinite μ] :
      (μ ⊗ₘ K.comap g hg).map (Prod.map g id) = μ.map g ⊗ₘ K := by
    ext s hs
    rw [Measure.map_apply (hg.prodMap measurable_id) hs,
      Measure.compProd_apply ((hg.prodMap measurable_id) hs), Measure.compProd_apply hs,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hg]
    rfl
  have pushT (μ : Measure (S09.SphereMarked × ℝ)) [SFinite μ] :
      (μ ⊗ₘ K).map (Prod.map T id) = μ.map T ⊗ₘ K := by
    ext s hs
    rw [Measure.map_apply (hT.prodMap measurable_id) hs,
      Measure.compProd_apply ((hT.prodMap measurable_id) hs), Measure.compProd_apply hs,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hT]
    rfl
  have hlaw : (ordinaryFieldLaw x).map (Prod.map g id) = x.law.map g ⊗ₘ K := by
    rw [fieldLaw_eq x hl]
    exact push x.law
  have hgi : Measurable (Prod.map g id : Ω × S10.WallSample → _) := hg.prodMap measurable_id
  have e1 : (ordinaryFieldLaw x).map (ordinaryFields x) = (x.law.map g ⊗ₘ K).map readFields := by
    rw [← hlaw, Measure.map_map measurable_readFields hgi]
    rfl
  have e2 : (ordinaryFieldLaw x).map (fun ω => shiftedOrdinaryFields x ω b) =
      ((x.law.map g).map T ⊗ₘ K).map readFields := by
    rw [← pushT, ← hlaw, Measure.map_map (hT.prodMap measurable_id) hgi,
      Measure.map_map measurable_readFields ((hT.prodMap measurable_id).comp hgi)]
    congr 1
    funext ω
    exact Prod.ext (MoT.S04C3.shift_shift _ _ _) rfl
  rw [e1, e2]
  exact (((a1.map hT).trans ((class_shift b).trans a2)).compProd_left K).map measurable_readFields

/-- Goal 4. -/
theorem OrdinaryHeightQuasiInvariant_of : I01.OrdinaryHeightQuasiInvariant := by
  intro Ω _ x hx b
  have : IsProbabilityMeasure x.law := hx.2.1
  exact heightShift_of_clauses x hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2.1 hx.2.2.2.2.2.2.1 b

end CriticalFK.P513

#print axioms CriticalFK.P513.givenFields_of_clauses
#print axioms CriticalFK.P513.heightShift_of_clauses
#print axioms CriticalFK.I01.OrdinaryGivenFields
#print axioms CriticalFK.I01.OrdinaryHeightQuasiInvariant
#print axioms CriticalFK.P513.OrdinaryGivenFields_of
#print axioms CriticalFK.P513.OrdinaryHeightQuasiInvariant_of
