import CriticalFK.F04StandardBorel
import CriticalFK.S12DefsPrimary
import GMCTilings.Skorokhod.Discretize

/-! The path space, the primary nodes and the primary input are standard Borel.
This proves D7.1-borel, so that no closed statement needs it as a hypothesis. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace CriticalFK.I01
open CriticalFK.F04.PathSpace

theorem cadlag_scalar (w : S12.SidePath) (i : Fin 2) : IsCadlag fun t => w t i :=
  w.cadlag.continuous_comp (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous

def joinPath (p : ScalarPath × ScalarPath) : S12.SidePath where
  toFun t := WithLp.toLp 2 ![p.1.val t, p.2.val t]
  cadlag := by
    have h := (pairEquiv.symm p).property
    have he : (fun t => WithLp.toLp 2 ![p.1.val t, p.2.val t]) =
        (fun z : ℝ × ℝ => (WithLp.toLp 2 ![z.1, z.2] : EuclideanSpace ℝ (Fin 2))) ∘
          (pairEquiv.symm p).val := rfl
    rw [he]
    refine h.continuous_comp ?_
    fun_prop

def sidePathEquiv : S12.SidePath ≃ᵐ (ScalarPath × ScalarPath) where
  toFun w := (⟨fun t => w t 0, cadlag_scalar w 0⟩, ⟨fun t => w t 1, cadlag_scalar w 1⟩)
  invFun := joinPath
  left_inv w := by
    apply GMCTilings.CadlagPath.ext
    funext t
    ext i
    fin_cases i <;> rfl
  right_inv p := by rfl
  measurable_toFun := by
    have h (i : Fin 2) (t : ℝ≥0) : Measurable fun w : S12.SidePath => w t i :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.measurable.comp
        (GMCTilings.CadlagPath.measurable_eval t)
    exact ((Measurable.of_eval fun t => h 0 t).subtype_mk).prodMk
      ((Measurable.of_eval fun t => h 1 t).subtype_mk)
  measurable_invFun := by
    refine GMCTilings.CadlagPath.measurable_of_forall_eval fun t => ?_
    have h1 : Measurable fun p : ScalarPath × ScalarPath => (p.1.val t, p.2.val t) :=
      ((measurable_pi_apply t).comp (measurable_subtype_coe.comp measurable_fst)).prodMk
        ((measurable_pi_apply t).comp (measurable_subtype_coe.comp measurable_snd))
    have h2 : Continuous fun z : ℝ × ℝ => (WithLp.toLp 2 ![z.1, z.2] : EuclideanSpace ℝ (Fin 2)) := by
      fun_prop
    exact h2.measurable.comp h1

instance sidePath_standard : StandardBorelSpace S12.SidePath := standardBorel_equiv sidePathEquiv

instance sum_standard {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace α] [StandardBorelSpace β] : StandardBorelSpace (α ⊕ β) := by
  letI := upgradeStandardBorel α
  letI := upgradeStandardBorel β
  have : BorelSpace (α ⊕ β) := ⟨by
    refine le_antisymm ?_ ?_
    · intro s hs
      have h := measurableSet_sum_iff.1 hs
      have hl : @MeasurableSet _ (borel (α ⊕ β)) (Sum.inl '' (Sum.inl ⁻¹' s)) := by
        letI : MeasurableSpace (α ⊕ β) := borel _
        haveI : BorelSpace (α ⊕ β) := ⟨rfl⟩
        exact Topology.IsOpenEmbedding.inl.measurableEmbedding.measurableSet_image.2 h.1
      have hr : @MeasurableSet _ (borel (α ⊕ β)) (Sum.inr '' (Sum.inr ⁻¹' s)) := by
        letI : MeasurableSpace (α ⊕ β) := borel _
        haveI : BorelSpace (α ⊕ β) := ⟨rfl⟩
        exact Topology.IsOpenEmbedding.inr.measurableEmbedding.measurableSet_image.2 h.2
      have he : s = Sum.inl '' (Sum.inl ⁻¹' s) ∪ Sum.inr '' (Sum.inr ⁻¹' s) :=
        (Set.image_preimage_inl_union_image_preimage_inr s).symm
      rw [he]
      exact @MeasurableSet.union _ (borel _) _ _ hl hr
    · refine MeasurableSpace.generateFrom_le fun s hs => ?_
      exact measurableSet_sum_iff.2 ⟨(hs.preimage continuous_inl).measurableSet,
        (hs.preimage continuous_inr).measurableSet⟩⟩
  infer_instance

instance primaryNode_standard : StandardBorelSpace S12.PrimaryNode := inferInstance
instance primaryInput_standard : StandardBorelSpace S12.PrimaryInput := inferInstance

#print axioms primaryInput_standard

end CriticalFK.I01
