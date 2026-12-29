import CriticalFK.P02ReferenceGeometry
import PositiveQMetric.S01.Scaling

/-! Positive rescaling preserves local length geometry and internal distances. -/
noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

variable {U : Window}

def mulDistance (a : ℝ≥0∞) (ha : a ≠ ∞) (d : Distance U) : Distance U :=
  ⟨fun p => a * d p, (ENNReal.continuous_const_mul ha).comp d.continuous⟩

theorem curveLength_mulDistance (a : ℝ≥0∞) (ha : a ≠ ∞) (d : Distance U)
    (p : C(unitInterval, U)) :
    curveLength (mulDistance a ha d) p = a * curveLength d p := by
  simp only [curveLength, mulDistance, ContinuousMap.coe_mk, ENNReal.mul_iSup,
    Finset.mul_sum]

theorem internalDistance_mulDistance (a : ℝ≥0∞) (ha : a ≠ ∞) (ha0 : a ≠ 0)
    (d : Distance U) (A : Set U) (x y : U) :
    internalDistance (mulDistance a ha d) A x y = a * internalDistance d A x y := by
  simp only [internalDistance, curveLength_mulDistance, ENNReal.mul_iInf_of_ne ha0 ha]

theorem isLocalLengthMetric_mulDistance (a : ℝ) (ha : 0 < a)
    (d : Distance U) (hd : IsLocalLengthMetric d) :
    IsLocalLengthMetric (mulDistance (ENNReal.ofReal a) ENNReal.ofReal_ne_top d) := by
  let E : PositiveQMetric.ExtMetric U := ⟨d, hd.metric⟩
  let e : U ≃ₜ E.Space :=
    { toEquiv := ⟨E.pt, E.val, fun _ => rfl, fun _ => rfl⟩
      continuous_toFun := EMetric.continuous_iff.mpr (by
        intro x ε hε
        have ho : IsOpen {y : U | d (y, x) < ε} :=
          isOpen_lt (d.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
        obtain ⟨δ, hδ, hb⟩ := EMetric.mem_nhds_iff.mp
          (ho.mem_nhds (show x ∈ {y : U | d (y, x) < ε} from by
            simpa only [mem_setOf_eq, hd.metric.1] using hε))
        exact ⟨δ, hδ, fun y hy => hb hy⟩)
      continuous_invFun := continuous_def.mpr (by
        intro A hA
        apply EMetric.isOpen_iff.mpr
        intro x hx
        obtain ⟨r, hr, hb⟩ := (hd.topology A).mp hA (E.val x) hx
        refine ⟨r, hr, fun y hy => hb ?_⟩
        change d (E.val x, E.val y) < r
        change d (E.val y, E.val x) < r at hy
        rwa [hd.metric.2.2.1]) }
  let f : E.Space ≃ₜ (E.scale a ha).Space :=
    { toEquiv := E.scaleEquiv a ha
      continuous_toFun := (E.scaleEquiv_lipschitz a ha).continuous
      continuous_invFun := (E.scaleEquiv_symm_lipschitz a ha).continuous }
  apply isLocalLengthMetric_of_homeomorph _ (e.trans f) (fun _ _ => rfl)
  intro x y
  have he : ∀ x y : U,
      internalDistance (mulDistance (ENNReal.ofReal a) ENNReal.ofReal_ne_top d) univ x y =
        ENNReal.ofReal a * d (x, y) := by
    intro x y
    rw [internalDistance_mulDistance _ _ (ENNReal.ofReal_pos.mpr ha).ne', hd.length]
  have hi := internalDistance_code_eq
    (mulDistance (ENNReal.ofReal a) ENNReal.ofReal_ne_top d)
    (e.trans f) (fun _ _ => rfl) univ ((e.trans f).symm x) ((e.trans f).symm y)
  rw [image_univ_of_surjective (e.trans f).surjective,
    (e.trans f).apply_symm_apply, (e.trans f).apply_symm_apply] at hi
  exact hi.symm.trans (he _ _)

end CriticalFK.P02
