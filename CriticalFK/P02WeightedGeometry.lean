import CriticalFK.P02WeightedLength
import CriticalFK.P02RegularGeometry
import PositiveQMetric.S12.WeightedTopology

/-! Positive continuous weighting of any P02 local length metric. -/
noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

variable {U : Window}

def codeMetric (d : Distance U) (hd : IsLocalLengthMetric d) : PositiveQMetric.ExtMetric U :=
  ⟨d, hd.metric⟩

def codeHomeomorph (d : Distance U) (hd : IsLocalLengthMetric d) :
    U ≃ₜ (codeMetric d hd).Space where
  toEquiv := ⟨(codeMetric d hd).pt, (codeMetric d hd).val, fun _ => rfl, fun _ => rfl⟩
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
    obtain ⟨r, hr, hb⟩ := (hd.topology A).mp hA ((codeMetric d hd).val x) hx
    refine ⟨r, hr, fun y hy => hb ?_⟩
    change d ((codeMetric d hd).val x, (codeMetric d hd).val y) < r
    change d ((codeMetric d hd).val y, (codeMetric d hd).val x) < r at hy
    rwa [hd.metric.2.2.1])

theorem codeMetric_isLength (d : Distance U) (hd : IsLocalLengthMetric d) :
    (codeMetric d hd).IsLength := by
  intro x y
  have h := internalDistance_code_eq d (codeHomeomorph d hd) (fun _ _ => rfl) univ x y
  rw [image_univ_of_surjective (codeHomeomorph d hd).surjective, hd.length] at h
  exact h.symm

def weightedCode (ξ : ℝ) (f : ℂ → ℝ) (hf : Continuous f)
    (d : Distance U) (hd : IsLocalLengthMetric d) : Distance U := by
  let E := codeMetric d hd
  let w : U → ℝ := fun x => Real.exp (ξ * f x)
  have hw : Continuous (w ∘ E.val) :=
    (Real.continuous_exp.comp (continuous_const.mul (hf.comp continuous_subtype_val))).comp
      (codeHomeomorph d hd).symm.continuous
  let W := E.weighted w hw (fun _ => Real.exp_pos _)
  let e := (codeHomeomorph d hd).trans
    (E.weightedHomeomorph (codeMetric_isLength d hd) w hw (fun _ => Real.exp_pos _))
  exact ⟨W, (e.continuous.comp continuous_fst).edist (e.continuous.comp continuous_snd)⟩

theorem weightedCode_geometry (ξ : ℝ) (f : ℂ → ℝ) (hf : Continuous f)
    (d : Distance U) (hd : IsLocalLengthMetric d) :
    IsLocalLengthMetric (weightedCode ξ f hf d hd) := by
  let E := codeMetric d hd
  let w : U → ℝ := fun x => Real.exp (ξ * f x)
  have hw : Continuous (w ∘ E.val) :=
    (Real.continuous_exp.comp (continuous_const.mul (hf.comp continuous_subtype_val))).comp
      (codeHomeomorph d hd).symm.continuous
  let e := (codeHomeomorph d hd).trans
    (E.weightedHomeomorph (codeMetric_isLength d hd) w hw (fun _ => Real.exp_pos _))
  exact isLocalLengthMetric_of_homeomorph _ e (fun _ _ => rfl)
    (E.weighted_isLength w hw (fun _ => Real.exp_pos _))

theorem curveLength_weightedCode (ξ : ℝ) (f : ℂ → ℝ) (hf : Continuous f)
    (d : Distance U) (hd : IsLocalLengthMetric d) (p : C(unitInterval, U)) :
    curveLength (weightedCode ξ f hf d hd) p = weightedLength ξ f d p := by
  let E := codeMetric d hd
  let w : U → ℝ := fun x => Real.exp (ξ * f x)
  have hw : Continuous (w ∘ E.val) :=
    (Real.continuous_exp.comp (continuous_const.mul (hf.comp continuous_subtype_val))).comp
      (codeHomeomorph d hd).symm.continuous
  let W := E.weighted w hw (fun _ => Real.exp_pos _)
  rw [curveLength_code_eq _ W.pt (fun _ _ => rfl), weightedLength_eq_library]
  change W.len (extendCurve p) 0 1 = _
  rw [E.len_weighted w hw (fun _ => Real.exp_pos _)
    ((codeHomeomorph d hd).continuous.comp (continuous_extendCurve p)).continuousOn]
  rw [PositiveQMetric.ExtMetric.weightedLen, ← HigherDimLQGMetric.weightedLengthWith_edist]
  rfl

theorem weightedCode_apply (ξ : ℝ) (f : ℂ → ℝ) (hf : Continuous f)
    (d : Distance U) (hd : IsLocalLengthMetric d) (x y : U) :
    weightedCode ξ f hf d hd (x, y) = weylDistance ξ f d x y := by
  rw [← (weightedCode_geometry ξ f hf d hd).length]
  simp only [internalDistance, curveLength_weightedCode, mem_univ, implies_true, iInf_pos,
    weylDistance]

end CriticalFK.P02
