import CriticalFK.P91Length
import CriticalFK.P90StripLaw
import MoT.S03A5
import MoT.S08LA
import MoT.S03A2M

/-! P91: the boundary measure of a disk as an image of the length on the two rays; when it is a `CircleLength`. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6
open scoped ENNReal Classical

namespace CriticalFK.P91
open CriticalFK.S04

/-! ## The real line on the circle -/

/-- A real point on the closed disk. -/
def bd (x : ℝ) : ℂ := compactify (stripBoundary x)

theorem bd_ne {x : ℝ} (hx : x ≠ 0) : bd x = S04.cayley x := by
  unfold bd compactify
  congr 1
  unfold stripBoundary
  split_ifs with h
  · rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (abs_pos.2 hx), Complex.exp_pi_mul_I, abs_of_neg h]; simp
  · rw [add_zero, ← Complex.ofReal_exp, Real.exp_log (abs_pos.2 hx), abs_of_nonneg (not_lt.1 h)]

theorem bd_zero : bd 0 = S04.cayley 1 := by
  unfold bd compactify stripBoundary; simp

theorem measurable_bd : Measurable bd := by
  have h : Measurable compactify := by
    unfold compactify S04.cayley
    exact (Complex.measurable_exp.sub_const _).div (Complex.measurable_exp.add_const _)
  exact h.comp P90.measurable_stripBoundary

theorem den_ne (x : ℝ) : (x : ℂ) + Complex.I ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this

theorem cayley_mem (x : ℝ) : S04.cayley x ∈ boundaryCircle := by
  show ‖((x : ℂ) - Complex.I) / (x + Complex.I)‖ = 1
  have : (x : ℂ) - Complex.I = star ((x : ℂ) + Complex.I) := by simp [sub_eq_add_neg]
  rw [norm_div, this, norm_star, div_self (norm_ne_zero_iff.2 (den_ne x))]

theorem bd_mem (x : ℝ) : bd x ∈ boundaryCircle := by
  by_cases h : x = 0
  · rw [h, bd_zero]; simpa using cayley_mem 1
  · rw [bd_ne h]; exact cayley_mem x

theorem cayley_eq (x : ℝ) : S04.cayley x = 1 - 2 * Complex.I / (x + Complex.I) := by
  unfold S04.cayley
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq (den_ne x)]; ring

theorem cayley_inj {x y : ℝ} (h : S04.cayley x = S04.cayley y) : x = y := by
  rw [cayley_eq, cayley_eq, sub_right_inj, div_eq_div_iff (den_ne x) (den_ne y)] at h
  have h2 : (2 * Complex.I : ℂ) ≠ 0 := by simp
  have := mul_left_cancel₀ h2 h
  exact (Complex.ofReal_injective (add_right_cancel this)).symm

theorem continuous_cayley : Continuous fun x : ℝ => S04.cayley x := by
  unfold S04.cayley
  exact (Complex.continuous_ofReal.sub continuous_const).div (Complex.continuous_ofReal.add continuous_const) den_ne

/-- Every open set which meets the circle contains the image of a nonzero real point. -/
theorem exists_real {O : Set ℂ} (hO : IsOpen O) (h : (O ∩ boundaryCircle).Nonempty) : ∃ x : ℝ, x ≠ 0 ∧ S04.cayley x ∈ O := by
  obtain ⟨z, hz, hzc⟩ := h
  have hzn : ‖z‖ = 1 := hzc
  by_cases h1 : z = 1
  · -- the point at infinity
    have h2 : Tendsto (fun x : ℝ => S04.cayley x) atTop (𝓝 1) := by
      have h3 : Tendsto (fun x : ℝ => ((x : ℂ) + Complex.I)⁻¹) atTop (𝓝 0) := by
        refine tendsto_inv₀_cobounded.comp ?_
        exact (tendsto_add_const_cobounded _).comp (RCLike.tendsto_ofReal_atTop_cobounded ℂ)
      have h4 := (h3.const_mul (2 * Complex.I)).const_sub 1
      rw [mul_zero, sub_zero] at h4
      exact h4.congr fun x => by rw [cayley_eq, div_eq_mul_inv]
    obtain ⟨x, hx, hx0⟩ := ((h2.eventually (hO.mem_nhds (h1 ▸ hz))).and (eventually_gt_atTop 0)).exists
    exact ⟨x, hx0.ne', hx⟩
  · -- a finite point
    have h2 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 fun h => h1 h.symm
    obtain ⟨x, hx⟩ : ∃ x : ℝ, S04.cayley x = z := by
      refine ⟨(Complex.I * (1 + z) / (1 - z)).re, ?_⟩
      have him : ((Complex.I * (1 + z) / (1 - z)).re : ℂ) = Complex.I * (1 + z) / (1 - z) := by
        rw [← Complex.conj_eq_iff_re]
        have hzz : (starRingEnd ℂ) z * z = 1 := by rw [Complex.conj_mul', hzn]; simp
        have h3 : (1 : ℂ) - (starRingEnd ℂ) z ≠ 0 := by
          intro h
          apply h2
          have := congrArg (starRingEnd ℂ) h
          simpa using this
        simp only [map_div₀, map_mul, map_add, map_sub, map_one, Complex.conj_I]
        rw [div_eq_div_iff h3 h2]
        linear_combination (2 * Complex.I) * hzz
      rw [him]
      unfold S04.cayley
      have h3 : Complex.I * (1 + z) / (1 - z) + Complex.I = 2 * Complex.I / (1 - z) := by field_simp; ring
      have h4 : Complex.I * (1 + z) / (1 - z) - Complex.I = 2 * Complex.I * z / (1 - z) := by field_simp; ring
      rw [h3, h4]
      have hI := Complex.I_ne_zero
      field_simp
    have h3 : ∀ᶠ y : ℝ in 𝓝[≠] x, S04.cayley y ∈ O :=
      (continuous_cayley.tendsto x).eventually (hO.mem_nhds (by rwa [hx])) |>.filter_mono nhdsWithin_le_nhds
    have h4 : ∀ᶠ y : ℝ in 𝓝[≠] x, y ≠ 0 := by
      by_cases hx0 : x = 0
      · rw [hx0]; exact self_mem_nhdsWithin
      · exact Filter.Eventually.filter_mono nhdsWithin_le_nhds (isOpen_ne.mem_nhds hx0)
    obtain ⟨y, h5, h6⟩ := (h3.and h4).exists
    exact ⟨y, h6, h5⟩

/-- **The image of a diffuse measure of full support on the two rays is a length measure on the circle.** -/
theorem circleLength_of {m : Measure ℝ} {s : ℝ} (h0 : ∀ x, m {x} = 0) (h1 : ∀ O : Set ℝ, IsOpen O → O.Nonempty → O ⊆ {0}ᶜ → 0 < m O)
    (h2 : m univ = ENNReal.ofReal s) : CircleLength (m.map bd) s := by
  refine ⟨?_, ?_, fun z => ?_, fun O hO hne => ?_⟩
  · rw [Measure.map_apply measurable_bd measurableSet_circle.compl]
    have : bd ⁻¹' boundaryCircleᶜ = ∅ := eq_empty_of_forall_notMem fun x hx => hx (bd_mem x)
    rw [this, measure_empty]
  · rw [Measure.map_apply measurable_bd MeasurableSet.univ, preimage_univ, h2]
  · rw [Measure.map_apply measurable_bd (measurableSet_singleton z)]
    by_cases hz : ∃ x : ℝ, x ≠ 0 ∧ bd x = z
    · obtain ⟨x, hx, rfl⟩ := hz
      refine measure_mono_null (t := {0} ∪ {x}) (fun y hy => ?_) (measure_union_null (h0 0) (h0 x))
      by_cases hy0 : y = 0
      · exact Or.inl hy0
      · have hy : bd y = bd x := hy
        rw [bd_ne hy0, bd_ne hx] at hy
        exact Or.inr (cayley_inj hy)
    · refine measure_mono_null (t := {0}) (fun y hy => ?_) (h0 0)
      by_contra hy0
      exact hz ⟨y, hy0, hy⟩
  · rw [Measure.map_apply measurable_bd hO.measurableSet]
    obtain ⟨x, hx, hxO⟩ := exists_real hO hne
    refine (h1 ((fun x : ℝ => S04.cayley x) ⁻¹' O ∩ {0}ᶜ) ((hO.preimage continuous_cayley).inter isOpen_compl_singleton) ⟨x, hxO, hx⟩
      inter_subset_right).trans_le (measure_mono fun y hy => ?_)
    show bd y ∈ O
    rw [bd_ne hy.2]; exact hy.1

/-! ## The boundary measure of a state -/

theorem measurable_halfLength {γ : ℝ} (hγ : γ ≠ 2) : Measurable (halfLength γ) := by
  have h1 := ((S03A2M.choice_borel γ).2 hWin {0}ᶜ S08L.flat_zero).1
  have e : halfLength γ = fun h => ENNReal.ofReal (boundaryScale γ) • (ENNReal.ofReal (gap γ))⁻¹ • edgeLen γ {0}ᶜ h := by
    funext h; unfold halfLength boundaryInitial; rw [ite_eq_right hγ]; rfl
  rw [e]
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  exact (((Measure.measurable_coe hB).comp h1).const_mul _).const_mul _

theorem halfLength_eq {γ : ℝ} (hγ : γ ≠ 2) (h : HField) :
    halfLength γ h = (ENNReal.ofReal (boundaryScale γ) * (ENNReal.ofReal (gap γ))⁻¹) • qLen γ h := by
  unfold halfLength boundaryInitial
  rw [ite_eq_right hγ, mul_smul, show qLen γ h = edgeLen γ {0}ᶜ h from (edgeLen_half γ _ h).symm]; rfl

/-- Both boundary occurrences of the strip, from the half-plane. -/
theorem stripLength_eq (γ : ℝ) (h : StripField) :
    stripLength γ h = (halfLength γ (chg γ hWin Complex.log h)).map stripBoundary := by
  have hm := P90.measurable_stripBoundary
  unfold stripLength halfLength stripLengthInitial boundaryInitial
  rw [Measure.map_smul _ hm.aemeasurable]
  congr 1
  split_ifs with h2
  · rw [h2]; rfl
  · unfold stripBoundaryBelow stripRawBoundary boundaryBelow
    rw [Measure.map_smul _ hm.aemeasurable, show qLen γ (chg γ hWin Complex.log h) = edgeLen γ {0}ᶜ (chg γ hWin Complex.log h) from
      (edgeLen_half γ _ _).symm]

theorem lengthState_eq (γ : ℝ) (h : StripField) :
    (diskState γ h).2.2 = finiteVersion ((halfLength γ (chg γ hWin Complex.log h)).map bd) := by
  have hc : Measurable compactify := by
    unfold compactify S04.cayley
    exact (Complex.measurable_exp.sub_const _).div (Complex.measurable_exp.add_const _)
  show finiteVersion ((stripLength γ h).map compactify) = _
  rw [stripLength_eq, Measure.map_map hc P90.measurable_stripBoundary]; rfl

theorem state_circle {γ s : ℝ} {h : StripField} (H : CircleLength ((halfLength γ (chg γ hWin Complex.log h)).map bd) s) :
    CircleLength (diskState γ h).2.2 s := by
  have := CircleLength.finite H
  rw [lengthState_eq, finiteVersion_coe]; exact H

end CriticalFK.P91
