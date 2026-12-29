import CriticalFK.P605Plan
import CriticalFK.P612CircleRotation
import CriticalFK.P291Good
import CriticalFK.P88Canon

/-! P785, part 2: the perimeter is finite (the two ends of the angle chart are seen in a chart turned by `π`), positive, and read in the outer
collar. Deterministic: for one field with a genuine nonzero critical length. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Real Classical
namespace CriticalFK.P785
open S49 P603 P612

/-! ## Finiteness -/

/-- An interval of angles near the cut has the length of the turned interval in the turned field. -/
theorem turned_mass {h : PField} {c : ℝ} (H : criticalAngles h ≠ 0) (H' : criticalAngles (chg 2 pWin (fun z => E c * z) h) ≠ 0) {B : Set ℝ}
    (hB : MeasurableSet B) (hBc : (fun x : ℝ => x + c) ⁻¹' B ⊆ overlapAngles c) :
    criticalAngles h B = criticalAngles (chg 2 pWin (fun z => E c * z) h) ((fun x : ℝ => x + c) ⁻¹' B) := by
  have mt : Measurable fun x : ℝ => x + c := measurable_id.add_const c
  have h1 := slab_rotation_local h c H H'
  have h2 := boundaryCritical_translate c (slabF 2 h) (I := Jc) isOpen_Ioo
  have h3 := congrArg (fun μ : Measure ℝ => μ ((fun x : ℝ => x + c) ⁻¹' B)) h1
  simp only [Measure.restrict_apply (mt hB), inter_eq_left.2 hBc] at h3
  have h4 : criticalAngles h B = _ := (congrArg (fun μ : Measure ℝ => μ B) h2).symm
  rw [h4]
  exact (Measure.map_apply mt hB).trans h3.symm

theorem compact_fin (h : PField) {K : Set ℝ} (hK : IsCompact K) (hJ : K ⊆ Jc) : criticalAngles h K < ⊤ :=
  (P88.critical_fin Jc (slabF 2 h)).2 K hK hJ

theorem angles_fin {h : PField} (H : criticalAngles h ≠ 0)
    (H1 : criticalAngles (chg 2 pWin (fun z => E (π : ℝ) * z) h) ≠ 0)
    (H2 : criticalAngles (chg 2 pWin (fun z => E (-π : ℝ) * z) h) ≠ 0) : criticalAngles h univ < ⊤ := by
  have hp := Real.pi_pos
  have a1 : criticalAngles h (Ioo (π / 2) π) < ⊤ := by
    rw [turned_mass H H1 measurableSet_Ioo fun x hx => ?_]
    · refine (measure_mono fun x hx => ?_).trans_lt (compact_fin _ (isCompact_Icc (a := -(π / 2)) (b := 0)) fun x hx => ?_)
      · have := hx.1; have := hx.2; constructor <;> linarith
      · constructor <;> linarith [hx.1, hx.2]
    · have a := hx.1; have b := hx.2
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, b⟩⟩
  have a2 : criticalAngles h (Ioo (-π) (-(π / 2))) < ⊤ := by
    rw [turned_mass H H2 measurableSet_Ioo fun x hx => ?_]
    · refine (measure_mono fun x hx => ?_).trans_lt (compact_fin _ (isCompact_Icc (a := 0) (b := π / 2)) fun x hx => ?_)
      · have := hx.1; have := hx.2; constructor <;> linarith
      · constructor <;> linarith [hx.1, hx.2]
    · have a := hx.1; have b := hx.2
      exact ⟨⟨by linarith, by linarith⟩, ⟨a, by linarith⟩⟩
  have a3 : criticalAngles h (Icc (-(π / 2)) (π / 2)) < ⊤ :=
    compact_fin h isCompact_Icc fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have a0 : criticalAngles h Jcᶜ = 0 := (P88.critical_fin Jc (slabF 2 h)).1
  have hU : (univ : Set ℝ) ⊆ (Jcᶜ ∪ Icc (-(π / 2)) (π / 2)) ∪ (Ioo (π / 2) π ∪ Ioo (-π) (-(π / 2))) := by
    intro x _
    by_cases hx : x ∈ Jc
    · rcases lt_or_ge (π / 2) x with h1 | h1
      · exact Or.inr (Or.inl ⟨h1, hx.2⟩)
      · rcases lt_or_ge x (-(π / 2)) with h2 | h2
        · exact Or.inr (Or.inr ⟨hx.1, h2⟩)
        · exact Or.inl (Or.inr ⟨h2, h1⟩)
    · exact Or.inl (Or.inl hx)
  refine (measure_mono hU).trans_lt ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2
    ⟨(measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨by simp [a0], a3⟩),
      (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨a1, a2⟩)⟩))

/-! ## The perimeter -/

/-- The perimeter is the total mass in the angle, in every collar. -/
theorem perim_eq {r : ℝ} (h : Fld (ringWin r)) : perim 2 h =
    ENNReal.ofReal (S04.boundaryScale 2) * S04.boundaryCritical (slab r) Jc (chg 2 (slab r) E h) univ := by
  have me : Measurable fun x : ℝ => E x := (continuous_E.comp Complex.continuous_ofReal).measurable
  have e : circleLen 2 h = ENNReal.ofReal (S04.boundaryScale 2) •
      (S04.boundaryCritical (slab r) Jc (chg 2 (slab r) E h)).map (fun x : ℝ => E x) := by
    unfold circleLen S04.boundaryInitial
    rw [ite_eq_left rfl]; rfl
  rw [perim, e, Measure.smul_apply, smul_eq_mul, Measure.map_apply me MeasurableSet.univ, preimage_univ]

theorem perim_angles (h : PField) : perim 2 h = ENNReal.ofReal (S04.boundaryScale 2) * criticalAngles h univ := perim_eq h

theorem measurable_perim {r : ℝ} (hr : r < 1) : Measurable (fun h : Fld (ringWin r) => perim 2 h) := by
  simp only [perim_eq]
  exact ((Measure.measurable_coe MeasurableSet.univ).comp ((P88.measurable_boundaryCritical (P625.flat_slab hr)).comp
    (measurable_chg 2 (P625.conf_angle r)))).const_mul _

theorem slab_le (r : ℝ) : slab r ≤ slab 0 := by
  intro z hz
  have h : z ∈ points (slab r) := hz
  rw [P625.points_slab] at h
  exact mem_slab.2 ⟨h.1, h.2.2⟩

/-- **The perimeter is read in the outer collar.** -/
theorem perim_collar {G : PField} (H : P291.CG Jc (slabF 2 G)) : perim 2 (P605.collar G) = perim 2 G := by
  have hr : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have e : chg 2 (slab (Real.exp (-1))) E (P605.collar G) =
      restrictField (slab (Real.exp (-1))) (slabF 2 G) := by
    have h1 : P605.collar G = chg 2 (ringWin (Real.exp (-1))) id G := by
      have h2 := restrict_chg 2 P605.collar_le (S03S2.conf_incl (le_refl pWin)) G
      rw [← h2]
      exact congrArg (restrictField _) (chg_id 2 G).symm
    rw [h1, chg_comp 2 (S03S2.conf_incl P605.collar_le) (P625.conf_angle _), slabF,
      restrict_chg 2 (slab_le _) conf_E]
    rfl
  have hl := P62.Boundary.limit_restrict (slab_le _) (P625.flat_slab hr) subset_rfl
    (H.spec flat_J.1) H.event
  have hc := P291.crit_eq flat_J.1 hl
  rw [perim_eq, e, hc, perim_angles, Measure.restrict_eq_self_of_ae_mem]
  · rfl
  · exact (measure_eq_zero_iff_ae_notMem.1 (H.spec flat_J.1).1).mono fun _ hx => not_not.1 hx

end CriticalFK.P785
