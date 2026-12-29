import CriticalFK.P612Boundary

/-! P612: transport of the entire boundary length by an outside match. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P612
open S41

theorem lenM_decompose (h : HField) :
    lenM 2 h = bank 2 h .right + (bank 2 h .left).map (fun x : ℝ => -x) := by
  have hr : bank 2 h .right = (lenM 2 h).restrict (Ioi 0) := by
    simp [S41.bank, Side.sign, Measure.map_id']
  have hl : (bank 2 h .left).map (fun x : ℝ => -x) =
      (lenM 2 h).restrict (Iio 0) := by
    unfold S41.bank
    simp only [Side.sign, neg_one_mul]
    rw [Measure.restrict_map measurable_neg measurableSet_Ioi,
      Measure.map_map measurable_neg measurable_neg]
    simp only [Function.comp_def, neg_neg, Measure.map_id']
    congr 1
    ext x
    simp
  rw [hr, hl]
  have h0 : (lenM 2 h).restrict {0} = 0 := Measure.restrict_eq_zero.2 (P285.lenM_zero 2 h)
  have he : (lenM 2 h).restrict (Iic 0) = (lenM 2 h).restrict (Iio 0) := by
    rw [← Iio_union_right, Measure.restrict_union (by simp) (measurableSet_singleton 0),
      h0, add_zero]
  simpa only [compl_Ioi, he] using
    (Measure.restrict_add_restrict_compl (μ := lenM 2 h) (measurableSet_Ioi (a := 0))).symm

variable {h h' : HField} {K K' : Set ℂ} {φ : ℂ → ℂ}
variable (M : OutsideMatch h h' K K' φ) (Hh : S49.FineLengths h)
  (Hh' : S49.FineLengths h') (hK : K ⊆ H) (hK' : K' ⊆ H)

theorem bank_transport (s : Side) :
    (bank 2 h s).map (fun x : ℝ => s.sign * boundaryIso M Hh Hh' hK hK' (s.sign * x)) =
      bank 2 h' s := by
  let F := boundaryIso M Hh Hh' hK hK'
  let f := fun x : ℝ => s.sign * F (s.sign * x)
  have hz : F 0 = 0 := boundaryIso_zero M Hh Hh' hK hK'
  have hm : StrictMono f := by
    cases s
    · intro a b hab
      simpa only [f, Side.sign, neg_one_mul] using neg_lt_neg (F.strictMono (neg_lt_neg hab))
    · simpa only [f, Side.sign, one_mul] using F.strictMono
  have hs : Function.Surjective f := by
    intro y
    refine ⟨s.sign * F.symm (s.sign * y), ?_⟩
    cases s <;> simp [f, Side.sign]
  have hf0 : f 0 = 0 := by simp [f, hz]
  letI : IsFiniteMeasure (bank 2 h s) :=
    ⟨by rw [P439.bank_all]; exact (Hh s).2.1⟩
  change (bank 2 h s).map f = bank 2 h' s
  apply Measure.ext_of_Iic
  intro y
  obtain ⟨a, rfl⟩ := hs y
  rw [Measure.map_apply hm.monotone.measurable measurableSet_Iic]
  have hp : f ⁻¹' Iic (f a) = Iic a := by ext z; exact hm.le_iff_le
  rw [hp, P439.bank_Iic, P439.bank_Iic]
  by_cases ha : 0 < a
  · obtain ⟨a', ha', he, hc⟩ := M.length s a ha (real_outside hK (s.sign * a)).2
    have hfa : f a = a' := by
      have he' := congrArg Complex.re he
      change F (s.sign * a) = s.sign * a' at he'
      dsimp [f]
      rw [he']
      cases s <;> simp [Side.sign]
    rwa [hfa]
  · have ha0 : a ≤ 0 := le_of_not_gt ha
    have hfa : f a ≤ 0 := hf0 ▸ hm.monotone ha0
    simp only [Ioc_eq_empty_of_le ha0, Ioc_eq_empty_of_le hfa, measure_empty]

theorem boundary_length_transport :
    (lenM 2 h).map (boundaryIso M Hh Hh' hK hK') = lenM 2 h' := by
  let F := boundaryIso M Hh Hh' hK hK'
  have hFm : Measurable F := F.monotone.measurable
  have hr : (bank 2 h .right).map F = bank 2 h' .right := by
    simpa only [Side.sign, one_mul] using bank_transport M Hh Hh' hK hK' .right
  have hl := bank_transport M Hh Hh' hK hK' .left
  simp only [Side.sign, neg_one_mul] at hl
  change (bank 2 h .left).map (fun x => -F (-x)) = bank 2 h' .left at hl
  rw [lenM_decompose h, Measure.map_add _ _ hFm, hr, lenM_decompose h', ← hl]
  rw [Measure.map_map hFm measurable_neg,
    Measure.map_map measurable_neg
      (show Measurable (fun x => -F (-x)) from measurable_neg.comp (hFm.comp measurable_neg))]
  simp only [Function.comp_def, neg_neg]

end CriticalFK.P612
