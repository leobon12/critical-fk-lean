import CriticalFK.P468CutRechart
import CriticalFK.P282Median

/-! All charts of a piece of a good cut obey boundary-length covariance. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical
namespace CriticalFK.P468
open S41 P291 MoT.S13V

theorem goodCut_outer {p : Cut} (hg : GoodCut 2 p) {d : Side → CutData}
    (hd : S41.IsCut 2 p.raw d) (s : Side) {m : ℕ} (hm : ((d s).out m).isSome)
    {B : Set ℝ} (hB : B ⊆ Ioi 0) (hBm : MeasurableSet B) :
    bank 2 (fieldAt (d s).out m) s B = lenM 2 p.1 (outerImage ((d s).piece m).F s B) := by
  obtain ⟨⟨l, h⟩, he⟩ := Option.isSome_iff_exists.1 hm
  have hl := goodCut_lists hg hd s
  rw [fieldAt_eq he]
  exact (hg.2.2.2 d hd).2.outer s m l h he 0 p.1 (fun _ => p.2)
    (by rw [hl.idx m hm]; exact raw_zero p) B hB hBm

theorem outerImage_dil (F : SphereMap) (s : Side) (a : ℝ) (B : Set ℝ) :
    outerImage (F ∘ dilation a) s B = outerImage F s ((fun x => a * x) '' B) := by
  ext v
  constructor
  · rintro ⟨x, hx, he⟩
    refine ⟨a * x, mem_image_of_mem _ hx, ?_⟩
    simpa only [Function.comp_apply, S12E1.dil_real, mul_left_comm a s.sign x] using he
  · rintro ⟨_, ⟨x, hx, rfl⟩, he⟩
    refine ⟨x, hx, ?_⟩
    simpa only [Function.comp_apply, S12E1.dil_real, mul_left_comm a s.sign x] using he

theorem goodCut_outer_dil {p : Cut} (hg : GoodCut 2 p) {d : Side → CutData}
    (hd : S41.IsCut 2 p.raw d) (s : Side) {m : ℕ} (hm : ((d s).out m).isSome)
    {a : ℝ} (ha : 0 < a) {B : Set ℝ} (hB : B ⊆ Ioi 0) (hBm : MeasurableSet B) :
    bank 2 (chg 2 hWin (mulChart a) (fieldAt (d s).out m)) s B =
      bank 2 (fieldAt (d s).out m) s ((fun x => a * x) '' B) := by
  let d' : Side → CutData := fun t => redo 2 (d t) (fun _ => a)
  have hd' : S41.IsCut 2 p.raw d' := fun t => redo_of (hd t) (fun _ => ha)
  have hm' : ((d' s).out m).isSome := by simpa only [d', redo_isSome] using hm
  rw [← redo_field (d s) (fun _ => a) hm]
  change bank 2 (fieldAt (d' s).out m) s B = _
  rw [goodCut_outer hg hd' s hm' hB hBm]
  change lenM 2 p.1 (outerImage (((d s).piece m).F ∘ dilation a) s B) = _
  rw [outerImage_dil]
  exact (goodCut_outer hg hd s hm
    (by rintro _ ⟨x, hx, rfl⟩; exact mul_pos ha (hB hx))
    ((Homeomorph.mulLeft₀ a ha.ne').measurableEmbedding.measurableSet_image.2 hBm)).symm

theorem bank_lenM {h : HField} (s : Side) {B : Set ℝ} (hB : B ⊆ Ioi 0)
    (hBm : MeasurableSet B) :
    bank 2 h s B = lenM 2 h ((fun x => s.sign * x) '' B) := by
  rw [S41.bank, Measure.restrict_apply hBm, inter_eq_left.2 hB,
    Measure.map_apply (measurable_const_mul _) hBm]
  congr 1
  exact (congrFun (Set.image_eq_preimage_of_inverse (sgn s) (sgn s)) B).symm

theorem lenM_dil_of_banks {h : HField}
    (hb : ∀ (s : Side) (a : ℝ), 0 < a → ∀ B ⊆ Ioi (0 : ℝ), MeasurableSet B →
      bank 2 (chg 2 hWin (mulChart a) h) s B = bank 2 h s ((fun x => a * x) '' B)) :
    P282.Dil 2 h := by
  intro a ha
  let μ := lenM 2 (chg 2 hWin (mulChart a) h)
  let ν := (lenM 2 h).map fun x => a⁻¹ * x
  have hv {B : Set ℝ} (hB : MeasurableSet B) : ν B = lenM 2 h ((fun x => a * x) '' B) := by
    rw [show ν = (lenM 2 h).map (fun x => a⁻¹ * x) from rfl,
      Measure.map_apply (measurable_const_mul _) hB]
    congr 1
    exact (congrFun (Set.image_eq_preimage_of_inverse
      (fun x => inv_mul_cancel_left₀ ha.ne' x) (fun x => mul_inv_cancel_left₀ ha.ne' x)) B).symm
  have hr (s : Side) : μ.restrict s.ray = ν.restrict s.ray := by
    refine (Measure.restrict_congr_meas (measurableSet_lt measurable_const (measurable_const_mul _))).2 ?_
    intro B hB hBm
    let C := (fun x => s.sign * x) '' B
    have hC : C ⊆ Ioi (0 : ℝ) := by rintro _ ⟨x, hx, rfl⟩; exact hB hx
    have hCm : MeasurableSet C := (rf s).measurableEmbedding.measurableSet_image.2 hBm
    have he : (fun x => s.sign * x) '' C = B := by
      rw [show (fun x => s.sign * x) '' C = (fun x => s.sign * (s.sign * x)) '' B from image_image _ _ _]
      simp only [sgn, image_id']
    have hAC : (fun x => a * x) '' C ⊆ Ioi (0 : ℝ) := by
      rintro _ ⟨x, hx, rfl⟩; exact mul_pos ha (hC hx)
    have hACm := (Homeomorph.mulLeft₀ a ha.ne').measurableEmbedding.measurableSet_image.2 hCm
    have he' : (fun x => s.sign * x) '' ((fun x => a * x) '' C) =
        (fun x => a * x) '' B := by
      rw [image_image, show (fun x => s.sign * (a * x)) = (fun x => a * (s.sign * x)) by funext x; ring,
        ← image_image, he]
    have hh := hb s a ha C hC hCm
    rw [bank_lenM s hC hCm, bank_lenM s hAC hACm, he, he'] at hh
    exact hh.trans (hv hBm).symm
  have h0μ : μ {0} = 0 := P110.half_zero le_rfl _
  have h0ν : ν {0} = 0 := by
    rw [hv (measurableSet_singleton _), image_singleton, mul_zero]
    exact P110.half_zero le_rfl _
  have hz : μ.restrict {0} = ν.restrict {0} := by
    rw [Measure.restrict_zero_set h0μ, Measure.restrict_zero_set h0ν]
  have hu := Measure.restrict_union_congr.2
    ⟨Measure.restrict_union_congr.2 ⟨hr .left, hr .right⟩, hz⟩
  have he : (Side.left.ray ∪ Side.right.ray) ∪ {0} = (univ : Set ℝ) := by
    ext x
    simp only [Side.ray, Side.sign, neg_one_mul, one_mul, mem_union, mem_setOf_eq,
      mem_singleton_iff, mem_univ, iff_true]
    rcases lt_trichotomy x 0 with hx | hx | hx
    · exact Or.inl (Or.inl (by linarith))
    · exact Or.inr hx
    · exact Or.inl (Or.inr hx)
  rwa [he, Measure.restrict_univ, Measure.restrict_univ] at hu

theorem goodCut_piece_dil {p : Cut} (hg : GoodCut 2 p) {d : Side → CutData}
    (hd : S41.IsCut 2 p.raw d) (s : Side) {m : ℕ} (hm : ((d s).out m).isSome) :
    P282.Dil 2 (fieldAt (d s).out m) := by
  refine lenM_dil_of_banks fun t a ha B hB hBm => ?_
  rcases side_or t s with ht | ht
  · rw [ht]
    exact goodCut_outer_dil hg hd s hm ha hB hBm
  · rw [ht]
    exact goodCut_inner_dil hg hd s hm ha hB hBm

end CriticalFK.P468

#print axioms CriticalFK.P468.goodCut_piece_dil
