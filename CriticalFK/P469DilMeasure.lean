import CriticalFK.P469DilBank
import CriticalFK.P469BankEnds
import CriticalFK.P282Median
import CriticalFK.P285Bead

/-! Covariance of the whole critical boundary measure of a cut piece. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S41

theorem piece_bank_dil_Ioc {p : Cut} {d : Side → CutData} {a : ℝ}
    (hg : GoodCut 2 p) (hd : IsCut 2 p.raw d) (ha : 0 < a)
    (hF : ∀ s, chainLen 2 s.opp (d s).out < ⊤) (s : Side) {k : ℕ}
    (hk : ((d s).out k).isSome) (t : Side) (r : ℝ) :
    bank 2 (chg 2 hWin (mulChart a) (fieldAt (d s).out k)) t (Ioc 0 r) =
      bank 2 (fieldAt (d s).out k) t (Ioc 0 (a * r)) := by
  by_cases hr : 0 < r
  · rcases P291.side_or t s with ht | ht
    · rw [ht]
      exact outer_bank_dil_Ioc hg hd ha s hk r
    · rw [ht]
      exact inner_bank_dil_Ioc hg hd ha hF s hk hr
  · have hr' := le_of_not_gt hr
    have har : a * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le hr'
    rw [Ioc_eq_empty_of_le hr', Ioc_eq_empty_of_le har, measure_empty, measure_empty]

theorem piece_bank_dil {p : Cut} {d : Side → CutData} {a : ℝ}
    (hg : GoodCut 2 p) (hd : IsCut 2 p.raw d) (ha : 0 < a)
    (hF : ∀ s, chainLen 2 s.opp (d s).out < ⊤) (s : Side) {k : ℕ}
    (hk : ((d s).out k).isSome) (t : Side)
    (hf : len 2 t (fieldAt (d s).out k) < ⊤) :
    bank 2 (chg 2 hWin (mulChart a) (fieldAt (d s).out k)) t =
      (bank 2 (fieldAt (d s).out k) t).map (fun x : ℝ => a⁻¹ * x) := by
  let : IsFiniteMeasure (bank 2 (fieldAt (d s).out k) t) :=
    ⟨by rwa [← P291.len_bank]⟩
  symm
  apply Measure.ext_of_Iic
  intro r
  rw [Measure.map_apply (measurable_const_mul _) measurableSet_Iic]
  have he : (fun x : ℝ => a⁻¹ * x) ⁻¹' Iic r = Iic (a * r) := by
    ext x
    simp only [mem_preimage, mem_Iic, inv_mul_eq_div, div_le_iff₀ ha]
    rw [mul_comm]
  rw [he, bank_Iic, bank_Iic, piece_bank_dil_Ioc hg hd ha hF s hk t r]

theorem bank_reflect (h : HField) (s : Side) :
    (bank 2 h s).map (fun x : ℝ => s.sign * x) = (lenM 2 h).restrict s.ray := by
  unfold S41.bank
  rw [Measure.restrict_map (measurable_const_mul _) measurableSet_Ioi,
    Measure.map_map (measurable_const_mul _) (measurable_const_mul _)]
  have he : (fun x : ℝ => s.sign * x) ∘ (fun x : ℝ => s.sign * x) = id :=
    funext fun x => P291.sgn s x
  rw [he, Measure.map_id]
  congr 1

theorem lenM_banks (h : HField) :
    lenM 2 h = (bank 2 h .left).map (fun x : ℝ => -x) + bank 2 h .right := by
  have hl := bank_reflect h .left
  have hr := bank_reflect h .right
  simp only [Side.sign, neg_one_mul] at hl
  simp only [Side.sign, one_mul] at hr
  rw [show (fun x : ℝ => x) = id from rfl, Measure.map_id] at hr
  rw [hl, hr, P285.ray_left, P285.ray_right]
  have hd : Disjoint (Iio (0 : ℝ)) (Ioi 0) :=
    disjoint_left.2 (fun x hx hy => lt_asymm (show x < 0 from hx) (show 0 < x from hy))
  rw [← Measure.restrict_union hd measurableSet_Ioi]
  have he : Iio (0 : ℝ) ∪ Ioi 0 = ({0} : Set ℝ)ᶜ := by
    ext x
    simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff]
    exact ne_iff_lt_or_gt.symm
  rw [he]
  symm
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  change lenM 2 h ({0}ᶜ)ᶜ = 0
  simpa only [compl_compl] using P285.lenM_zero 2 h

theorem piece_length_dil {p : Cut} {d : Side → CutData}
    (hg : GoodCut 2 p) (hd : IsCut 2 p.raw d)
    (hF : ∀ s, chainLen 2 s.opp (d s).out < ⊤) (s : Side) {k : ℕ}
    (hk : ((d s).out k).isSome)
    (hf : ∀ t, len 2 t (fieldAt (d s).out k) < ⊤) :
    P282.Dil 2 (fieldAt (d s).out k) := by
  intro a ha
  rw [lenM_banks, lenM_banks, piece_bank_dil hg hd ha hF s hk .left (hf .left),
    piece_bank_dil hg hd ha hF s hk .right (hf .right),
    Measure.map_add _ _ (measurable_const_mul _),
    Measure.map_map (measurable_neg) (measurable_const_mul _),
    Measure.map_map (measurable_const_mul _) measurable_neg]
  congr 2
  funext x
  simp only [Function.comp_apply, mul_neg]

end CriticalFK.P469

#print axioms CriticalFK.P469.piece_length_dil
