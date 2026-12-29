import CriticalFK.P201Splice
import CriticalFK.P208FieldIndependence
import CriticalFK.P208OutsideCount

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P208
open S10 P201

/-- A complete Gaussian prescription makes a hole field independent of every
field restriction in a disjoint collar. The collar may cross the closed set;
it need not lie in a second hole. -/
theorem hole_collar_independent {U V D W C : Window}
    (hU : Bornology.IsBounded ((U : Set ℂ)))
    {κ : Measure (Fld U)} [IsProbabilityMeasure κ]
    (hD : D ≤ U) (hV : V ≤ U) (hC : C ≤ U)
    (hDV : Disjoint ((D : Set ℂ)) ((V : Set ℂ)))
    (hCV : Disjoint ((C : Set ℂ)) ((V : Set ℂ)))
    (hWe : (W : Set ℂ) = (D : Set ℂ) ∪ (V : Set ℂ))
    {m : ℂ → ℝ} (hm : Measurable m) {B : ℝ} (hB : ∀ z, |m z| ≤ B)
    (hκ : Chars κ m W) :
    IndepFun (restrictField (U := U) V) (restrictField (U := U) C) κ := by
  apply fields_independent_of_char (res_meas hV) (res_meas hC)
  intro φ ψ
  let α : Test U := asTest U φ
  let β : Test U := asTest U ψ
  have hαD : ∀ z ∈ (D : Set ℂ), α z = 0 := by
    intro z hz
    rw [show (α : ℂ → ℝ) = φ from coe_up hV φ]
    exact image_eq_zero_of_notMem_tsupport fun h => hDV.le_bot ⟨hz, φ.tsupport_subset h⟩
  have hβV : ∀ z ∈ (V : Set ℂ), β z = 0 := by
    intro z hz
    rw [show (β : ℂ → ℝ) = ψ from coe_up hC ψ]
    exact image_eq_zero_of_notMem_tsupport fun h => hCV.le_bot ⟨ψ.tsupport_subset h, hz⟩
  have hzero : ∀ (A : Window) (f : Test U), (∀ z ∈ (A : Set ℂ), f z = 0) →
      gv ((A : Set ℂ)) f = 0 := by
    intro A f hf
    have he : gv ((A : Set ℂ)) f = gv ((A : Set ℂ)) ((0 : ℝ) • f) :=
      gv_congr A fun z hz => by show _ = (0 : ℝ) * _; rw [hf z hz, zero_mul]
    rw [he, gv_smul]
    ring
  have hvar : gv ((W : Set ℂ)) (α + β) = gv ((W : Set ℂ)) α + gv ((W : Set ℂ)) β := by
    rw [hWe, gv_union hU hDV hD hV, gv_union hU hDV hD hV,
      gv_union hU hDV hD hV, hzero D α hαD, hzero V β hβV, zero_add, add_zero]
    have eD : gv ((D : Set ℂ)) (α + β) = gv ((D : Set ℂ)) β :=
      gv_congr D fun z hz => by show α z + β z = β z; rw [hαD z hz, zero_add]
    have eV : gv ((V : Set ℂ)) (α + β) = gv ((V : Set ℂ)) α :=
      gv_congr V fun z hz => by show α z + β z = α z; rw [hβV z hz, add_zero]
    rw [eD, eV, add_comm]
  have hmean : (∫ z, m z * (α + β) z) =
      (∫ z, m z * α z) + ∫ z, m z * β z := by
    rw [← integral_add (mul_int hm hB _) (mul_int hm hB _)]
    apply integral_congr_ae (ae_of_all _ fun z => ?_)
    show m z * (α z + β z) = m z * α z + m z * β z
    ring
  simp only [res_ap hV, res_ap hC]
  change (∫ T, cis (T α + T β) ∂κ) =
    (∫ T, cis (T α) ∂κ) * ∫ T, cis (T β) ∂κ
  simp_rw [← map_add]
  rw [hκ, hκ, hκ, hmean, hvar, charG_add]

/-- The Gaussian prescription restricts to any union of components. Its
mean may vary between the components. -/
theorem hole_restriction_chars {U V D W : Window}
    (hU : Bornology.IsBounded ((U : Set ℂ)))
    {κ : Measure (Fld U)} [IsProbabilityMeasure κ]
    (hD : D ≤ U) (hV : V ≤ U)
    (hDV : Disjoint ((D : Set ℂ)) ((V : Set ℂ)))
    (hWe : (W : Set ℂ) = (D : Set ℂ) ∪ (V : Set ℂ))
    {m : ℂ → ℝ} (hκ : Chars κ m W) :
    Chars (κ.map (restrictField V)) m V := by
  intro ψ
  have hi : AEStronglyMeasurable (fun T : Fld V => cis (T ψ))
      (κ.map (restrictField V)) :=
    (Lib.N27_1Fin.cis_cont.measurable.comp (meas_ev ψ)).aestronglyMeasurable
  rw [integral_map (res_meas hV).aemeasurable hi]
  simp only [res_ap hV]
  rw [hκ, hWe, gv_union hU hDV hD hV]
  have e0 : gv (D : Set ℂ) (asTest U ψ) = 0 := by
    have he : gv (D : Set ℂ) (asTest U ψ) =
        gv (D : Set ℂ) ((0 : ℝ) • asTest U ψ) :=
      gv_congr D fun z hz => by
        have hz0 : (asTest U ψ) z = 0 := by
          rw [coe_up hV]
          exact image_eq_zero_of_notMem_tsupport fun h =>
            hDV.le_bot ⟨hz, ψ.tsupport_subset h⟩
        show _ = (0 : ℝ) * _
        rw [hz0, zero_mul]
    rw [he, gv_smul]
    ring
  rw [e0, zero_add]
  congr 1
  · simp only [coe_up hV]
  · unfold gv
    rw [coe_up hV]

/-- Counting from a disjoint collar leaves the complete hole field
independent of the collar and its mark, with no normalization of the count. -/
theorem hole_collar_product {U V D W C : Window}
    (hU : Bornology.IsBounded ((U : Set ℂ)))
    {κ : Measure (Fld U)} [IsProbabilityMeasure κ]
    (hD : D ≤ U) (hV : V ≤ U) (hC : C ≤ U)
    (hDV : Disjoint ((D : Set ℂ)) ((V : Set ℂ)))
    (hCV : Disjoint ((C : Set ℂ)) ((V : Set ℂ)))
    (hWe : (W : Set ℂ) = (D : Set ℂ) ∪ (V : Set ℂ))
    {m : ℂ → ℝ} (hm : Measurable m) {B : ℝ} (hB : ∀ z, |m z| ≤ B)
    (hκ : Chars κ m W) {Z : Type*} [MeasurableSpace Z]
    (K : Kernel (Fld C) Z) [IsSFiniteKernel K] :
    (κ.compProd (K.comap (restrictField C) (res_meas hC))).map
      (fun x => (restrictField V x.1, (restrictField C x.1, x.2))) =
      (κ.map (restrictField V)).prod ((κ.map (restrictField C)).compProd K) := by
  have hpair := (indepFun_iff_map_prod_eq_prod_map_map
    (res_meas hV).aemeasurable (res_meas hC).aemeasurable).1
      (hole_collar_independent hU hD hV hC hDV hCV hWe hm hB hκ)
  exact map_compProd_local_product κ _ _ (res_meas hV) (res_meas hC) hpair
    (K.comap (restrictField C) (res_meas hC)) K (ae_of_all _ fun _ => rfl)

/-- A local counting observation in a disjoint collar preserves the whole
constant-data field in a hole, jointly with that collar and the counted mark.
The identity is finite and unnormalized, so no event of positive probability
or conditional independence after a tilt is silently assumed. -/
theorem hole_count_product {U V D W C : Window}
    (hU : Bornology.IsBounded ((U : Set ℂ)))
    {κ : Measure (Fld U)} [IsProbabilityMeasure κ]
    (hW : W ≤ U) (hD : D ≤ U) (hV : V ≤ U) (hC : C ≤ U)
    (hDV : Disjoint ((D : Set ℂ)) ((V : Set ℂ)))
    (hCV : Disjoint ((C : Set ℂ)) ((V : Set ℂ)))
    (hWe : (W : Set ℂ) = (D : Set ℂ) ∪ (V : Set ℂ))
    {m : ℂ → ℝ} (hm : Measurable m) {B : ℝ} (hB : ∀ z, |m z| ≤ B)
    {c : ℝ} (hc : ∀ z ∈ (V : Set ℂ), m z = c) (hκ : Chars κ m W)
    {Z : Type*} [MeasurableSpace Z]
    (K : Kernel (Fld C) Z) [IsSFiniteKernel K] :
    (κ.compProd (K.comap (restrictField C) (res_meas hC))).map
      (fun x => (restrictField V x.1, (restrictField C x.1, x.2))) =
    (gffLaw V (fun _ => c)).prod ((κ.map (restrictField C)).compProd K) := by
  have hpair := (indepFun_iff_map_prod_eq_prod_map_map
    (res_meas hV).aemeasurable (res_meas hC).aemeasurable).1
      (hole_collar_independent hU hD hV hC hDV hCV hWe hm hB hκ)
  have hVl := cell_law hU hW hD hV hDV hWe hc hκ
  have : IsProbabilityMeasure (gffLaw V (fun _ => c)) := by
    rw [← hVl]
    exact (Measure.isProbabilityMeasure_map_iff (res_meas hV).aemeasurable).2 inferInstance
  rw [hVl] at hpair
  exact map_compProd_local_product κ _ _ (res_meas hV) (res_meas hC) hpair
    (K.comap (restrictField C) (res_meas hC)) K (ae_of_all _ fun _ => rfl)

end CriticalFK.P208
