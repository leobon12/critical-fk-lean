import CriticalFK.P46Mobius
import CriticalFK.P11FiniteMarks

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P46
open ST2 P11

theorem finiteCoordinate_coe (z : ℂ) : finiteCoordinate (z : Sphere) = z :=
  finiteCoordinate_pt z

def rawTriple (x y z : Sphere) : (ℂ × ℂ) × (ℂ × ℂ) :=
  let X := finiteCoordinate x
  let Y := finiteCoordinate y
  let Z := finiteCoordinate z
  if x = pole then ((Z, Y - Z), (1, 0))
  else if y = pole then ((Z, -X), (1, -1))
  else if z = pole then ((Y - X, X), (0, 1))
  else ((Z * (Y - X), X * (Z - Y)), (Y - X, Z - Y))

theorem rawTriple_spec (x y z : Sphere) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    let t := rawTriple x y z
    t.1.1 * t.2.2 - t.1.2 * t.2.1 ≠ 0 ∧
      P10.frac t.1.1 t.1.2 t.2.1 t.2.2 (pt 0) = x ∧
      P10.frac t.1.1 t.1.2 t.2.1 t.2.2 (pt 1) = y ∧
      P10.frac t.1.1 t.1.2 t.2.1 t.2.2 pole = z := by
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => exact (hxy rfl).elim
    | coe y =>
      induction z using OnePoint.rec with
      | infty => exact (hxz rfl).elim
      | coe z =>
        have hyz' : y ≠ z := fun h => hyz (congrArg pt h)
        simp only [rawTriple, show (OnePoint.infty : Sphere) = pole from rfl, ↓reduceIte,
          finiteCoordinate_coe]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa using sub_ne_zero.mpr hyz'.symm
        · simp [pt, pole, P10.frac]
        · simp [pt, pole, P10.frac, add_sub_cancel]
        · simp [pt, pole, P10.frac]
  | coe x =>
    induction y using OnePoint.rec with
    | infty =>
      induction z using OnePoint.rec with
      | infty => exact (hyz rfl).elim
      | coe z =>
        have hxz' : x ≠ z := fun h => hxz (congrArg pt h)
        simp only [rawTriple, show (x : Sphere) ≠ pole from OnePoint.coe_ne_infty x,
          show (OnePoint.infty : Sphere) = pole from rfl, ↓reduceIte, finiteCoordinate_coe]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa [sub_eq_add_neg, add_comm] using sub_ne_zero.mpr hxz'
        · simp [pt, pole, P10.frac]
        · simp [pt, pole, P10.frac]
        · simp [pt, pole, P10.frac]
    | coe y =>
      have hxy' : x ≠ y := fun h => hxy (congrArg pt h)
      induction z using OnePoint.rec with
      | infty =>
        simp only [rawTriple, show (x : Sphere) ≠ pole from OnePoint.coe_ne_infty x,
          show (y : Sphere) ≠ pole from OnePoint.coe_ne_infty y,
          show (OnePoint.infty : Sphere) = pole from rfl, ↓reduceIte, finiteCoordinate_coe]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa using sub_ne_zero.mpr hxy'.symm
        · simp [pt, pole, P10.frac]
        · simp [pt, pole, P10.frac]
        · simp [pt, pole, P10.frac]
      | coe z =>
        have hxz' : x ≠ z := fun h => hxz (congrArg pt h)
        have hyz' : y ≠ z := fun h => hyz (congrArg pt h)
        have hyx : y - x ≠ 0 := sub_ne_zero.mpr hxy'.symm
        have hzy : z - y ≠ 0 := sub_ne_zero.mpr hyz'.symm
        have hzx : z - x ≠ 0 := sub_ne_zero.mpr hxz'.symm
        simp only [rawTriple, show (x : Sphere) ≠ pole from OnePoint.coe_ne_infty x,
          show (y : Sphere) ≠ pole from OnePoint.coe_ne_infty y,
          show (z : Sphere) ≠ pole from OnePoint.coe_ne_infty z, ↓reduceIte,
          finiteCoordinate_coe]
        refine ⟨?_, ?_, ?_, ?_⟩
        · have he : z * (y - x) * (z - y) - x * (z - y) * (y - x) =
              (y - x) * (z - y) * (z - x) := by ring
          rw [he]
          exact mul_ne_zero (mul_ne_zero hyx hzy) hzx
        · simp [P10.frac, pt, pole, hzy]
        · have he : y - x + (z - y) = z - x := by ring
          simp only [P10.frac_pt, mul_one, he, ite_eq_right hzx]
          congr 1
          apply (div_eq_iff hzx).mpr
          ring
        · simp [P10.frac, pt, pole, hyx]

theorem rawTriple_determinant {p : Fin 3 → Sphere} (hp : DistinctMarks p) :
    let t := rawTriple (p 0) (p 1) (p 2)
    t.1.1 * t.2.2 - t.1.2 * t.2.1 ≠ 0 :=
  (rawTriple_spec _ _ _
    (fun h => (by decide : (0 : Fin 3) ≠ 1) (hp h))
    (fun h => (by decide : (0 : Fin 3) ≠ 2) (hp h))
    (fun h => (by decide : (1 : Fin 3) ≠ 2) (hp h))).1

def tripleCoefficients (p : Fin 3 → Sphere) : Coefficients :=
  if hp : DistinctMarks p then
    ⟨rawTriple (p 0) (p 1) (p 2), rawTriple_determinant hp⟩
  else ⟨((1, 0), (0, 1)), by norm_num⟩

theorem measurable_rawTriple : Measurable fun p : Fin 3 → Sphere =>
    rawTriple (p 0) (p 1) (p 2) := by
  have hm (i : Fin 3) : Measurable fun p : Fin 3 → Sphere => finiteCoordinate (p i) :=
    measurable_finiteCoordinate.comp (measurable_pi_apply i)
  have he (i : Fin 3) : MeasurableSet {p : Fin 3 → Sphere | p i = pole} :=
    measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  unfold rawTriple
  exact Measurable.ite (he 0) ((hm 2).prodMk ((hm 1).sub (hm 2)) |>.prodMk measurable_const)
    (Measurable.ite (he 1) ((hm 2).prodMk (hm 0).neg |>.prodMk measurable_const)
      (Measurable.ite (he 2) (((hm 1).sub (hm 0)).prodMk (hm 0) |>.prodMk measurable_const)
        (((hm 2).mul ((hm 1).sub (hm 0))).prodMk
          ((hm 0).mul ((hm 2).sub (hm 1))) |>.prodMk
            (((hm 1).sub (hm 0)).prodMk ((hm 2).sub (hm 1))))))

theorem measurable_tripleCoefficients : Measurable tripleCoefficients := by
  apply Measurable.subtype_mk
  change Measurable fun p => (tripleCoefficients p).val
  have he : (fun p => (tripleCoefficients p).val) = fun p =>
      if DistinctMarks p then rawTriple (p 0) (p 1) (p 2) else ((1, 0), (0, 1)) := by
    funext p
    unfold tripleCoefficients
    split <;> rfl
  rw [he]
  exact Measurable.ite measurableSet_distinct measurable_rawTriple measurable_const

theorem coefficientMap_triple {p : Fin 3 → Sphere} (hp : DistinctMarks p) :
    coefficientMap (tripleCoefficients p) = normalizingMap p := by
  apply normalizingMap_unique hp _ (coefficientMap_mobius _)
  have hs := (rawTriple_spec (p 0) (p 1) (p 2)
    (fun h => (by decide : (0 : Fin 3) ≠ 1) (hp h))
    (fun h => (by decide : (0 : Fin 3) ≠ 2) (hp h))
    (fun h => (by decide : (1 : Fin 3) ≠ 2) (hp h))).2
  intro i
  rw [coefficientMap_values]
  simp only [tripleCoefficients, dif_pos hp]
  fin_cases i
  · exact hs.1
  · exact hs.2.1
  · exact hs.2.2

theorem aemeasurable_normalizing_recoordinate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (H : Ω → HMinusOne) (p : Ω → Fin 3 → Sphere)
    (hH : Measurable H) (hp : Measurable p) (hd : ∀ᵐ ω ∂P, DistinctMarks (p ω)) :
    AEMeasurable (fun ω => recoordinate 2 (H ω) (normalizingMap (p ω))) P := by
  have hQ : MoT.Q 2 = 2 := by norm_num [MoT.Q, QuantumZipper.Qc]
  have hm := (measurable_coefficient_recoordinate 2).comp
    (hH.prodMk (measurable_tripleCoefficients.comp hp))
  rw [hQ] at hm
  apply hm.aemeasurable.congr
  filter_upwards [hd] with ω hω
  change recoordinate 2 (H ω) (coefficientMap (tripleCoefficients (p ω))) = _
  rw [coefficientMap_triple hω]

end CriticalFK.P46
