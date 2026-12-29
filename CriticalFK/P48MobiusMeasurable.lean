import CriticalFK.ST2Coordinates

noncomputable section
open MeasureTheory Set Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P48
open ST2
local instance : SecondCountableTopology Sphere := P10.sphere_secondCountable

def finiteCoordinate (x : Sphere) : ℂ := x.elim 0 id

theorem measurable_finiteCoordinate : Measurable finiteCoordinate := by
  have he : MeasurableEmbedding (pt : ℂ → Sphere) :=
    OnePoint.isOpenEmbedding_coe.measurableEmbedding
  have hm := he.measurable_extend measurable_id (measurable_const (a := (0 : ℂ)))
  convert hm using 1
  funext x
  induction x using OnePoint.rec with
  | infty => simp [finiteCoordinate, Function.extend, pt]
  | coe z => exact (Function.Injective.extend_apply he.injective id (fun _ => 0) z).symm

theorem measurable_fractional :
    Measurable (fun x : (ℂ × ℂ × ℂ × ℂ) × Sphere =>
      fractional x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2) := by
  have he (a b c d : ℂ) (x : Sphere) : fractional a b c d x =
      if x = pole then (if c = 0 then pole else pt (a / c)) else
        if c * finiteCoordinate x + d = 0 then pole else
          pt ((a * finiteCoordinate x + b) / (c * finiteCoordinate x + d)) := by
    induction x using OnePoint.rec with
    | infty => simp [fractional, pole]
    | coe z => simp [fractional, finiteCoordinate, pt, pole]; rfl
  simp_rw [he]
  have hp : Measurable (pt : ℂ → Sphere) := OnePoint.continuous_coe.measurable
  have hz : Measurable (fun x : (ℂ × ℂ × ℂ × ℂ) × Sphere => finiteCoordinate x.2) :=
    measurable_finiteCoordinate.comp measurable_snd
  have ha : Measurable (fun x : (ℂ × ℂ × ℂ × ℂ) × Sphere => x.1.1) := by fun_prop
  have hb : Measurable (fun x : (ℂ × ℂ × ℂ × ℂ) × Sphere => x.1.2.1) := by fun_prop
  have hc : Measurable (fun x : (ℂ × ℂ × ℂ × ℂ) × Sphere => x.1.2.2.1) := by fun_prop
  have hd : Measurable (fun x : (ℂ × ℂ × ℂ × ℂ) × Sphere => x.1.2.2.2) := by fun_prop
  exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
    (Measurable.ite (measurableSet_eq_fun hc measurable_const) measurable_const
      (hp.comp (ha.div hc)))
    (Measurable.ite (measurableSet_eq_fun ((hc.mul hz).add hd) measurable_const)
      measurable_const (hp.comp (((ha.mul hz).add hb).div ((hc.mul hz).add hd))))

theorem measurableSet_distinctMarks : MeasurableSet {p : Fin 3 → Sphere | DistinctMarks p} := by
  simp only [DistinctMarks, Function.Injective, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, imp_false]
    exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl

theorem normalizingMap_eq_fractional {p : Fin 3 → Sphere} (hp : DistinctMarks p)
    (a b c d : ℂ) (hd : a * d - b * c ≠ 0)
    (hm : ∀ i, fractional a b c d (standardMarks i) = p i) (x : Sphere) :
    normalizingMap p x = fractional a b c d x := by
  obtain ⟨f, hf⟩ := P10.exists_frac a b c d hd
  have hn := normalizingMap_unique hp f ⟨a, b, c, d, hd, hf⟩
    (fun i => (hf _).trans (hm i))
  rw [← hn]
  exact hf x

theorem normalizingMap_of_not_distinct {p : Fin 3 → Sphere} (hp : ¬ DistinctMarks p) :
    normalizingMap p = Homeomorph.refl Sphere := by
  apply dite_eq_right
  rintro ⟨f, _, hf⟩
  apply hp
  intro i j hij
  have he := f.injective ((hf i).trans (hij.trans (hf j).symm))
  fin_cases i <;> fin_cases j <;> simp_all [standardMarks, pt, pole]

def normalizationFormula (p : Fin 3 → Sphere) (w : Sphere) : Sphere :=
  let x := finiteCoordinate (p 0)
  let y := finiteCoordinate (p 1)
  let z := finiteCoordinate (p 2)
  if p 0 = pole then fractional z (y - z) 1 0 w else
  if p 1 = pole then fractional z (-x) 1 (-1) w else
  if p 2 = pole then fractional (y - x) x 0 1 w else
    fractional (z * (y - x)) (x * (z - y)) (y - x) (z - y) w

theorem normalizingMap_triple (x y z : Sphere) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (w : Sphere) :
    normalizingMap ![x, y, z] w = normalizationFormula ![x, y, z] w := by
  have hp : DistinctMarks ![x, y, z] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => exact (hxy rfl).elim
    | coe y =>
      induction z using OnePoint.rec with
      | infty => exact (hxz rfl).elim
      | coe z =>
        have hyz' : y ≠ z := fun h => hyz (congrArg pt h)
        have hd : z * (0 : ℂ) - (y - z) * 1 ≠ 0 := by
          simpa using sub_ne_zero.mpr hyz'.symm
        simp [normalizationFormula, finiteCoordinate, pole, OnePoint.elim]
        apply normalizingMap_eq_fractional hp z (y - z) 1 0 hd
        intro i
        fin_cases i <;> simp [standardMarks, fractional, pt, pole]
  | coe x =>
    induction y using OnePoint.rec with
    | infty =>
      induction z using OnePoint.rec with
      | infty => exact (hyz rfl).elim
      | coe z =>
        have hxz' : x ≠ z := fun h => hxz (congrArg pt h)
        have hd : z * (-1 : ℂ) - (-x) * 1 ≠ 0 := by
          simpa [sub_eq_add_neg, add_comm] using sub_ne_zero.mpr hxz'
        simp [normalizationFormula, finiteCoordinate, pole, OnePoint.elim]
        apply normalizingMap_eq_fractional hp z (-x) 1 (-1) hd
        intro i
        fin_cases i <;> simp [standardMarks, fractional, pt, pole]
    | coe y =>
      have hxy' : x ≠ y := fun h => hxy (congrArg pt h)
      induction z using OnePoint.rec with
      | infty =>
        have hd : (y - x) * (1 : ℂ) - x * 0 ≠ 0 := by
          simpa using sub_ne_zero.mpr hxy'.symm
        simp [normalizationFormula, finiteCoordinate, pole, OnePoint.elim]
        apply normalizingMap_eq_fractional hp (y - x) x 0 1 hd
        intro i
        fin_cases i <;> simp [standardMarks, fractional, pt, pole]
      | coe z =>
        have hxz' : x ≠ z := fun h => hxz (congrArg pt h)
        have hyz' : y ≠ z := fun h => hyz (congrArg pt h)
        have hyx : y - x ≠ 0 := sub_ne_zero.mpr hxy'.symm
        have hzy : z - y ≠ 0 := sub_ne_zero.mpr hyz'.symm
        have hzx : z - x ≠ 0 := sub_ne_zero.mpr hxz'.symm
        have hd : z * (y - x) * (z - y) - x * (z - y) * (y - x) ≠ 0 := by
          have he : z * (y - x) * (z - y) - x * (z - y) * (y - x) =
              (y - x) * (z - y) * (z - x) := by ring
          rw [he]
          exact mul_ne_zero (mul_ne_zero hyx hzy) hzx
        simp [normalizationFormula, finiteCoordinate, pole, OnePoint.elim]
        apply normalizingMap_eq_fractional hp _ _ _ _ hd
        intro i
        fin_cases i
        · simp [standardMarks, fractional, pt, pole, hzy]
        · have he : y - x + (z - y) = z - x := by ring
          change (if (y - x) * 1 + (z - y) = 0 then pole else
            pt ((z * (y - x) * 1 + x * (z - y)) / ((y - x) * 1 + (z - y)))) = pt y
          rw [mul_one, he, ite_eq_right hzx]
          congr 1
          apply (div_eq_iff hzx).mpr
          ring
        · simp [standardMarks, fractional, pt, pole, hyx]

theorem normalizingMap_apply_formula (p : Fin 3 → Sphere) (w : Sphere) :
    normalizingMap p w = if DistinctMarks p then normalizationFormula p w else w := by
  by_cases hp : DistinctMarks p
  · rw [ite_eq_left hp]
    have he : p = ![p 0, p 1, p 2] := by ext i; fin_cases i <;> rfl
    have hxy : p 0 ≠ p 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (hp h)
    have hxz : p 0 ≠ p 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (hp h)
    have hyz : p 1 ≠ p 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (hp h)
    convert normalizingMap_triple (p 0) (p 1) (p 2) hxy hxz hyz w using 1 <;> rw [← he]
  · rw [ite_eq_right hp, normalizingMap_of_not_distinct hp]
    rfl

theorem measurable_fractional_comp {A : Type*} [MeasurableSpace A]
    {a b c d : A → ℂ} {x : A → Sphere}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (hd : Measurable d) (hx : Measurable x) :
    Measurable (fun t => fractional (a t) (b t) (c t) (d t) (x t)) :=
  measurable_fractional.comp ((ha.prodMk (hb.prodMk (hc.prodMk hd))).prodMk hx)

theorem measurable_normalizationFormula :
    Measurable (fun x : (Fin 3 → Sphere) × Sphere => normalizationFormula x.1 x.2) := by
  have hz (i : Fin 3) :
      Measurable (fun x : (Fin 3 → Sphere) × Sphere => finiteCoordinate (x.1 i)) :=
    measurable_finiteCoordinate.comp ((measurable_pi_apply i).comp measurable_fst)
  have hi (i : Fin 3) : MeasurableSet {x : (Fin 3 → Sphere) × Sphere | x.1 i = pole} :=
    measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst) measurable_const
  unfold normalizationFormula
  exact Measurable.ite (hi 0)
    (measurable_fractional_comp (hz 2) ((hz 1).sub (hz 2))
      measurable_const measurable_const measurable_snd)
    (Measurable.ite (hi 1)
      (measurable_fractional_comp (hz 2) (hz 0).neg
        measurable_const measurable_const measurable_snd)
      (Measurable.ite (hi 2)
        (measurable_fractional_comp ((hz 1).sub (hz 0)) (hz 0)
          measurable_const measurable_const measurable_snd)
        (measurable_fractional_comp ((hz 2).mul ((hz 1).sub (hz 0)))
          ((hz 0).mul ((hz 2).sub (hz 1))) ((hz 1).sub (hz 0))
          ((hz 2).sub (hz 1)) measurable_snd)))

/-- The normalization selector is jointly Borel, including colliding triples. -/
theorem measurable_normalizingMap :
    Measurable (fun x : (Fin 3 → Sphere) × Sphere => normalizingMap x.1 x.2) := by
  simp_rw [normalizingMap_apply_formula]
  exact Measurable.ite (measurableSet_distinctMarks.preimage measurable_fst)
    measurable_normalizationFormula measurable_snd

end CriticalFK.P48
