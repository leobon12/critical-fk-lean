import CriticalFK.P208OutsideCount
import CriticalFK.P205Palm
import CriticalFK.P209LiftLoc
import IGBlueprint.Lib.N79_1Select

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10 P202

/-- The relative constant between a real field and its normalization at
a counted wall. This definition does not select a wall configuration. -/
def realWallGap (T : PlaneField) (W : Wall) : ℝ :=
  T (Classical.choose P205.exists_unit) -
    liftAtWall (reduceField commonPeriod T) W (Classical.choose P205.exists_unit)

theorem realWallGap_eq_test {T : PlaneField} {W : Wall}
    (hT : LiftAtWall (reduceField commonPeriod T) W
      (liftAtWall (reduceField commonPeriod T) W))
    {φ : PlaneTest} (hφ : mass φ = 1) :
    realWallGap T W = T φ - liftAtWall (reduceField commonPeriod T) W φ := by
  obtain ⟨j, hj⟩ := Lib.N21_2.reduce_eq_iff.1 hT.1
  have he (ψ : PlaneTest) :
      T ψ = liftAtWall (reduceField commonPeriod T) W ψ +
        (j * commonPeriod) * mass ψ := by
    simpa only [Lib.N21_2.shift_apply] using congrArg (fun f : PlaneField => f ψ) hj
  unfold realWallGap
  rw [he (Classical.choose P205.exists_unit), Classical.choose_spec P205.exists_unit,
    he φ, hφ]
  ring

/-- The relative constant is determined by the real field in any collar
containing the counted wall, with the wall itself retained. -/
theorem realWallGap_local {H U : Window} (hHU : H ≤ U)
    {T T' : PlaneField} {W : Wall} (hW : W.Valid)
    (hH : W.loop.trace ⊆ onSphere H)
    (hT : LiftAtWall (reduceField commonPeriod T) W
      (liftAtWall (reduceField commonPeriod T) W))
    (hT' : LiftAtWall (reduceField commonPeriod T') W
      (liftAtWall (reduceField commonPeriod T') W))
    (he : restrictField U T = restrictField U T') :
    realWallGap T W = realWallGap T' W := by
  have hne : (points H).Nonempty := by
    obtain ⟨x, hx⟩ := (P209.simple_trace_nontrivial hW.1).nonempty
    obtain ⟨z, hz, -⟩ := hH hx
    exact ⟨z, hz⟩
  obtain ⟨φ, hφ, hφH⟩ := P209.exists_unit_test hne
  have hlocal : localField H (reduceField commonPeriod T) =
      localField H (reduceField commonPeriod T') := by
    rw [localField_reduce_restrict H U hHU T,
      localField_reduce_restrict H U hHU T', he]
  have hl := P209.lift_local hW hT hT' hH hlocal φ hφH
  have ht : T φ = T' φ := by
    have h := congrArg (fun f : Fld U => f (P209.testIn U φ (hφH.trans hHU))) he
    have hr (f : PlaneField) : restrictField U f (P209.testIn U φ (hφH.trans hHU)) = f φ := by
      rw [Lib.N2_3R.restrictField_apply le_top]
      exact congrArg f (Lib.N2_3.asTest_self (U := ⊤) φ)
    simpa only [hr] using h
  rw [realWallGap_eq_test hT hφ, realWallGap_eq_test hT' hφ, ht, hl]

/-- A version of Borel factorization for an almost measurable function
under an s-finite law. The good set need not itself be measurable. -/
theorem exists_factor_aem {X Y Z : Type*}
    [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    (μ : Measure X) [SFinite μ] {r : X → Y} (hr : Measurable r)
    {g : X → Z} (hg : AEMeasurable g μ) (good : X → Prop)
    (hsame : ∀ x y, good x → good y → r x = r y → g x = g y)
    (hgood : ∀ᵐ x ∂μ, good x) :
    ∃ F : Y → Z, Measurable F ∧ ∀ᵐ x ∂μ, F (r x) = g x := by
  obtain ⟨F, hF, he⟩ := Lib.N79_1Select.exists_factor hr hg.measurable_mk
    (fun x => good x ∧ g x = hg.mk g x)
    (fun x y hx hy hxy => hx.2.symm.trans ((hsame x y hx.1 hy.1 hxy).trans hy.2))
    (sfiniteSeq μ) (fun n => (Measure.absolutelyContinuous_of_le
      (sfiniteSeq_le μ n)).ae_le (hgood.and hg.ae_eq_mk))
  refine ⟨F, hF, ?_⟩
  have he' : ∀ᵐ x ∂μ, F (r x) = hg.mk g x := by
    have hsum := Measure.ae_sum_iff.mpr he
    simpa only [sum_sfiniteSeq] using hsum
  filter_upwards [he', hg.ae_eq_mk] with x hx hgx using hx.trans hgx.symm

/-- A measurable exterior reader of the relative lift in the actual
counted experiment. Null exceptional lift choices are discarded before
factorization, so no measurability of the raw choice is presumed. -/
theorem realWallGap_factors {H U : Window} (hHU : H ≤ U)
    (μ : Measure (PlaneField × Wall)) [SFinite μ]
    (hm : AEMeasurable (fun x : PlaneField × Wall =>
      liftAtWall (reduceField commonPeriod x.1) x.2) μ)
    (hv : ∀ᵐ x ∂μ, x.2.Valid ∧ x.2.loop.trace ⊆ onSphere H ∧
      LiftAtWall (reduceField commonPeriod x.1) x.2
        (liftAtWall (reduceField commonPeriod x.1) x.2)) :
    ∃ G : Fld U × Wall → ℝ, Measurable G ∧
      ∀ᵐ x ∂μ, G (restrictField U x.1, x.2) = realWallGap x.1 x.2 := by
  let := P206.wall_standardBorel
  let : StandardBorelSpace PlaneField := standardBorelSpace_distOn _
  let : StandardBorelSpace (Fld U) := standardBorelSpace_distOn _
  have hg : AEMeasurable (fun x : PlaneField × Wall => realWallGap x.1 x.2) μ :=
    ((measurable_distOn_apply _).comp measurable_fst).aemeasurable.sub
      ((measurable_distOn_apply _).comp_aemeasurable hm)
  apply exists_factor_aem μ
    (((Lib.N25_2.measurable_restrictField le_top).comp measurable_fst).prodMk measurable_snd)
    hg (fun x => x.2.Valid ∧ x.2.loop.trace ⊆ onSphere H ∧
      LiftAtWall (reduceField commonPeriod x.1) x.2
        (liftAtWall (reduceField commonPeriod x.1) x.2)) _ hv
  intro x y hx hy he
  have hw : x.2 = y.2 := congrArg (fun z : Fld U × Wall => z.2) he
  have ht : restrictField U x.1 = restrictField U y.1 :=
    congrArg (fun z : Fld U × Wall => z.1) he
  rw [← hw] at hy ⊢
  exact realWallGap_local hHU hx.1 hx.2.1 hx.2.2 hy.2.2 ht

end CriticalFK.P208
