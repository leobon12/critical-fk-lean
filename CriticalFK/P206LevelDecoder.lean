import CriticalFK.P206WallDecoder
import CriticalFK.P205Palm

/-! The entire initial record, including its actual relative real level,
is read from the quotient remainder and the two observed shapes. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter IGBlueprint
namespace CriticalFK.P206
open S10 Lib

theorem double_arc_ae (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p q : Bool) (B : Window) (hball : CoordinateBall B)
    {P : AuxiliaryField × (S10.Wall × ArcData) → Prop}
    (h : ∀ᵐ x ∂arcCampbell q B, P (x.1.1.1, (x.1.2, x.2))) :
    ∀ᵐ x ∂doubleLaw p q B, P (x.1, x.2.2) := by
  let := auxiliary_standardBorel
  let := wall_standardBorel
  let := arc_standardBorel
  let := arcSample_standardBorel
  let : Nonempty ArcSample :=
    ⟨(((reduceField commonPeriod 0, fun _ => none), defaultWall), ⟨Curve.const (pt 0), 0⟩)⟩
  let := (hB p).2.2.2.1.1
  let := (hL q B hball).2.2.2.1.1
  let : SigmaFinite (arcCampbell q B) := (hL q B hball).2.2.2.2.2.1
  apply ae_conditional_product_right
  rw [(hL q B hball).2.2.2.1.2]
  exact N22_1.ae_map_pred_source_sigmaFinite
    (measurable_fst.fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)) h

theorem initial_remainder_decoder (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p q : Bool) (B : Window) (hball : CoordinateBall B)
    (O : Window) (E : Set S10.Wall) (F : Set ArcData)
    (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hEO : ∀ W ∈ E, W.loop.trace ⊆ onSphere O)
    (hFO : ∀ a ∈ F, a.arc.trace ⊆ onSphere O)
    (G : PlaneField → PlaneField) (hG : Measurable G)
    (hshift : ∀ T c, G (shift T c) = G T)
    (hzero : ∀ᵐ J ∂auxiliaryLaw, restrictField O (G J.rep) = 0) :
    ∃ D : AuxiliaryField × (S10.Wall × ArcData) → PairRecord × PlaneField,
      Measurable D ∧
      ∀ᵐ x ∂(doubleLaw p q B).restrict {x | x.outer ∈ E ∧ x.observed ∈ F},
        D (reduceField commonPeriod (x.1.rep - G x.1.rep), (x.outer, x.observed)) =
          (initialRecord x, x.lift - G x.1.rep) := by
  obtain ⟨A, hA, hAe⟩ := wall_remainder_decoder hB p O E hE hEO G hG hzero
  obtain ⟨C, hC, hCe⟩ := arc_remainder_decoder hB hL q B hball O F hF hFO
    G hG hshift hzero
  obtain ⟨φ, hφ⟩ := P205.exists_unit
  let D : AuxiliaryField × (S10.Wall × ArcData) → PairRecord × PlaneField := fun y =>
    ((y.2.1, y.2.2, integerHeight y.2.2.level +
      (A (y.2.1, y.1) φ - C (y.2.2, y.1) φ)), A (y.2.1, y.1))
  have hAm : Measurable (fun y : AuxiliaryField × (S10.Wall × ArcData) => A (y.2.1, y.1)) :=
    hA.comp (measurable_snd.fst.prodMk measurable_fst)
  have hCm : Measurable (fun y : AuxiliaryField × (S10.Wall × ArcData) => C (y.2.2, y.1)) :=
    hC.comp (measurable_snd.snd.prodMk measurable_fst)
  have hD : Measurable D :=
    (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk
      ((P205.measurable_height.comp (measurable_arcCode.snd.comp measurable_snd.snd)).add
        (((LQGMetric.measurable_distOn_apply φ).comp hAm).sub
          ((LQGMetric.measurable_distOn_apply φ).comp hCm))))).prodMk hAm
  have hA' := P205.outer_ae hB hL p q hball
    (P := fun y => y.2 ∈ E →
      A (y.2, reduceField commonPeriod (y.1.rep - G y.1.rep)) =
        liftAtWall y.1 y.2 - G y.1.rep)
    ((ae_restrict_iff' (measurable_snd hE)).mp hAe)
  have hC' := double_arc_ae hB hL p q B hball
    (P := fun y => y.2.2 ∈ F →
      C (y.2.2, reduceField commonPeriod (y.1.rep - G y.1.rep)) =
        liftAtWall y.1 y.2.1 - G y.1.rep)
    ((ae_restrict_iff' (measurable_snd hF)).mp hCe)
  have hlab := double_arc_ae hB hL p q B hball
    (P := fun y => y.2.2.level = y.2.1.level)
    ((P204.arcCampbell_supported_of hB q B (hL q B hball).1).mono fun _ hx => hx.2.2)
  refine ⟨D, hD, ?_⟩
  filter_upwards [ae_restrict_of_ae hA', ae_restrict_of_ae hC',
    ae_restrict_of_ae hlab, ae_restrict_of_ae (P205.level_ae hB hL p q hball hφ),
    ae_restrict_mem ((P205.measurable_outer hE).inter (P205.measurable_observed hF))]
    with x hx hy hz hl hm
  change D (reduceField commonPeriod (x.1.rep - G x.1.rep), (x.outer, x.observed)) = _
  dsimp only [D]
  have hxx : A (x.outer, reduceField commonPeriod (x.1.rep - G x.1.rep)) =
      x.lift - G x.1.rep := hx hm.1
  have hyy : C (x.observed, reduceField commonPeriod (x.1.rep - G x.1.rep)) =
      liftAtWall x.1 x.inner - G x.1.rep := hy hm.2
  have hzz : x.observed.level = x.inner.level := hz
  rw [hxx, hyy]
  have hc : integerHeight x.observed.level +
      ((x.lift - G x.1.rep) φ - (liftAtWall x.1 x.inner - G x.1.rep) φ) = x.level := by
    rw [hl.2.2, hzz]
    change integerHeight x.inner.level +
      ((x.lift φ - G x.1.rep φ) - (liftAtWall x.1 x.inner φ - G x.1.rep φ)) = _
    ring
  exact congrArg (fun c => ((x.outer, x.observed, c), x.lift - G x.1.rep)) hc

end CriticalFK.P206
