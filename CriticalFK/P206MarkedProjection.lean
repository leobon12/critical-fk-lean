import CriticalFK.P206ShapeProjection
import CriticalFK.P206LevelDecoder
import IGBlueprint.Lib.N30_2Ker

/-! Interior Gaussian projections with the actual real level retained. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
namespace CriticalFK.P206
open S10 Lib LQGMetric InteractingSLE.GFF

/-- Transfer an arbitrary base-null exception through an s-finite kernel. -/
theorem ae_base_compProd
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [SFinite μ] (κ : Kernel X Y) [IsSFiniteKernel κ]
    {P : X → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ x ∂μ.compProd κ, P x.1 := by
  let N := toMeasurable μ {x | ¬ P x}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hn : ∀ᵐ x ∂μ, x ∉ N := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq, N, measure_toMeasurable] using ae_iff.mp hP
  have hp := Measure.ae_compProd_of_ae_fst κ hN.compl hn
  filter_upwards [hp] with x hx
  by_contra hh
  exact hx (subset_toMeasurable _ _ hh)

/-- The harmonic remainder in the outer normalization has the same interior
harmonicity as the remainder of the canonical quotient representative. -/
theorem outer_remainder_harmonic (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p q : Bool) (B : Window) (hball : CoordinateBall B)
    (G : PlaneField → PlaneField) (U : Window)
    (hh : ∀ᵐ J ∂auxiliaryLaw, HarmonicDist (J.rep - G J.rep) (points U)) :
    ∀ᵐ x ∂doubleLaw p q B, HarmonicDist (x.lift - G x.1.rep) (points U) := by
  let := (hB p).2.2.2.1.1
  let := (hL q B hball).2.2.2.1.1
  have hh' := ae_base_compProd ((loopIntensity p).prod (markedArcIntensity q B)) hh
  have hl := P205.outer_ae hB hL p q hball
    (P := fun y => IsRealLift y.1 (liftAtWall y.1 y.2))
    ((hB p).1.2.2.2.2.2.2.1.mono fun _ h => h.1)
  filter_upwards [hh', hl] with x hx hlx
  obtain ⟨k, hk⟩ := P205.lift_eq hlx
  have he : x.lift - G x.1.rep = shift (x.1.rep - G x.1.rep) (k * commonPeriod) := by
    change liftAtWall x.1 x.2.1 - G x.1.rep = _
    rw [hk]
    unfold shift
    abel
  rw [he]
  exact N30_2Ker.harmonicDist_shift hx _

/-- On any pair of buffered shape windows, the interior noise is independent
of the full initial record and the real harmonic remainder. -/
theorem local_marked_projection (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p q : Bool) (B : Window) (hball : CoordinateBall B)
    (U V : Window) (hU : ZBAdmissible U) (hV : (points V).Nonempty)
    (hVU : V ≤ outsideOpens U ⊤)
    (E : Set S10.Wall) (F : Set ArcData) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hEV : ∀ W ∈ E, W.loop.trace ⊆ onSphere V)
    (hFV : ∀ a ∈ F, a.arc.trace ⊆ onSphere V) :
    ∃ G : PlaneField → PlaneField, ∃ ν : Measure (PairRecord × PlaneField),
      Measurable G ∧ SFinite ν ∧
      (∀ T c, G (shift T c) = G T) ∧
      IsZBGFFExtOn U ⊤ (fun J : AuxiliaryField => G J.rep) auxiliaryLaw ∧
      (∀ᵐ x ∂doubleLaw p q B, HarmonicDist (x.lift - G x.1.rep) (points U)) ∧
      ((doubleLaw p q B).restrict {x | x.outer ∈ E ∧ x.observed ∈ F}).map
        (fun x => ((initialRecord x, x.lift - G x.1.rep), G x.1.rep)) =
          ν.prod (auxiliaryLaw.map (fun J : AuxiliaryField => G J.rep)) := by
  obtain ⟨G, θ, hG, hθ, hshift, hnoise, hzero, hharm, hshape⟩ :=
    local_shape_projection hB hL p q B hball U V hU hV hVU E F hE hF hEV hFV
  obtain ⟨D, hD, hDe⟩ :=
    initial_remainder_decoder hB hL p q B hball V E F hE hF hEV hFV G hG hshift hzero
  let := hθ
  let R := fun J : AuxiliaryField => reduceField commonPeriod (J.rep - G J.rep)
  have hR : Measurable R := (N21_2Fin.measurable_reduce commonPeriod).comp
    ((measurable_field_sub_map hG).comp (N21_2Fin.measurable_rep commonPeriod_pos))
  have hN : Measurable (fun J : AuxiliaryField => G J.rep) :=
    hG.comp (N21_2Fin.measurable_rep commonPeriod_pos)
  let μ := (auxiliaryLaw.map R).compProd θ
  let ν := μ.map D
  let M := (doubleLaw p q B).restrict {x | x.outer ∈ E ∧ x.observed ∈ F}
  let S : DoubleSample → AuxiliaryField × (S10.Wall × ArcData) :=
    fun x => (x.1, (x.outer, x.observed))
  have hS : Measurable S :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.snd)
  let A : AuxiliaryField × (S10.Wall × ArcData) →
      (AuxiliaryField × (S10.Wall × ArcData)) × PlaneField :=
    fun y => ((R y.1, y.2), G y.1.rep)
  have hA : Measurable A :=
    ((hR.comp measurable_fst).prodMk measurable_snd).prodMk (hN.comp measurable_fst)
  have he : M.map (A ∘ S) = μ.prod (auxiliaryLaw.map (fun J => G J.rep)) := by
    rw [← Measure.map_map hA hS, double_shape_restrict_map hB hL p q B hball hE hF]
    exact hshape
  have hD' : Measurable (Prod.map D (id : PlaneField → PlaneField)) :=
    hD.prodMap measurable_id
  refine ⟨G, ν, hG, inferInstance, hshift, hnoise,
    outer_remainder_harmonic hB hL p q B hball G U hharm, ?_⟩
  calc
    _ = M.map (Prod.map D id ∘ (A ∘ S)) := by
      apply Measure.map_congr
      filter_upwards [hDe] with x hx
      exact congrArg (fun y => (y, G x.1.rep)) hx.symm
    _ = (M.map (A ∘ S)).map (Prod.map D id) :=
      (Measure.map_map hD' (hA.comp hS)).symm
    _ = _ := by
      rw [he, ← Measure.map_prod_map _ _ hD measurable_id, Measure.map_id]

end CriticalFK.P206
