import CriticalFK.P208FiniteBound
import CriticalFK.P205Lift
import CriticalFK.P209LiftLoc
import IGBlueprint.Lib.AeFactor

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal
namespace CriticalFK.P208
open S10

/-- Descent through a standard Borel observation for an s-finite source. -/
theorem aemeasurable_descend_sfinite {X Y Z : Type}
    [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure X} [SFinite μ] {r : X → Y} (hr : Measurable r)
    {f : Y → Z} (hf : AEMeasurable (f ∘ r) μ) :
    AEMeasurable f (μ.map r) := by
  rw [← sum_sfiniteSeq μ, Measure.map_sum hr.aemeasurable]
  apply aemeasurable_sum_measure_iff.mpr
  intro n
  have hn := hf.mono_measure (sfiniteSeq_le μ n)
  exact Lib.AeFactor.aemeasurable_of_factor hr hn.measurable_mk hn.ae_eq_mk.symm

theorem ae_map_sfinite {X Y : Type}
    [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    {μ : Measure X} [SFinite μ] {r : X → Y} (hr : Measurable r)
    {R : Y → Prop} (h : ∀ᵐ x ∂μ, R (r x)) : ∀ᵐ y ∂μ.map r, R y := by
  rw [← sum_sfiniteSeq μ, Measure.map_sum hr.aemeasurable, Measure.ae_sum_iff]
  intro n
  exact Lib.AeFactor.ae_map_of_ae hr ((Measure.absolutelyContinuous_of_le
    (sfiniteSeq_le μ n)).ae_le h)

theorem loop_intensity_lift_aem (hb : S10.U6_1b) (p : Bool) :
    AEMeasurable (fun x : AuxiliaryField × Wall => liftAtWall x.1 x.2)
      (auxiliaryLaw.compProd (loopIntensity p)) := by
  let := P206.palm_standardBorel
  let := P206.wall_standardBorel
  let := P206.auxiliary_standardBorel
  let : StandardBorelSpace PlaneField := standardBorelSpace_distOn _
  let : Nonempty PlaneField := ⟨0⟩
  let : SigmaFinite (wallCampbell (preliminaryLaw p)) := (hb p).1.2.2.2.2.2.1
  rw [(hb p).2.2.2.1.2]
  exact aemeasurable_descend_sfinite (measurable_fst.fst.prodMk measurable_snd)
    (P205.wall_lift_aem hb p)

theorem ae_loop_intensity_valid (hb : S10.U6_1b) (p : Bool) :
    ∀ᵐ x ∂auxiliaryLaw.compProd (loopIntensity p),
      x.2.Valid ∧ LiftAtWall x.1 x.2 (liftAtWall x.1 x.2) := by
  let := P206.palm_standardBorel
  let := P206.wall_standardBorel
  let := P206.auxiliary_standardBorel
  let : SigmaFinite (wallCampbell (preliminaryLaw p)) := (hb p).1.2.2.2.2.2.1
  rw [(hb p).2.2.2.1.2]
  exact ae_map_sfinite (measurable_fst.fst.prodMk measurable_snd) (P209.ae_valid hb p)

theorem capKernel_absolutelyContinuous {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (κ : Kernel X Y) (n : ℕ) (x : X) :
    capKernel κ n x ≪ κ x := by
  rw [capKernel_apply]
  split_ifs
  · exact Measure.AbsolutelyContinuous.rfl
  · exact Measure.AbsolutelyContinuous.zero _

/-- The exterior estimate applied to the actual counted loops and their
Palm real lifts. No selected wall map or determination statement is used. -/
theorem loop_exterior_bound (hb : S10.U6_1b) (hl : S10.L6_2) (p : Bool)
    {B U : Window} (hB : ZBAdmissible B)
    (hBU : Disjoint (closure (points B)) (points U)) (hU : (points U).Nonempty)
    {E : Set Wall} (hE : MeasurableSet E)
    (hEU : ∀ W ∈ E, W.loop.trace ⊆ onSphere U) (n : ℕ)
    {F : AuxiliaryField × Wall → ℂ}
    (hF : AEStronglyMeasurable F
      (auxiliaryLaw.compProd (capKernel ((loopIntensity p).restrict hE) n)))
    {C : ℝ} (hC : ∀ᵐ x ∂auxiliaryLaw.compProd
      (capKernel ((loopIntensity p).restrict hE) n), ‖F x‖ ≤ C)
    {G : Set (AuxiliaryField × Wall)}
    (hG : ∀ᵐ x ∂auxiliaryLaw.compProd
      (capKernel ((loopIntensity p).restrict hE) n), x ∈ G)
    (hloc : ∀ W ∈ E, ∀ J J', (J, W) ∈ G → (J', W) ∈ G → W.Valid →
      LiftAtWall J W (liftAtWall J W) → LiftAtWall J' W (liftAtWall J' W) →
      localField U J = localField U J' → F (J, W) = F (J', W))
    (φ : PlaneTest) :
    ‖∫ x, F x * cis (liftAtWall x.1 x.2 φ) ∂auxiliaryLaw.compProd
      (capKernel ((loopIntensity p).restrict hE) n)‖ ≤
      Real.exp (-(P209.cutVar B φ) / 2) * ∫ x, ‖F x‖ ∂auxiliaryLaw.compProd
        (capKernel ((loopIntensity p).restrict hE) n) := by
  let := P206.wall_standardBorel
  let : IsSFiniteKernel (loopIntensity p) := (hb p).2.2.2.1.1
  let ν := auxiliaryLaw.compProd (capKernel ((loopIntensity p).restrict hE) n)
  have hac : ν ≪ auxiliaryLaw.compProd (loopIntensity p) := by
    apply Measure.AbsolutelyContinuous.compProd_right
    exact ae_of_all _ fun J => (capKernel_absolutelyContinuous _ n J).trans
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hv : ∀ᵐ x ∂ν, x.2.Valid ∧ LiftAtWall x.1 x.2 (liftAtWall x.1 x.2) :=
    hac.ae_le (ae_loop_intensity_valid hb p)
  have hm : AEMeasurable (fun x : AuxiliaryField × Wall => liftAtWall x.1 x.2) ν :=
    (loop_intensity_lift_aem hb p).mono_ac hac
  have hmem : ∀ᵐ x ∂ν, x.2 ∈ E := by
    apply (Measure.ae_compProd_iff (measurable_snd hE)).mpr
    exact ae_of_all _ fun J =>
      (capKernel_absolutelyContinuous _ n J).ae_le (ae_restrict_mem hE)
  obtain ⟨K, hK⟩ := loop_window_local hl p U hE hEU
  have he : ν = auxiliaryLaw.compProd
      ((capKernel K n).comap (localField U) (localField_measurable U)) :=
    Measure.compProd_congr (hK.mono fun J hJ => capKernel_congr hJ n)
  let G' : Set (AuxiliaryField × Wall) := {x | x ∈ G ∧ x.2 ∈ E ∧
    x.2.Valid ∧ LiftAtWall x.1 x.2 (liftAtWall x.1 x.2)}
  have hG' : ∀ᵐ x ∂ν, x ∈ G' := by
    filter_upwards [hG, hmem, hv] with x hg he hv using ⟨hg, he, hv⟩
  change ‖∫ x, F x * cis (liftAtWall x.1 x.2 φ) ∂ν‖ ≤
    Real.exp (-(P209.cutVar B φ) / 2) * ∫ x, ‖F x‖ ∂ν
  change AEStronglyMeasurable F ν at hF
  change ∀ᵐ x ∂ν, ‖F x‖ ≤ C at hC
  rw [he] at hF hC hm hG' ⊢
  apply finite_kernel_exterior_bound hB hBU hU (capKernel K n) hF hm hC hG'
    (fun x hx _ => hx.2.2.2.1)
  intro W J J' hJ hJ' hlocal
  refine ⟨hloc W hJ.2.1 J J' hJ.1 hJ'.1 hJ.2.2.1 hJ.2.2.2 hJ'.2.2.2 hlocal, ?_⟩
  intro _ χ hχ
  exact P209.lift_local hJ.2.2.1 hJ.2.2.2 hJ'.2.2.2 (hEU W hJ.2.1) hlocal χ hχ

end CriticalFK.P208
