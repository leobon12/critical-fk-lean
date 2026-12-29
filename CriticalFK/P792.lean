import CriticalFK.P792Side
import CriticalFK.P792Push
import CriticalFK.P617Plan

/-! P792: a supplied flip readout transports the law of the cut (`P617.Gap2`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P792
open S49 ST3

local instance : PolishSpace LoopCollection := collection_polish
local instance : StandardBorelSpace LoopCollection := inferInstance
local instance : PolishSpace Loop := loop_polish
local instance : StandardBorelSpace Loop := inferInstance
local instance (W : Window) : StandardBorelSpace (Fld W) :=
  LQGMetric.standardBorelSpace_distOn W

theorem conf_inv : Conf S49.inv deletedPlane deletedPlane := by
  change Conf (fun z : ℂ => z⁻¹) deletedPlane deletedPlane
  simpa only [one_div] using S04C1.conf_inv_plane

theorem measurable_flipField : Measurable (chg 2 deletedPlane S49.inv : CField → CField) :=
  measurable_chg 2 conf_inv

theorem measurable_flipLoop : Measurable flipLoop := by
  have h : Continuous flipLoop :=
    (P12.Curve.map_uniformContinuous (X := LoopCircle) ih).continuous
  exact h.measurable

theorem measurable_flipLoops : Measurable P617.flipLoops :=
  (mapCollection_continuous ih).measurable

theorem flipLoops_flipLoops (Γ : LoopCollection) : P617.flipLoops (P617.flipLoops Γ) = Γ := by
  unfold P617.flipLoops
  rw [← P38.mapCollection_trans]
  have h : ih.trans ih = Homeomorph.refl Sphere := Homeomorph.ext ih_ih
  change mapCollection (ih.trans ih) Γ = Γ
  rw [h, P38.mapCollection_refl]

theorem flipField_flipField (h : CField) :
    chg 2 deletedPlane S49.inv (chg 2 deletedPlane S49.inv h) = h := by
  rw [chg_comp 2 conf_inv conf_inv]
  have : S49.inv ∘ S49.inv = id := funext fun z => inv_inv z
  rw [this, chg_id]

/-- Action of the inversion on a surface with loops, and with a loop. -/
def flipBase (x : CField × LoopCollection) : CField × LoopCollection :=
  (chg 2 deletedPlane S49.inv x.1, P617.flipLoops x.2)
def flipPair (x : (CField × LoopCollection) × Loop) : (CField × LoopCollection) × Loop :=
  (flipBase x.1, flipLoop x.2)

theorem measurable_flipBase : Measurable flipBase :=
  measurable_flipField.prodMap measurable_flipLoops
theorem measurable_flipPair : Measurable flipPair :=
  measurable_flipBase.prodMap measurable_flipLoop

theorem flipPair_injective : Function.Injective flipPair := by
  have h : Function.LeftInverse flipPair flipPair := fun x =>
    Prod.ext (Prod.ext (flipField_flipField _) (flipLoops_flipLoops _)) (flip_flip _)
  exact h.injective

/-- The law of the counted loop above one sample. -/
def fibre (x : CField × LoopCollection) : Measure ((CField × LoopCollection) × Loop) :=
  (counting S49.around x.2).map (Prod.mk x)

theorem fibre_apply (x : CField × LoopCollection) {A : Set ((CField × LoopCollection) × Loop)}
    (hA : MeasurableSet A) : fibre x A = counting S49.around x.2 (Prod.mk x ⁻¹' A) :=
  Measure.map_apply measurable_prodMk_left hA

theorem measurable_fibre : Measurable fibre := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have h := Kernel.measurable_kernel_prodMk_left
    (κ := (P612.countKernel P613.measurable_counting_around).comap
      (Prod.snd : CField × LoopCollection → LoopCollection) measurable_snd) hA
  convert h using 1
  funext x
  rw [fibre_apply x hA]
  rfl

/-- Counted loops around 0 avoid ∞, for almost every sample. -/
theorem counted_avoid {P : Measure (CField × LoopCollection)} {J : Measure (Rec deletedPlane)}
    (hbase : J.map Prod.fst = P.bind fibre)
    (hvalid : ∀ᵐ r ∂J, pole ∉ r.1.2.trace) :
    ∀ᵐ x ∂P, ∀ i : Occurrence x.2, S08.surroundsZero (occurrenceLoop i) →
      pole ∉ (occurrenceLoop i).trace := by
  have hm : MeasurableSet {L : Loop | pole ∉ L.trace} :=
    (P170.measurableSet_trace.preimage
      (measurable_id.prodMk (measurable_const (a := (pole : Sph))))).compl
  have h1 : ∀ᵐ q ∂J.map Prod.fst, pole ∉ q.2.trace :=
    (ae_map_iff measurable_fst.aemeasurable (hm.preimage measurable_snd)).2 hvalid
  rw [hbase] at h1
  filter_upwards [Measure.ae_ae_of_ae_bind measurable_fibre.aemeasurable h1] with x hx i hi
  by_contra hc
  have h2 : counting S49.around x.2 {L | pole ∉ L.trace}ᶜ = 0 := by
    have h3 : fibre x {q | pole ∉ q.2.trace}ᶜ = 0 := hx
    have hs : MeasurableSet {q : (CField × LoopCollection) × Loop | pole ∉ q.2.trace}ᶜ :=
      (hm.preimage measurable_snd).compl
    rwa [fibre_apply x hs] at h3
  rw [P613.counting_apply P613.measurableSet_around _ hm.compl, ENNReal.tsum_eq_zero] at h2
  have h4 := h2 i
  rw [ite_eq_left ⟨hi, not_not.2 hc⟩] at h4
  exact one_ne_zero h4

theorem base_flip {P : Measure (CField × LoopCollection)} {J : Measure (Rec deletedPlane)}
    (hbase : J.map Prod.fst = P.bind fibre) (hP : P.map flipBase = P)
    (hvalid : ∀ᵐ r ∂J, pole ∉ r.1.2.trace) :
    (J.map Prod.fst).map flipPair = P.bind fibre := by
  have h1 := counted_avoid hbase hvalid
  have h2 : ∀ᵐ x ∂P, ∀ i : Occurrence (flipBase x).2, S08.surroundsZero (occurrenceLoop i) →
      pole ∉ (occurrenceLoop i).trace :=
    ae_of_ae_map measurable_flipBase.aemeasurable (by rw [hP]; exact h1)
  rw [hbase]
  ext A hA
  rw [Measure.map_apply measurable_flipPair hA,
    Measure.bind_apply (measurable_flipPair hA) measurable_fibre.aemeasurable,
    Measure.bind_apply hA measurable_fibre.aemeasurable]
  have h3 : ∫⁻ x, fibre x A ∂P = ∫⁻ x, fibre (flipBase x) A ∂P := by
    conv_lhs => rw [← hP]
    exact lintegral_map ((Measure.measurable_coe hA).comp measurable_fibre) measurable_flipBase
  rw [h3]
  apply lintegral_congr_ae
  filter_upwards [h1, h2] with x hx hx'
  rw [fibre_apply _ (measurable_flipPair hA), fibre_apply _ hA]
  have hA' : MeasurableSet (Prod.mk (flipBase x) ⁻¹' A) := measurable_prodMk_left hA
  exact (counting_flip hx hx' hA' measurable_flipLoop).symm

theorem Gap2_of : P617.Gap2 := by
  intro hE hM hN J H T hT
  have : SFinite twoEnded := hE.2.1
  have hinv : twoEnded.map (chg 2 deletedPlane S49.inv) = twoEnded := hE.2.2.2.2.2.2
  have hwhole : S49.whole.map P617.flipLoops = S49.whole := P617.whole_inversion hM hN
  have hP : (twoEnded.prod S49.whole).map flipBase = twoEnded.prod S49.whole := by
    have h := Measure.map_prod_map twoEnded S49.whole measurable_flipField measurable_flipLoops
    rw [hinv, hwhole] at h
    exact h.symm
  rw [hinv, hwhole]
  have hflip : ∀ᵐ r ∂J, (T r).1 = flipPair r.1 ∧ (T r).2.1 = r.2.1⁻¹ := by
    filter_upwards [hT.2] with r hr
    exact ⟨Prod.ext (Prod.ext hr.1.field hr.2.1) hr.2.2.1, hr.1.loop.2⟩
  let G : Rec deletedPlane → Prop := fun r =>
    LoopHole deletedPlane pole r.1.1.1 r.1.1.2 r.1.2 r.2.1 r.rim r.core ∧
      (T r).1 = flipPair r.1 ∧ (T r).2.1 = r.2.1⁻¹
  have hG : ∀ᵐ r ∂J, G r := H.valid.and hflip
  have hi (r s : Rec deletedPlane) (hr : G r) (hs : G s) (he : T r = T s) : r = s := by
    have h1 : r.1 = s.1 := flipPair_injective (by rw [← hr.2.1, ← hs.2.1, he])
    have h2 : r.2.1 = s.2.1 := inv_injective (by
      change r.2.1⁻¹ = s.2.1⁻¹
      rw [← hr.2.2, ← hs.2.2, he])
    have hs' := hs.1
    rw [← h1, ← h2] at hs'
    exact Prod.ext h1 (Prod.ext h2
      (P612.window_cut_unique_at_root (Or.inr ⟨rfl, rfl⟩) hr.1 hs'))
  obtain ⟨hae, hint⟩ := push_of_ae_inj hT.1 hG hi
  have hbase : J.map Prod.fst = (twoEnded.prod S49.whole).bind fibre := H.base
  refine ⟨H.count, ?_, ?_, hae _ (hT.2.mono fun r hr => hr.2.2.2), ?_⟩
  · have h1 : (J.map T).map Prod.fst = (J.map Prod.fst).map flipPair := by
      rw [Measure.map_map measurable_fst hT.1, Measure.map_map measurable_flipPair measurable_fst]
      exact Measure.map_congr (hflip.mono fun r hr => hr.1)
    rw [h1]
    exact base_flip hbase hP (H.valid.mono fun r hr => valid_pole hr)
  · exact ⟨measurable_fst.aemeasurable, (measurable_fst.comp measurable_snd).aemeasurable,
      (measurable_fst.comp (measurable_snd.comp measurable_snd)).aemeasurable,
      (measurable_snd.comp (measurable_snd.comp measurable_snd)).aemeasurable⟩
  · intro F hF
    rw [hint, hint]
    have hF' : Measurable fun q : ((CField × LoopCollection) × Loop) × ℂ =>
        F (flipPair q.1, q.2⁻¹) :=
      hF.comp ((measurable_flipPair.comp measurable_fst).prodMk measurable_snd.inv)
    calc
      ∫⁻ r, F ((T r).1, (T r).2.1) ∂J = ∫⁻ r, F (flipPair r.1, r.2.1⁻¹) ∂J :=
        lintegral_congr_ae (hflip.mono fun r hr => by
          change F _ = F _
          rw [hr.1, hr.2])
      _ = ∫⁻ r, (∫⁻ t in Ico (0 : ℝ) 1,
          F (flipPair r.1, (r.chart (label 2 r.core.1 t))⁻¹)) ∂J := H.uniform _ hF'
      _ = _ := by
        apply lintegral_congr_ae
        filter_upwards [H.valid, hT.2, hflip] with r hr hr' hf
        rw [hf.1]
        exact root_flip hr hr'.2.2.2 hr'.1 hr'.2.2.1 (fun z => F (flipPair r.1, z))

#print axioms Gap2_of
end CriticalFK.P792
