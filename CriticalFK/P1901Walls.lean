import CriticalFK.P1853Seen
import CriticalFK.P1832Hist
import CriticalFK.P1120Users
import CriticalFK.P203Walls

/-! P1901, **the loops of the sphere are walls of the signed field** (`loops_are_walls`), for every exploration of a sphere. The equation
"loops = loops of the wall map" is Borel; it holds for the painted sample of a sphere, in both colours, by `P1761.coupled_fits`. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1901
open K13 P705 P1853 P1832
open I01 (fieldCompanionKernel gaugeTarget gaugeMap)
open S10 (AuxiliaryField WallSample auxiliaryLaw preliminaryLaw walls unmarked)

/-- The loops of the sphere are the loops of the wall map. -/
def Shows (p : Sphered × AuxiliaryField) : Prop := (framed p.1.1.1).2 = unmarked (walls false p.2)

theorem coupled_shows (H : P1761.WallInputs) {Q : Measure WallSample} (hR : S10.PreliminaryCoupling false Q) :
    ∀ᵐ w ∂Q, unmarked w.2 = unmarked (walls false w.1) := by
  filter_upwards [P1761.coupled_fits H hR, hR.2.2.1] with w a b
  exact P1120.unmarked_eq_of_sameLoops b.1 a.1 a.2.1

theorem painted_shows (H : P1761.WallInputs) : ∀ᵐ s ∂S09.sphereMarkedLaw, ∀ᵐ w ∂fieldCompanionKernel (gaugeTarget .marks s.1),
    (gaugeTarget .marks s.1).2 = unmarked (walls false (I01.paintSample (gaugeMap .marks s.1) s w).1) := by
  have hb := (H.six.1 false).1
  have hf := P513.FieldCompanionExtension_of H.cle H.six.1
  have : IsMarkovKernel fieldCompanionKernel := hf.1
  have : IsProbabilityMeasure (preliminaryLaw false) := hb.1
  have hup := P644.Fair.Sym.image P644.Fair.up H.cle hb
  have a1 := coupled_shows H hb
  have a2 := ae_of_ae_map P644.Fair.up.measurable_F.aemeasurable (coupled_shows H hup)
  filter_upwards [P1827.gauge_ae H.cle .marks (P705.companion_ae hf H.six.1 (a1.and a2))] with s hs
  filter_upwards [hs] with w ⟨a, b, c⟩
  rcases P705.paintSample_cases (gaugeMap .marks s.1) s w with e | e
  · rw [e]; exact a.trans b
  · rw [e, P1761.flip_eq]; exact a.trans ((P644.Fair.up.unmarked_F w).symm.trans c)

variable {Λ : Measure Input} [IsFiniteMeasure Λ] {q : Kernel Input Data}

omit [IsFiniteMeasure Λ] in
theorem shows_ae (H : P1761.WallInputs) (hΛ : OnSphere Λ) (hq : IsExploration q Λ) : ∀ᵐ r ∂(Λ ⊗ₘ q), Shows (r.1.2.1, r.2.1.1.1) := by
  have := hq.markov
  have hf := P513.FieldCompanionExtension_of H.cle H.six.1
  have : IsMarkovKernel fieldCompanionKernel := hf.1
  have mf : Measurable fun r : Input × Data => (r.1.2.1,r.2.1.1.1) := measurable_fst.snd.fst.prodMk measurable_snd.fst.fst.fst
  have hw : Measurable (walls false) := (H.six.2.1 false).1.1
  have mN : MeasurableSet {p : Sphered × AuxiliaryField | Shows p} :=
    measurableSet_eq_fun (((P589.gaugeTarget_measurable .marks).comp (f := fun p : Sphered × AuxiliaryField => p.1.1.1) (by fun_prop)).snd)
      (P203.measurable_unmarked.comp (hw.comp measurable_snd))
  have h1 : ∀ᵐ v ∂Λ, ∀ᵐ w ∂fieldCompanionKernel (framed v.2.1.1.1), Shows (v.2.1,(K13.paintSample (frame v.2.1.1.1) v.2.1.1 w).1) :=
    ae_of_ae_map (f := fun v : Input => v.2.1.1) (by fun_prop) (hΛ.ae_le (painted_shows H))
  have h2 : (Λ ⊗ₘ q).map (fun r => (r.1.2.1,r.2.1.1.1)) {p : Sphered × AuxiliaryField | Shows p}ᶜ = 0 := by
    have h := hq.field
    change _ = Λ.bind fieldPair at h
    rw [h, Measure.bind_apply mN.compl fieldPair_measurable.aemeasurable,
      lintegral_eq_zero_iff (f := fun v => fieldPair v {p | Shows p}ᶜ) ((Measure.measurable_coe mN.compl).comp fieldPair_measurable)]
    filter_upwards [h1] with v hv
    have mp : Measurable fun w => K13.paintSample (frame v.2.1.1.1) v.2.1.1 w :=
      (P589.Colours.paintSample_measurable .marks).comp (measurable_prodMk_left (x := v.2.1.1))
    have mw : Measurable fun w => ((v.2.1,(K13.paintSample (frame v.2.1.1.1) v.2.1.1 w).1) : Sphered × AuxiliaryField) := measurable_const.prodMk mp.fst
    change fieldPair v _ = 0
    unfold fieldPair
    rw [Measure.map_apply mw mN.compl]
    exact measure_eq_zero_iff_ae_notMem.2 (hv.mono fun w h h' => h' h)
  exact (ae_of_ae_map mf.aemeasurable (measure_eq_zero_iff_ae_notMem.1 h2)).mono fun r hr => not_not.1 hr

/-- **Every loop of the sphere is a wall.** -/
theorem loops_are_walls (H : P1761.WallInputs) (hΛ : OnSphere Λ) (hq : IsExploration q Λ) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ a, (loops r.1).multiplicity a ≠ 0 → ∃ W, S10.Occurs (walls false r.2.1.1.1) W ∧ W.loop = a.val := by
  filter_upwards [shows_ae H hΛ hq, field_ae H.cle H.six (H.six.2.1 false).1.2.2 hΛ hq] with r h hv a ha
  have hE := P203.valid_enumerates_unmarked hv
  have h' : loops r.1 = unmarked (walls false r.2.1.1.1) := h
  rw [h'] at ha
  have h1 := hE a
  by_contra hn
  push Not at hn
  have h0 : ({n | ∃ W, walls false r.2.1.1.1 n = some W ∧ W.loop = a.val} : Set ℕ) = ∅ :=
    eq_empty_iff_forall_notMem.2 fun n ⟨W, hW, e⟩ => hn W ⟨n, hW⟩ e
  rw [h0, encard_empty] at h1
  exact ha (by exact_mod_cast h1)

end CriticalFK.P1901
