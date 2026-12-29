import CriticalFK.P1827Colour
import CriticalFK.K13Law
import CriticalFK.K13Borel
import CriticalFK.K13Tests
import CriticalFK.K13Roots
import CriticalFK.P192Push

/-! P1889, part 1: the blue root of an exploration is the blue side of the central loop. Here: the signed field of an
exploration is, for almost every draw, the field of a painted sample (`exploration_walls`). The sides follow in `P1889Root`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1889
open I01 S10 P705 K13 P1827

/-- `P1827.painted_ae` with a Borel set of good samples, for almost every marked sphere. -/
theorem painted_core (H : P1761.WallInputs) (h9 : S08.P5_9) : ∃ G : Set WallSample, MeasurableSet G ∧ (∀ w ∈ G, Good w) ∧
    ∀ᵐ s ∂S09.sphereMarkedLaw, ∀ᵐ w ∂paintedKernel .marks s, (w ∈ G ∧ (gaugeTarget .marks s.1).2 = unmarked w.2) ∧
      (I01.wallBlue (gaugeLoop .marks s) (gaugeMap .marks s.1 (s.1.2 0)) w ↔ I01.markBlue s) := by
  have hb := (H.six.1 false).1
  have hf := P513.FieldCompanionExtension_of H.cle H.six.1
  have : IsMarkovKernel fieldCompanionKernel := hf.1
  have : IsProbabilityMeasure (preliminaryLaw false) := hb.1
  have hup := P644.Fair.Sym.image P644.Fair.up H.cle hb
  have hF := P644.Fair.up.measurable_F
  have hu : Measurable fun w : WallSample => unmarked w.2 := hb.2.2.2.1
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (coupled_good H hb))
  obtain ⟨N', hN', hNm', hN0'⟩ := exists_measurable_superset_of_null (ae_iff.1 (coupled_good H hup))
  have hboth : ∀ᵐ w ∂preliminaryLaw false, w ∉ N ∧ P644.Fair.up.F w ∉ N' :=
    (measure_eq_zero_iff_ae_notMem.1 hN0).and (ae_of_ae_map hF.aemeasurable (measure_eq_zero_iff_ae_notMem.1 hN0'))
  have g1 {w} (h : w ∉ N) : Good w := by by_contra hc; exact h (hN hc)
  have g2 {w} (h : w ∉ N') : Good w := by by_contra hc; exact h (hN' hc)
  refine ⟨Nᶜ ∪ N'ᶜ, hNm.compl.union hNm'.compl, fun w hw => hw.elim g1 g2, ?_⟩
  filter_upwards [gauge_ae H.cle .marks (P705.companion_ae hf H.six.1 hboth), P705.good_marked H.cle h9] with s h1 h2
  have hp : Measurable (I01.paintSample (gaugeMap .marks s.1) s) :=
    (P589.Colours.paintSample_measurable .marks).comp (f := fun w : WallSample => (s,w)) measurable_prodMk_left
  have hset : MeasurableSet {w : WallSample | (w ∈ Nᶜ ∪ N'ᶜ ∧ (gaugeTarget .marks s.1).2 = unmarked w.2) ∧
      (I01.wallBlue (gaugeLoop .marks s) (gaugeMap .marks s.1 (s.1.2 0)) w ↔ I01.markBlue s)} := by
    refine ((hNm.compl.union hNm'.compl).inter (measurableSet_eq_fun measurable_const hu)).inter ?_
    exact (P589.Colours.wallBlue_measurable measurable_const measurable_const measurable_id).iff (MeasurableSet.const _)
  rw [P705.paintedKernel_apply]
  refine (ae_map_iff hp.aemeasurable hset).2 ?_
  filter_upwards [h1] with w ⟨a, b, c⟩
  have e : (gaugeTarget .marks s.1).2 = unmarked (I01.flipSample w).2 := by
    rw [P1761.flip_eq]; exact a.trans (P644.Fair.up.unmarked_F w).symm
  rw [← P1761.flip_eq] at c
  unfold I01.paintSample
  by_cases hc : I01.wallBlue (s.2.1.map (gaugeMap .marks s.1)) (gaugeMap .marks s.1 (s.1.2 0)) w ↔ I01.markBlue s
  · rw [ite_eq_left hc]; exact ⟨⟨.inl b, a⟩, hc⟩
  · rw [ite_eq_right hc]
    refine ⟨⟨.inr c, e⟩, ?_⟩
    obtain ⟨hs, ⟨i, hi⟩, -⟩ := h2
    obtain ⟨u, hu⟩ := gauge_loops .marks s.1
    have hen := (g1 b).enum
    rw [← a] at hen
    obtain ⟨V, hV, hVi⟩ := P706.occurrence_wall hen (u i)
    have hL : V.loop = gaugeLoop .marks s := by rw [hVi, hu, hi]; rfl
    have hoff : gaugeMap .marks s.1 (s.1.2 0) ∉ V.loop.trace := by
      rw [hL]
      change _ ∉ (s.2.1.map _).trace
      rw [P38.loop_map_trace, (gaugeMap .marks s.1).injective.mem_set_image, ← hi]
      exact (hs.2 i).2.2.1
    have := flip_blue (g1 b).valid (g2 c).valid hV hoff
    rw [hL] at this
    rw [this]
    change ¬ (I01.wallBlue (gaugeLoop .marks s) _ w ↔ _) at hc
    tauto

/-- A push of a composition product which keeps a reading of the first coordinate. -/
theorem push_law {A W S J : Type} [MeasurableSpace A] [MeasurableSpace W] [MeasurableSpace S] [MeasurableSpace J] {Λ : Measure A} [SFinite Λ]
    {K : Kernel A W} [IsSFiniteKernel K] {a : A → S} (ha : Measurable a) {b : W → J} (hb : Measurable b) {F : A → Measure (S × J)}
    (hF : Measurable F) (h : ∀ v, F v = (K v).map fun w => (a v,b w)) : (Λ ⊗ₘ K).map (fun p => (a p.1,b p.2)) = Λ.bind F := by
  have hΦ : Measurable fun p : A × W => (a p.1,b p.2) := (ha.comp measurable_fst).prodMk (hb.comp measurable_snd)
  refine Measure.ext fun T hT => ?_
  rw [Measure.map_apply hΦ hT, Measure.compProd_apply (hΦ hT), Measure.bind_apply hT hF.aemeasurable]
  refine lintegral_congr fun v => ?_
  rw [h, Measure.map_apply (measurable_const.prodMk hb) hT]; rfl

theorem fieldPair_push [IsSFiniteKernel fieldCompanionKernel] (v : Input) :
    fieldPair v = (paintedKernel .marks v.2.1.1).map fun w => (v.2.1,w.1) := by
  have h1 : Measurable (I01.paintSample (gaugeMap .marks v.2.1.1.1) v.2.1.1) :=
    (P589.Colours.paintSample_measurable .marks).comp (f := fun w : WallSample => (v.2.1.1,w)) measurable_prodMk_left
  have h2 : Measurable fun w : WallSample => ((v.2.1,w.1) : Sphered × AuxiliaryField) := measurable_const.prodMk measurable_fst
  rw [paintedKernel_apply, Measure.map_map h2 h1]
  rfl

/-- Input and wall sample, read as sphere with height and signed field. -/
def readPair (p : Input × WallSample) : Sphered × AuxiliaryField := (p.1.2.1,p.2.1)

theorem readPair_measurable : Measurable readPair :=
  (measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk (measurable_fst.comp measurable_snd)

theorem fieldPair_law {Λ : Measure Input} [SFinite Λ] {K : Kernel Input WallSample} [IsSFiniteKernel K]
    (h : ∀ v, fieldPair v = (K v).map fun w => (v.2.1,w.1)) : (Λ ⊗ₘ K).map readPair = Λ.bind fieldPair := by
  have h1 : Measurable fun v : Input => v.2.1 := measurable_fst.comp measurable_snd
  have h2 : Measurable fun w : WallSample => w.1 := measurable_fst
  exact push_law h1 h2 fieldPair_measurable h

/-- What a wall sample w shows of the marked sphere s, with a set G of good samples. -/
def Core (G : Set WallSample) (s : S09.SphereMarked) (w : WallSample) : Prop :=
  (w ∈ G ∧ (gaugeTarget .marks s.1).2 = unmarked w.2) ∧
    (I01.wallBlue (gaugeLoop .marks s) (gaugeMap .marks s.1 (s.1.2 0)) w ↔ I01.markBlue s)

theorem core_measurable {G : Set WallSample} (hG : MeasurableSet G) (hu : Measurable fun w : WallSample => unmarked w.2) :
    MeasurableSet {p : S09.SphereMarked × WallSample | Core G p.1 p.2} := by
  refine ((measurable_snd hG).inter (measurableSet_eq_fun ?_ (hu.comp measurable_snd))).inter ?_
  · exact ((P589.gaugeTarget_measurable .marks).comp (measurable_fst.comp measurable_fst)).snd
  · exact (P589.Colours.wallBlue_measurable ((P589.Colours.gaugeLoop_measurable .marks).comp measurable_fst)
      ((P589.Colours.gaugePoint_measurable .marks).comp measurable_fst) measurable_snd).iff (measurable_fst P589.Colours.markBlue_measurable)

/-- **The signed field of an exploration belongs to a painted sample.** -/
theorem exploration_walls (H : P1761.WallInputs) (h9 : S08.P5_9) {Λ : Measure Input} [IsFiniteMeasure Λ] (hΛ : SFinite Λ)
    (hs : OnSphere Λ)
    {q : Kernel Input Data} (hq : IsExploration q Λ) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), ∃ w : WallSample, w.1 = r.2.1.1.1 ∧ Painted .marks r.1.2.1.1 w := by
  have := hq.markov
  have hf := P513.FieldCompanionExtension_of H.cle H.six.1
  have : IsMarkovKernel fieldCompanionKernel := hf.1
  have hu : Measurable fun w : WallSample => unmarked w.2 := (H.six.1 false).1.2.2.2.1
  obtain ⟨G, hG, hG', hae⟩ := painted_core H h9
  have ms : Measurable fun v : Input => v.2.1.1 := by fun_prop
  let K : Kernel Input WallSample := (paintedKernel .marks).comap (fun v : Input => v.2.1.1) ms
  have hK : IsMarkovKernel K := Kernel.IsMarkovKernel.comap _ ms
  have hpush (v : Input) : fieldPair v = (K v).map fun w => (v.2.1,w.1) := by
    rw [Kernel.comap_apply]; exact fieldPair_push v
  have e : (Λ ⊗ₘ K).map readPair = Λ.bind fieldPair := fieldPair_law hpush
  have hw : ∀ᵐ p ∂(Λ ⊗ₘ K), Painted .marks p.1.2.1.1 p.2 := by
    have h0 : ∀ᵐ v ∂Λ, ∀ᵐ w ∂paintedKernel .marks v.2.1.1, Core G v.2.1.1 w :=
      ae_of_ae_map (f := fun v : Input => v.2.1.1) (p := fun s => ∀ᵐ w ∂paintedKernel .marks s, Core G s w) ms.aemeasurable (hs.ae_le hae)
    have h1 : MeasurableSet {p : Input × WallSample | Core G p.1.2.1.1 p.2} :=
      (core_measurable hG hu).preimage (f := fun p : Input × WallSample => (p.1.2.1.1,p.2)) ((ms.comp measurable_fst).prodMk measurable_snd)
    have h2 : ∀ᵐ p ∂(Λ ⊗ₘ K), Core G p.1.2.1.1 p.2 := (Measure.ae_compProd_iff h1).2 (h0.mono fun v hv => by
      rw [Kernel.comap_apply]; exact hv)
    exact h2.mono fun p hp => ⟨hG' _ hp.1.1, hp.1.2, hp.2⟩
  have h3 : ∀ᵐ c ∂(Λ ⊗ₘ K).map readPair, ∃ w : WallSample, w.1 = c.2 ∧ Painted .marks c.1.1 w :=
    P192.ae_map_push readPair_measurable (P := fun c => ∃ w : WallSample, w.1 = c.2 ∧ Painted .marks c.1.1 w) (hw.mono fun p hp => ⟨p.2, rfl, hp⟩)
  rw [e] at h3
  have h4 : (Λ ⊗ₘ q).map (fun r => (r.1.2.1,r.2.1.1.1)) = Λ.bind fieldPair := hq.field
  rw [← h4] at h3
  exact ae_of_ae_map (f := fun r : Input × Data => (r.1.2.1,r.2.1.1.1)) (by fun_prop) h3

end CriticalFK.P1889
