import CriticalFK.P1895Classes
import CriticalFK.P1895Copies
import CriticalFK.P1895Selected
import CriticalFK.P1853Seen
import CriticalFK.P1761Walls
import CriticalFK.P1864Match
import CriticalFK.P1868Use
import CriticalFK.K13OneLaw

/-! P1895: **the repaired `P1868.Gap3`** (window connected): the directions of the loops in a window leave finitely many signed fields on every smaller window. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1895
open I01 S10 P1761 P1758
open K13 (Input Data Sphered IsExploration fieldPair fieldPair_measurable frame)
open P705 (paintedKernel paintedKernel_apply)

section law
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

/-- Loops of a field, and those of the input. -/
def Shown (p : Sphered × AuxiliaryField) : Prop := unmarked (walls false p.2) = (gaugeTarget .marks p.1.1.1).2

theorem shown_measurable (h6 : S10.P6_1) : MeasurableSet {p | Shown p} := by
  have mw : Measurable fun J : AuxiliaryField => walls false J := (h6.2.1 false).1.1
  exact measurableSet_eq_fun ((P203.measurable_unmarked.comp mw).comp measurable_snd) ((P589.gaugeTarget_measurable .marks).comp (by fun_prop)).snd

/-- The painted walls are valid. -/
theorem painted_valid (H : WallInputs) (hx : IsSurface .free x) : ∀ᵐ s ∂painted (inputLaw x), ValidSystem false s.2.2 := by
  have hb := (H.six.1 false).1
  have hf := P513.FieldCompanionExtension_of H.cle H.six.1
  have : IsMarkovKernel fieldCompanionKernel := hf.1
  have : IsProbabilityMeasure (preliminaryLaw false) := hb.1
  have hup := P644.Fair.Sym.image P644.Fair.up H.cle hb
  have hF := P644.Fair.up.measurable_F
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (hb.2.2.1.mono fun _ h => h.1))
  obtain ⟨N', hN', hNm', hN0'⟩ := exists_measurable_superset_of_null (ae_iff.1 (hup.2.2.1.mono fun _ h => h.1))
  have hboth : ∀ᵐ w ∂preliminaryLaw false, w ∉ N ∧ P644.Fair.up.F w ∉ N' :=
    (measure_eq_zero_iff_ae_notMem.1 hN0).and (ae_of_ae_map hF.aemeasurable (measure_eq_zero_iff_ae_notMem.1 hN0'))
  have h1 : ∀ᵐ s ∂S09.sphereMarkedLaw, ∀ᵐ w ∂paintedKernel .marks s, w ∉ N ∩ N' := by
    filter_upwards [P1827.gauge_ae H.cle .marks (P705.companion_ae hf H.six.1 hboth)] with s hs
    have hp : Measurable (I01.paintSample (gaugeMap .marks s.1) s) :=
      (P589.Colours.paintSample_measurable .marks).comp (f := fun w : WallSample => (s,w)) measurable_prodMk_left
    rw [paintedKernel_apply]
    refine (ae_map_iff hp.aemeasurable (hNm.inter hNm').compl).2 ?_
    filter_upwards [hs] with w ⟨_, b, c⟩
    rw [← P1761.flip_eq] at c
    unfold I01.paintSample
    split_ifs
    exacts [fun h => b h.1, fun h => c h.2]
  have h2 : ∀ᵐ v ∂inputLaw x, ∀ᵐ w ∂paintedKernel .marks v.2.1.1, w ∉ N ∩ N' :=
    ae_of_ae_map (f := fun v : Input => v.2.1.1) (by fun_prop) ((K13.surface_onSphere hx).ae_le h1)
  have h3 : ∀ᵐ s ∂painted (inputLaw x), s.2 ∉ N ∩ N' :=
    Measure.ae_compProd_of_ae_ae (measurable_snd (hNm.inter hNm').compl) h2
  refine h3.mono fun s hs => ?_
  by_contra hc
  exact hs ⟨hN hc, hN' hc⟩

/-- The added field shows the loops of the input. -/
theorem shown_added (H : WallInputs) (hx : IsSurface .free x) : ∀ᵐ s ∂painted (inputLaw x), ValidSystem false (walls false s.2.1) ∧ Shown (s.1.2.1, s.2.1) := by
  filter_upwards [painted_fits H hx, painted_valid H hx] with s ⟨h, e⟩ h2
  exact ⟨h.1, (P1120.unmarked_eq_of_sameLoops h2 h.1 h.2.1).symm.trans e.symm⟩

/-- What holds for sphere and painted field holds for sphere and signed field of an exploration. -/
theorem signed_ae [IsMarkovKernel fieldCompanionKernel] {Λ : Measure Input} [IsFiniteMeasure Λ] {q : Kernel Input Data} (hq : IsExploration q Λ)
    {B : Set (Sphered × AuxiliaryField)} (hB : MeasurableSet B) (h1 : ∀ᵐ v ∂Λ, ∀ᵐ w ∂paintedKernel .marks v.2.1.1, (v.2.1, w.1) ∈ B) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), (r.1.2.1, r.2.1.1.1) ∈ B := by
  have := hq.markov
  have mf : Measurable fun r : Input × Data => (r.1.2.1,r.2.1.1.1) := measurable_fst.snd.fst.prodMk measurable_snd.fst.fst.fst
  have h2 : (Λ ⊗ₘ q).map (fun r => (r.1.2.1,r.2.1.1.1)) Bᶜ = 0 := by
    have h := hq.field
    change _ = Λ.bind fieldPair at h
    rw [h, Measure.bind_apply hB.compl fieldPair_measurable.aemeasurable,
      lintegral_eq_zero_iff (f := fun v => fieldPair v Bᶜ) ((Measure.measurable_coe hB.compl).comp fieldPair_measurable)]
    filter_upwards [h1] with v hv
    have mp : Measurable fun w => K13.paintSample (frame v.2.1.1.1) v.2.1.1 w :=
      (P589.Colours.paintSample_measurable .marks).comp (measurable_prodMk_left (x := v.2.1.1))
    have mw : Measurable fun w => ((v.2.1,(K13.paintSample (frame v.2.1.1.1) v.2.1.1 w).1) : Sphered × AuxiliaryField) := measurable_const.prodMk mp.fst
    rw [paintedKernel_apply] at hv
    have h4 := ae_of_ae_map mp.aemeasurable hv
    change fieldPair v _ = 0
    unfold fieldPair
    rw [Measure.map_apply mw hB.compl]
    exact measure_eq_zero_iff_ae_notMem.2 (h4.mono fun w hw hn => hn hw)
  exact (ae_of_ae_map mf.aemeasurable (measure_eq_zero_iff_ae_notMem.1 h2)).mono fun r hr => not_not.1 hr

/-- Painted law, given the input. -/
theorem painted_given {Λ : Measure SurfaceInput} [IsFiniteMeasure Λ] [IsMarkovKernel fieldCompanionKernel] {B : Set (Sphered × AuxiliaryField)}
    (h : ∀ᵐ s ∂painted Λ, ((s.1.2.1, s.2.1) : Sphered × AuxiliaryField) ∈ B) :
    ∀ᵐ v ∂Λ, ∀ᵐ w ∂paintedKernel .marks v.2.1.1, ((v.2.1, w.1) : Sphered × AuxiliaryField) ∈ B := by
  unfold painted at h
  have h3 := Measure.ae_ae_of_ae_compProd (p := fun s : SurfaceInput × WallSample => ((s.1.2.1, s.2.1) : Sphered × AuxiliaryField) ∈ B) h
  refine h3.mono fun v hv => ?_
  rw [Kernel.comap_apply] at hv
  exact hv

/-- The signed field of an exploration shows the same loops. -/
theorem shown_signed (H : WallInputs) (hx : IsSurface .free x) {q : Kernel Input Data} (hq : IsExploration q (inputLaw x)) :
    ∀ᵐ r ∂(inputLaw x ⊗ₘ q), Shown (r.1.2.1, r.2.1.1.1) := by
  have hf := P513.FieldCompanionExtension_of H.cle H.six.1
  have : IsMarkovKernel fieldCompanionKernel := hf.1
  have i1 := (P589.surface_core .free x hx).1
  have : IsFiniteMeasure (inputLaw x) := by unfold inputLaw; infer_instance
  have h0 : ∀ᵐ s ∂painted (inputLaw x), (s.1.2.1, s.2.1) ∈ {p | Shown p} := (shown_added H hx).mono fun s h => h.2
  exact signed_ae hq (shown_measurable H.six) (painted_given h0)

theorem paired_of {J K : AuxiliaryField} (hJ : ValidSystem false (walls false J)) (hK : ValidSystem false (walls false K))
    (e : unmarked (walls false J) = unmarked (walls false K)) : Paired J K := fun _ =>
  ⟨fun ⟨_, hW, h⟩ => (P1864.same_walls hJ hK e hW).imp fun _ h' => ⟨h'.1, h'.2.trans h⟩,
    fun ⟨_, hW, h⟩ => (P1864.same_walls hK hJ e.symm hW).imp fun _ h' => ⟨h'.1, h'.2.trans h⟩⟩

end law

/-- The same walls in U: the same jumps. -/
theorem inside_of_same {J K : AuxiliaryField} (hJ : ValidSystem false (walls false J)) (hK : ValidSystem false (walls false K)) {U : Window}
    (h : P209.SameIn (onSphere U) (walls false J) (walls false K)) : InsideSame U (walls false J) (walls false K) := by
  intro L hL
  funext z
  by_cases h1 : ∃ W, Occurs (walls false J) W ∧ W.loop = L
  · obtain ⟨W, hW, rfl⟩ := h1
    obtain ⟨V, hV, e⟩ := h.1 W hW hL
    rw [jump_eq hJ hW, e.1, jump_eq hK hV, leftSign, leftSign, e.2.1]
  · have h2 : ¬ ∃ W, Occurs (walls false K) W ∧ W.loop = L := by
      rintro ⟨V, hV, rfl⟩
      obtain ⟨W, hW, e⟩ := h.2 V hV hL
      exact h1 ⟨W, hW, e.1⟩
    rw [jump_none h1, jump_none h2]

/-- The same directions in U: the same jumps of the signed fields. -/
theorem inside_of_directions {J J' K K' : AuxiliaryField} (hJ' : ValidSystem false (walls false J')) (hK' : ValidSystem false (walls false K'))
    (pJ : Paired J J') (pK : Paired K K') {U : Window} (h : P209.SameIn (onSphere U) (walls false J) (walls false K))
    (hd : ∀ W W', Occurs (walls false J') W → Occurs (walls false K') W' → W.loop.trace = W'.loop.trace → W.loop.trace ⊆ onSphere U → W.left = W'.left) :
    InsideSame U (walls false J') (walls false K') := by
  intro L hL
  funext z
  by_cases h1 : ∃ W, Occurs (walls false J') W ∧ W.loop = L
  · obtain ⟨V, hV, e⟩ := (pJ L).2 h1
    obtain ⟨V', hV', e'⟩ := h.1 V hV (e ▸ hL)
    obtain ⟨W', hW', e2⟩ := (pK L).1 ⟨V', hV', e'.1.symm.trans e⟩
    obtain ⟨W, hW, rfl⟩ := h1
    rw [jump_eq hJ' hW, ← e2, jump_eq hK' hW', leftSign, leftSign, hd W W' hW hW' (by rw [e2]) hL]
  · have h2 : ¬ ∃ W, Occurs (walls false K') W ∧ W.loop = L := by
      intro h2
      obtain ⟨V, hV, e⟩ := (pK L).2 h2
      obtain ⟨V', hV', e'⟩ := h.2 V hV (e ▸ hL)
      exact h1 ((pJ L).1 ⟨V', hV', e'.1.trans e⟩)
    rw [jump_none h1, jump_none h2]

/-- What almost every frame satisfies. -/
theorem frames_good (H : WallInputs) {R : AuxiliaryField → Prop} (hR : ∀ᵐ J ∂auxiliaryLaw, R J) {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface .free x)
    {q : Kernel Input Data} (hq : IsExploration q (inputLaw x)) :
    ∀ᵐ w ∂K13.jointInput x q, R w.1.2.1 ∧ R w.2.1.1.1 ∧ Paired w.1.2.1 w.2.1.1.1 := by
  have iq := hq.markov
  have hC := H.cle
  have h6 := H.six
  have hf := P513.FieldCompanionExtension_of hC h6.1
  have : IsMarkovKernel fieldCompanionKernel := hf.1
  have hF := P589.FieldInputMeasurable_of hf
  have i1 := (P589.surface_core .free x hx).1
  have i2 : IsFiniteMeasure (inputLaw x) := by unfold inputLaw; infer_instance
  have i3 : IsProbabilityMeasure (fieldInputLaw .marks x) := by rw [painted_eq hC h6.1 hx]; exact painted_prob hC h6.1 hx
  have hv : ∀ᵐ J ∂auxiliaryLaw, ValidSystem false (walls false J) := (h6.2.1 false).1.2.2
  -- the input part
  have a1 : ∀ᵐ s ∂fieldInputLaw .marks x, R s.2.1 ∧ ValidSystem false (walls false s.2.1) ∧ Shown (s.1.2.1, s.2.1) := by
    rw [painted_eq hC h6.1 hx]
    filter_upwards [painted_aux hC h6.1 hx hR, shown_added H hx] with s a b using ⟨a, b⟩
  have b1 : ∀ᵐ w ∂K13.jointInput x q, R w.1.2.1 ∧ ValidSystem false (walls false w.1.2.1) ∧ Shown (w.1.1.2.1, w.1.2.1) := by
    refine ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable (p := fun s : FieldInput => R s.2.1 ∧ ValidSystem false (walls false s.2.1) ∧ Shown (s.1.2.1, s.2.1)) ?_
    change ∀ᵐ s ∂(fieldInputLaw .marks x ⊗ₘ q.comap Prod.fst measurable_fst).fst, _
    rw [Measure.fst_compProd]; exact a1
  -- the exploration part
  have e := P599.map_compProd_pull (fieldInputLaw .marks x) (q.comap Prod.fst measurable_fst) q measurable_fst.aemeasurable (ae_of_all _ fun u => rfl)
  have a2 : ∀ᵐ r ∂(inputLaw x ⊗ₘ q), (R r.2.1.1.1 ∧ ValidSystem false (walls false r.2.1.1.1)) ∧ Shown (r.1.2.1, r.2.1.1.1) :=
    (P1853.field_ae hC h6 (hR.and hv) (K13.surface_onSphere hx) hq).and (shown_signed H hx hq)
  rw [← P1868.inputLaw_fst hF hx, ← e] at a2
  have b2 := ae_of_ae_map (f := fun s : FieldInput × Data => (s.1.1,s.2)) (by fun_prop) a2
  filter_upwards [b1, b2] with w ⟨h1, h2, h3⟩ ⟨⟨h4, h5⟩, h7⟩
  exact ⟨h1, h4, paired_of h2 h5 (h3.trans h7.symm)⟩

/-- **The repaired `P1868.Gap3` from the named earlier steps.** -/
theorem Gap3'_of (h1 : CriticalFK.S43.U6_1a_signs) (h2 : CriticalFK.S02.CLE4SphereLaw) (h3 : CriticalFK.S10.U6_1c_disk) (h4 : CriticalFK.S10.U6_1c_removal)
    (h5 : CriticalFK.S10.P6_1) (m1 : CriticalFK.S44.Q13_chart) (m2 : CriticalFK.S44.Q13_fresh) (m3 : CriticalFK.S44.Q13_transport)
    (m4 : CriticalFK.S44.CritMap_exists) (m5 : CriticalFK.S44.Q13_trunk) (m6 : CriticalFK.S44.Q13_loops) (m7 : CriticalFK.S44.Q13_dense) :
    CriticalFK.P1895.Gap3' := by
  have H : WallInputs := ⟨P201.U6_1a_new, h1, h2, h3, h4, h5⟩
  obtain ⟨ε, hε, hfine⟩ := fine_ae H ⟨m1, m2, m3, m4, m5, m6, m7⟩
  intro Ω _ x hx q hq _ U _ hU P _ _ κ _ hd
  obtain ⟨G, g1, g2⟩ := P231.ae_same_walls h5.2.1 h5.2.2.1 U
  have hgood : ∀ᵐ u ∂(K13.jointInput x q).map K13.frameOf, (Fine ε u.1.1.2 ∧ u.1.1.2 ∈ G) ∧ Fine ε u.2.1 ∧ Paired u.1.1.2 u.2.1 := by
    have := hq.markov
    have hf := P513.FieldCompanionExtension_of h2 h5.1
    have : IsMarkovKernel fieldCompanionKernel := hf.1
    have : IsProbabilityMeasure (fieldInputLaw .marks x) := by rw [painted_eq h2 h5.1 hx]; exact painted_prob h2 h5.1 hx
    have : IsProbabilityMeasure (K13.jointInput x q) := by unfold K13.jointInput; infer_instance
    refine ThickPoints.Ha.ae_map_of_ae K13.frameOf_measurable ?_
    filter_upwards [frames_good H (hfine.and g1) hx hq] with w ⟨a, b, c⟩
    exact ⟨a, b.1, c⟩
  intro hfin
  filter_upwards [hd, copies_good κ hgood] with l h6 h7
  filter_upwards [h6, h7] with ω h8 h9 O hO
  refine classes hε hU (fun s => (ω s).1.1.2) (fun s => (ω s).2.1) (fun s t => ?_) hO
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := (h9 s t).1
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := (h9 t s).1
  have he := (h9 s t).2
  have hsame := g2 _ a2 _ b2 he false
  exact ⟨a1, a3, b1, b3, a4, b4, he, inside_of_same a1.valid b1.valid hsame, inside_of_directions a3.valid b3.valid a4 b4 hsame (h8 s t)⟩

end CriticalFK.P1895
#print axioms CriticalFK.P1895.Gap3'_of
