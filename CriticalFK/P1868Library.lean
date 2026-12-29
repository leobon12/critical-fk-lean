import CriticalFK.P1868Defs
import CriticalFK.P1602Choice

/-! P1868: the choice of a chart for given pools, and the library of the prototype ring (`P1602Choice`, `P1602Library`, new texts). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1868
open CriticalFK.I01 CriticalFK.P599 CriticalFK.P1602
open K13 (Data IsExploration)
open P1868 (Full ChoiceFromKnows)

theorem choiceFromKnows_of (h1 : I01.ChartsFromInput) (h2 : I01.FieldInputMeasurable) (g1 : P598.Gap1)
    (g2 : P598.Gap2) (g3 : P598.Gap3) (g6 : K13.Gap6) (g7 : K13.Gap7) (g8 : K13.Gap8) : ChoiceFromKnows := by
  intro Ω _ x T F L hb q hq K U hKc hKU hroom κ hj hK
  have hg : ReadChart.marks ≠ ReadChart.finite := by decide
  obtain ⟨p1,p2,p3,p4,p5⟩ := h2 .free Ω x hb.1 .marks hg
  have i1 : IsProbabilityMeasure x.primary.law := by
    rw [← p2]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 p1
  have i2 : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff p3).2 p1
  have i3 := hq.markov
  have i4 := hj.1
  have i5 := (p5 U).1
  obtain ⟨W₀,hW₀,hKW,hWU,hWc⟩ := exists_open_between_and_isCompact_closure hKc U.isOpen hKU
  let W : Window := ⟨W₀,hW₀⟩
  have hin : P598.Inside W U := ⟨hWc,hWU⟩
  obtain ⟨G,f,hr⟩ := P598.reading_exists h1 hb hg hKc (points W)
  obtain ⟨S,hS,hS'⟩ := g3 Ω _ x T F L hb K U W hKc hKW hin G f hr
  refine P598.chart_choice p2 p3 (K13.averaged q κ) (g1 Ω _ x T F L hb) hr
    (P598.kernel_ne_zero p2 p3 hr (g2 Ω _ x T F L hb K W hKc hKW hWc)) ?_
  exact P598.finitelyMany_blocks (K13.averaged q κ) hS hS'
    (g6 Ω _ x T F L hb q hq U hroom κ hj hK W hin)
    (g7 Ω _ x T F L hb q hq U hroom κ hj hK W hin)
    (g8 Ω _ x T F L hb q hq U hroom κ hj hK W hin)

section Transfer
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

theorem joint_transfer {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'}
    (e : fieldInputLaw .marks y = fieldInputLaw .marks x) {q : Kernel SurfaceInput Data} {κ : Kernel Full Seeds} (h : K13.IsJointPools x q seedsLaw κ) :
    K13.IsJointPools y q seedsLaw κ := by
  unfold K13.IsJointPools K13.jointInput at h ⊢
  rwa [e]

/-- `K13.Knows`, read from the law of input and exploration. -/
def KnowsLaw (U : Window) (κ : Kernel Full Seeds) (M : Measure Full) : Prop :=
  ∀ [IsFiniteMeasure (M ⊗ₘ κ)],
  let a : Full × Seeds → S15.LocalPair U × Seeds := fun r => (localData .marks U r.1.1,r.2)
  ∀ᵐ l ∂(M ⊗ₘ κ).map a, ∀ᵐ ω ∂P598.copies (P598.exterior (M ⊗ₘ κ) a l),
    ∀ V O : Window, P598.Inside V O → P598.Inside O U → IsPreconnected (O : Set ℂ) →
      ∃ (m : ℕ) (c : ℕ → Fin m), ∀ s t, c s = c t → K13.SameLocal V O (ω s).2 (ω t).2

theorem knows_transfer {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'}
    (e : fieldInputLaw .marks y = fieldInputLaw .marks x) {q : Kernel SurfaceInput Data} {U : Window}
    {κ : Kernel Full Seeds} (h : K13.Knows x q U κ) : K13.Knows y q U κ := by
  have ej : K13.jointInput y q = K13.jointInput x q := by unfold K13.jointInput; rw [e]
  have h' : KnowsLaw U κ (K13.jointInput x q) := @h
  rw [← ej] at h'
  exact @h'

end Transfer

/-- Given fields and pool of the prototype ring and a library, the profile laws of all members are read at one of
finitely many signatures. -/
theorem proto_library (h2 : L7_20_kernels_actual) (h4 : SurfaceBlockExtractionExists) (h5 : FieldInputMeasurable)
    (h6 : SharedCharts) (hc : ChoiceFromKnows) {Φ : UnitReading} (hΦ : IsProfileReading Φ) {K : Set ℂ}
    (hK : IsCompact K) (hKU : K ⊆ (protoWindow : Set ℂ)) (hroom : LeavesRoom protoWindow)
    {Ω : Type} [MeasurableSpace Ω] {x : ℕ → RawSurfaceData Ω} {T : ℕ → CostUnits} (hx : IsSurfaceFamily x T)
    [ix : ∀ e, IsProbabilityMeasure (x e).primary.law] {q : Kernel SurfaceInput Data}
    (hq : IsExploration q (I01.inputLaw (x 0)))
    {κ : Kernel (Full) Seeds} (hj : K13.IsJointPools (x 0) q seedsLaw κ)
    (hk : K13.Knows (x 0) q protoWindow κ) :
    ∃ (Lib : Type) (_ : MeasurableSpace Lib) (lib : Kernel (S15.LocalPair protoWindow × Seeds) Lib)
      (N : (S15.LocalPair protoWindow × Seeds) × Lib → ℕ)
      (w : (S15.LocalPair protoWindow × Seeds) × Lib → ℕ → LocalSignature) (Q : ℕ → Kernel LocalSignature SurfaceProfiles),
      IsMarkovKernel lib ∧ (∀ e, IsMarkovKernel (Q e)) ∧ Measurable N ∧ (∀ j, Measurable fun l => w l j) ∧
      ∀ᵐ t ∂fieldInputLaw .marks (x 0) ⊗ₘ K13.averaged q κ,
        ∀ᵐ l ∂lib (localData .marks protoWindow t.1,t.2),
          ∃ j < N ((localData .marks protoWindow t.1,t.2),l), ∀ e,
            profileKernel (x e) .marks (T e) K t.1.1 = Q e (w ((localData .marks protoWindow t.1,t.2),l) j) := by
  have hg := marks_ok
  choose r Ω' m y L hr hst hlaw hb using fun e =>
    h4 .free Ω (x e) (T e) (stageReaders Φ (T e)) (hx e).1 (hx e).2.1 (hx e).2.2.1
      fun j c b => hΦ.1 _ c b
  have hb : ∀ e, IsSurfaceBlocks .free (y e) ((T e).restrict (r e))
      (stageReaders Φ ((T e).restrict (r e))) (L e) := hb
  have hxm := fun e => P589.SurfaceInputMeasurable_of .free Ω (x e) (hx e).1
  have hym := fun e => P589.SurfaceInputMeasurable_of .free (Ω' e) (y e) (hb e).1
  have iy : ∀ e, IsProbabilityMeasure (y e).primary.law := fun e => (hym e).1
  have im : IsMarkovKernel fieldCompanionKernel := companion_markov h5 .free (x 0) (hx 0).1 .marks hg
  let ν := (x 0).primary.law.map (surfaceInput (x 0))
  have hνx : ∀ e, (x e).primary.law.map (surfaceInput (x e)) = ν := fun e => by
    rw [(hx e).2.2.2.1]; exact Measure.map_congr (hx e).2.2.2.2
  have pxm : ∀ e, Measurable fun ω (g : ReadChart) => surfaceProfiles g (x e) (T e) ω := fun e =>
    measurable_pi_iff.2 fun g => ((hx e).2.2.1 g).2.1
  have pym : ∀ e, Measurable fun ω (g : ReadChart) =>
      surfaceProfiles g (y e) ((T e).restrict (r e)) ω := fun e =>
    measurable_pi_iff.2 fun g => ((hb e).2.2.1 g).2.1
  have hνy : ∀ e, (y e).primary.law.map (surfaceInput (y e)) = ν := fun e => by
    have h := congrArg (Measure.map Prod.fst) (hlaw e)
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
        ((hym e).2.prodMk (pym e).aemeasurable),
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
        ((hxm e).2.prodMk (pxm e).aemeasurable)] at h
    exact h.trans (hνx e)
  have hFy : fieldInputLaw .marks (y 0) = fieldInputLaw .marks (x 0) :=
    sameInput_field h5 (hx 0).1 (hb 0).1 (hνy 0) .marks hg
  have isl : IsProbabilityMeasure (surfaceLaw .marks (y 0)) := (h5 .free _ (y 0) (hb 0).1 .marks hg).1
  obtain ⟨D,hl,hc',hsuc,hneu,N,w,hN,hw,hfin⟩ := hc (Ω' 0) (y 0) _ _ (L 0) (hb 0) q (by rw [show I01.inputLaw (y 0) = I01.inputLaw (x 0) from hνy 0]; exact hq)
    K protoWindow hK hKU hroom κ (joint_transfer hFy hj) (knows_transfer hFy hk)
  have iκ : IsMarkovKernel κ := hj.1
  have iq : IsMarkovKernel q := hq.markov
  have hker : ∀ e, profileKernel (y e) .marks ((T e).restrict (r e)) K = profileKernel (x e) .marks (T e) K := fun e => by
    refine condDistrib_of_same_law _ _ _ _ _ _ ?_
    have hf : Measurable fun p : SurfaceInput × (ReadChart → SurfaceProfiles) =>
        (p.1,restrictProfiles K (p.2 .marks)) :=
      measurable_fst.prodMk ((restrictProfiles_measurable _).comp
        ((measurable_pi_apply ReadChart.marks).comp measurable_snd))
    have h := congrArg (Measure.map fun p : SurfaceInput × (ReadChart → SurfaceProfiles) =>
        (p.1,restrictProfiles K (p.2 .marks))) (hlaw e)
    rwa [AEMeasurable.map_map_of_aemeasurable hf.aemeasurable
        ((hym e).2.prodMk (pym e).aemeasurable),
      AEMeasurable.map_map_of_aemeasurable hf.aemeasurable
        ((hxm e).2.prodMk (pxm e).aemeasurable)] at h
  choose Q hQm hQ using fun e => h2 Φ hΦ .marks hg K hK (L e).reference
  have hall : ∀ q : LocalChartType, ∀ᵐ z ∂(y 0).primary.law.prod mosaicMarkLaw,
      Works .marks (y 0) K q z → ∀ e, profileKernel (x e) .marks (T e) K (surfaceInput (y 0) z.1) =
        Q e (localSignature .marks (y 0) (L 0) q.1 q.2 z) := fun q => by
    obtain ⟨G,σ,hG,hσ,hs⟩ := signature_shared h6 .marks hg K hK q
    have h7 : ∀ e, ∀ᵐ v ∂ν.prod mosaicMarkLaw,
        v ∈ G → profileKernel (x e) .marks (T e) K v.1 = Q e (σ v) := fun e => by
      have h8 := kernel_shared (y e) (hym e).2 .marks K ((T e).restrict (r e)) (L e) q G σ hG hσ
        (hs _ (y e) _ _ (L e) (hb e)) (Q e) fun hq =>
          hQ e .free _ (y e) ((T e).restrict (r e)) (L e) (hb e) rfl q.1 hq (by rintro n ⟨⟩) q.2
      rw [hνy e, hker e] at h8
      exact h8
    obtain ⟨hm0,he0⟩ := marked_law (y 0) (hym 0).2
    rw [hνy 0] at he0
    have h9 := ae_all_iff.2 h7
    rw [← he0] at h9
    filter_upwards [ae_of_ae_map hm0 h9,hs _ (y 0) _ _ (L 0) (hb 0)] with z h10 h11 hz e
    rw [h11.2 hz]
    exact h10 e (h11.1.1 hz)
  let Y : FieldInput → ℕ → ProbabilityMeasure SurfaceProfiles := fun v e =>
    ⟨profileKernel (x e) .marks (T e) K v.1,inferInstance⟩
  let W : ((S15.LocalPair protoWindow × Seeds) × D.Lib) → ℕ → ℕ → ProbabilityMeasure SurfaceProfiles := fun l j e =>
    ⟨Q e (w l j),inferInstance⟩
  have hY : Measurable Y := measurable_pi_iff.2 fun e =>
    ((profileKernel (x e) .marks (T e) K).measurable.comp measurable_fst).subtype_mk
  have hW : ∀ j, Measurable fun l => W l j := fun j => measurable_pi_iff.2 fun e =>
    ((Q e).measurable.comp (hw j)).subtype_mk
  have iP := P323.probabilityMeasure_standardBorel SurfaceProfiles
  have iPi : StandardBorelSpace (ℕ → ProbabilityMeasure SurfaceProfiles) := StandardBorelSpace.pi_countable
  have hloc : Measurable fun v : FieldInput × Seeds => (localData .marks protoWindow v.1,v.2) :=
    ((localData_measurable .marks protoWindow).comp measurable_fst).prodMk measurable_snd
  have hB : MeasurableSet {t : FieldInput × Seeds × D.Lib |
      ∃ j < N ((localData .marks protoWindow t.1,t.2.1),t.2.2),
        Y t.1 = W ((localData .marks protoWindow t.1,t.2.1),t.2.2) j} := by
    have hq : Measurable fun t : FieldInput × Seeds × D.Lib =>
        ((localData .marks protoWindow t.1,t.2.1),t.2.2) :=
      (((localData_measurable .marks protoWindow).comp measurable_fst).prodMk measurable_snd.fst).prodMk
        measurable_snd.snd
    have : {t : FieldInput × Seeds × D.Lib | ∃ j < N ((localData .marks protoWindow t.1,t.2.1),t.2.2),
        Y t.1 = W ((localData .marks protoWindow t.1,t.2.1),t.2.2) j} =
        ⋃ j, {t | j < N ((localData .marks protoWindow t.1,t.2.1),t.2.2)} ∩
          {t | Y t.1 = W ((localData .marks protoWindow t.1,t.2.1),t.2.2) j} := by ext; simp
    rw [this]
    exact .iUnion fun j => (measurableSet_lt measurable_const (hN.comp hq)).inter
      (measurableSet_eq_fun (hY.comp measurable_fst) ((hW j).comp hq))
  have hlist : ∀ᵐ s ∂choiceLaw .marks (y 0) (K13.averaged q κ) D,
      ∃ j < N ((localData .marks protoWindow (fieldInput (y 0) s.1.1),s.1.2.1),s.1.2.2),
        Y (fieldInput (y 0) s.1.1) =
          W ((localData .marks protoWindow (fieldInput (y 0) s.1.1),s.1.2.1),s.1.2.2) j := by
    filter_upwards [hsuc,hfin,neutral_ae hneu _ hall] with s a1 a2 a3
    obtain ⟨j,hj,he⟩ := a2
    refine ⟨j,hj,funext fun e => ?_⟩
    have a4 := a3 ⟨a1.1,a1.2.2.1,a1.2.2.2⟩ e
    exact Subtype.ext (a4.trans (congrArg (Q e) he))
  have hit := choice_iterated (K13.averaged q κ) D (h5 .free _ (y 0) (hb 0).1 .marks hg).2.2.1
    (fun v p l => ∃ j < N ((localData .marks protoWindow v,p),l), Y v = W ((localData .marks protoWindow v,p),l) j) hB hlist
  rw [hFy] at hit
  refine ⟨D.Lib,inferInstance,D.library,N,w,Q,hl,hQm,hN,hw,?_⟩
  have hB' : MeasurableSet {t : FieldInput × Seeds | ∀ᵐ l ∂D.library (localData .marks protoWindow t.1,t.2),
      ∃ j < N ((localData .marks protoWindow t.1,t.2),l), Y t.1 = W ((localData .marks protoWindow t.1,t.2),l) j} := by
    have hB'' := (by fun_prop : Measurable fun t : (FieldInput × Seeds) × D.Lib =>
      (t.1.1,t.1.2,t.2)) hB
    exact Kernel.measurable_kernel_prodMk_left (κ := D.library.comap _ hloc) hB''.compl
      (measurableSet_singleton 0)
  have ip : IsProbabilityMeasure (fieldInputLaw .marks (x 0)) := by
    have h := h5 .free _ (x 0) (hx 0).1 .marks hg
    have := h.1
    exact (Measure.isProbabilityMeasure_map_iff h.2.2.1).2 inferInstance
  have hfinal := Measure.ae_compProd_of_ae_ae hB' hit
  refine hfinal.mono fun t ht => ht.mono fun l hl => ?_
  obtain ⟨j,hj,he⟩ := hl
  exact ⟨j,hj,fun e => congrArg (fun f : ℕ → ProbabilityMeasure SurfaceProfiles => (f e : Measure SurfaceProfiles)) he⟩

end CriticalFK.P1868
#print axioms CriticalFK.P1868.choiceFromKnows_of
#print axioms CriticalFK.P1868.proto_library
