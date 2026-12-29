import CriticalFK.P1868Defs
import CriticalFK.P1759Assemble

/-! P1868: `SamplePools` from a recipe for directions and a recipe for endpoints with root point, each for one spot (`P1759Assemble`, new texts). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1868
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P557 CriticalFK.P701 CriticalFK.S11 CriticalFK.P1602 CriticalFK.P1759
open K13 (Data IsExploration)
open P1868 (ForLaws EndpointPoolExists SamplePools)

/-- Another code for the pool does not change what it shows. -/
theorem knows_encode {Λ : Measure Full} [IsProbabilityMeasure Λ] {U : Window} {P : Type} [MeasurableSpace P]
    (κ : Kernel Full P) [IsMarkovKernel κ] (e : P ≃ᵐ Seeds) (h : K13.KnowsIn Λ U κ) : K13.KnowsIn Λ U (κ.map e) := by
  intro _
  have := Kernel.IsMarkovKernel.map κ e.measurable
  let M := Λ ⊗ₘ κ
  let a : Full × P → S15.LocalPair U × P := fun r => (P599.localData .marks U r.1.1,r.2)
  let a' : Full × Seeds → S15.LocalPair U × Seeds := fun r => (P599.localData .marks U r.1.1,r.2)
  let g : S15.LocalPair U × P → S15.LocalPair U × Seeds := Prod.map id e
  let g' : S15.LocalPair U × Seeds → S15.LocalPair U × P := Prod.map id e.symm
  have ma : Measurable a := ((localData_measurable U).comp measurable_fst.fst).prodMk measurable_snd
  have ma' : Measurable a' := ((localData_measurable U).comp measurable_fst.fst).prodMk measurable_snd
  have mg : Measurable g := measurable_id.prodMap e.measurable
  have mg' : Measurable g' := measurable_id.prodMap e.symm.measurable
  have mE : Measurable (Prod.map id e : Full × P → Full × Seeds) := measurable_id.prodMap e.measurable
  have hM : Λ ⊗ₘ κ.map e = M.map (Prod.map id e) := Measure.compProd_map e.measurable
  have hl : (Λ ⊗ₘ κ.map e).map a' = (M.map a).map g := by
    rw [hM, Measure.map_map ma' mE, Measure.map_map mg ma]; rfl
  have hj : (Λ ⊗ₘ κ.map e).map (fun r => (a' r,r.1)) =
      (Λ ⊗ₘ κ.map e).map a' ⊗ₘ (P598.exterior M a).comap g' mg' := by
    have h1 : M.map (fun r => (a r,r.1)) = M.map a ⊗ₘ P598.exterior M a :=
      (compProd_map_condDistrib ma.aemeasurable measurable_fst.aemeasurable).symm
    have h2 := P599.map_compProd_pull (M.map a) (P598.exterior M a) ((P598.exterior M a).comap g' mg') mg.aemeasurable
      (ae_of_all _ fun l => by
        rw [Kernel.comap_apply]; congr 1
        exact Prod.ext rfl (e.symm_apply_apply l.2).symm)
    have m3 : Measurable fun s : (S15.LocalPair U × P) × Full => (g s.1,s.2) :=
      (mg.comp measurable_fst).prodMk measurable_snd
    rw [hl, ← h2, ← h1, hM, Measure.map_map (ma'.prodMk measurable_fst) mE,
      Measure.map_map m3 (ma.prodMk measurable_fst)]
    rfl
  have hc := condDistrib_ae_eq_of_measure_eq_compProd (μ := Λ ⊗ₘ κ.map e) (X := a') (Y := Prod.fst)
    ma'.aemeasurable measurable_fst.aemeasurable hj
  have hk := h
  have hk' : ∀ᵐ l ∂((Λ ⊗ₘ κ.map e).map a').map g', ∀ᵐ ω ∂P598.copies (P598.exterior M a l),
      ∀ V O : Window, P598.Inside V O → P598.Inside O U → Classes (fun w w' => K13.SameLocal V O w.2 w'.2) ω := by
    have : ((Λ ⊗ₘ κ.map e).map a').map g' = M.map a := by
      rw [hl, Measure.map_map mg' mg]
      conv_rhs => rw [← Measure.map_id (μ := M.map a)]
      congr 1
      funext l; exact Prod.ext rfl (e.symm_apply_apply l.2)
    rw [this]; exact hk
  filter_upwards [hc, ae_of_ae_map mg'.aemeasurable hk'] with l h1 h2
  change ∀ᵐ ω ∂P598.copies (condDistrib Prod.fst a' (Λ ⊗ₘ κ.map e) l), _
  rw [h1]
  exact h2

theorem samplePools_of (hF : FieldInputMeasurable) (hD : ForLaws fun Λ => DirectionPoolExists (Λ.map K13.frameOf))
    (hS : ForLaws fun Λ => SignedLocal (Λ.map K13.frameOf)) (hE : ForLaws EndpointPoolExists) : SamplePools := by
  intro Ω _ x hx q hq ht ρ₀ ρ hρ
  obtain ⟨D, iD, hD⟩ := hD Ω x hx q hq ht
  obtain ⟨E, iE, hE⟩ := hE Ω x hx q hq ht
  have hS := hS Ω x hx q hq ht
  have iq : IsMarkovKernel q := hq.markov
  have iρ : IsMarkovKernel ρ₀ := hρ.markov
  have hin := hF .free Ω x hx .marks (by decide)
  have i0 := hin.1
  have ip : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff hin.2.2.1).2 i0
  let Λ : Measure Full := K13.jointInput x q
  have iΛ : IsProbabilityMeasure Λ := K13.joint_probability q
  let μ : Measure P1759.Frame := Λ.map K13.frameOf
  have mf : Measurable K13.frameOf := K13.frameOf_measurable
  have iμ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).2 inferInstance
  have mr : Measurable rootView :=
    (P589.inputFields_measurable P589.gaugeTarget_measurable .marks).prodMk
      ((P589.Colours.gaugeLoop_measurable .marks).comp (by fun_prop : Measurable fun v : FieldInput => v.1.2.1.1))
  -- the law of fields and central loop
  have eR : μ.map Prod.fst = (fieldInputLaw .marks x).map rootView := by
    have h1 : Λ.map Prod.fst = fieldInputLaw .marks x := Measure.fst_compProd _ _
    rw [← h1, Measure.map_map mr measurable_fst, Measure.map_map measurable_fst mf]; rfl
  have eF : (μ.map Prod.fst).map Prod.fst = (fieldInputLaw .marks x).map (inputFields .marks) := by
    rw [eR, Measure.map_map measurable_fst mr]; rfl
  let κ₀ : Kernel Full Seeds :=
    (((ρ₀.comap (Prod.fst : P1759.Frame → RootView) measurable_fst ×ₖ D .proto).comap K13.frameOf mf) ×ₖ E .proto).map encode₃
  let κ : (s : Finset GridCode) → Kernel Full (s → Seeds) := fun s =>
    if h : IsMarkovKernel (ρ s) then
      (((((ρ s).comap (Prod.fst : P1759.Frame → RootView) measurable_fst) ×ₖ piKernel fun c : s => D (.shell c)).comap K13.frameOf mf) ×ₖ
        piKernel fun c : s => E (.shell c)).map encodeAll
    else 0
  have iκ₀ : IsMarkovKernel κ₀ := Kernel.IsMarkovKernel.map _ encode₃.measurable
  refine ⟨κ₀, κ, ⟨iκ₀, ?_⟩, ?_, fun s hs hf => ?_, ?_⟩
  · -- the prototype pool
    have h1 := joint_law Λ mf measurable_fst measurable_fst ρ₀ (D .proto) (E .proto) (α := seedsLaw) (β := seedsLaw) (γ := seedsLaw)
      (single_law Λ mf (E .proto) (hE.fresh Unit (fun _ => .proto) (fun i j h => absurd (Subsingleton.elim i j) h)))
      (single_law μ measurable_fst (D .proto) (hD.fresh Unit (fun _ => .proto) (fun i j h => absurd (Subsingleton.elim i j) h)))
      (by rw [eF, eR]; exact hρ.pool)
    rw [eF] at h1
    have h2 := congrArg (Measure.map (Prod.map id encode₃)) h1
    have m1 : Measurable fun r : Full × ((Seeds × Seeds) × Seeds) => ((K13.frameOf r.1).1.1,r.2) :=
      ((measurable_fst.comp (measurable_fst.comp mf)).comp measurable_fst).prodMk measurable_snd
    have iF : IsProbabilityMeasure ((fieldInputLaw .marks x).map (inputFields .marks)) :=
      (Measure.isProbabilityMeasure_map_iff (P589.inputFields_measurable P589.gaugeTarget_measurable _).aemeasurable).2 inferInstance
    rw [Measure.map_map (measurable_id.prodMap encode₃.measurable) m1,
      ← Measure.map_prod_map _ _ measurable_id encode₃.measurable, Measure.map_id, encode₃_law.map_eq] at h2
    rw [← h2]
    change (Λ ⊗ₘ κ₀).map _ = _
    have m2 : Measurable fun r : Full × Seeds => (inputFields .marks r.1.1,r.2) :=
      ((P589.inputFields_measurable P589.gaugeTarget_measurable .marks).comp measurable_fst.fst).prodMk measurable_snd
    rw [Measure.compProd_map encode₃.measurable, Measure.map_map m2 (measurable_id.prodMap encode₃.measurable)]
    rfl
  · -- what it shows
    refine K13.KnowsIn.knows (knows_encode _ encode₃ (hE.shows .proto protoWindow_room (Seeds × Seeds) _ ?_))
    intro _
    obtain ⟨N, f, hN, hf, hl⟩ := hρ.list
    have h1 := hS protoWindow protoWindow_room P1759.protoWindow_connected (Seeds × Seeds)
      (ρ₀.comap (Prod.fst : P1759.Frame → RootView) measurable_fst ×ₖ D .proto) (hD.shows .proto protoWindow_room Seeds _)
    have h2 := root_classes (μ := μ) ρ₀ (D .proto) hN hf (by rw [eR]; exact hl)
    filter_upwards [h1, h2] with l h1 h2
    filter_upwards [h1, h2] with ω h1 h2
    exact ⟨h1, h2⟩
  · -- the pools of the shells
    obtain ⟨iρs, hρs⟩ := hρ.shells s hs hf
    have eκ : κ s = (((((ρ s).comap (Prod.fst : P1759.Frame → RootView) measurable_fst) ×ₖ piKernel fun c : s => D (.shell c)).comap
        K13.frameOf mf) ×ₖ piKernel fun c : s => E (.shell c)).map encodeAll := by
      change (if h : _ then _ else _) = _
      rw [dite_eq_left iρs]
    have h1 := joint_law Λ mf measurable_fst measurable_fst (ρ s) (piKernel fun c : s => D (.shell c))
      (piKernel fun c : s => E (.shell c)) (hE.fresh s (fun c => .shell c) (apart_shells hs))
      (hD.fresh s (fun c => .shell c) (apart_shells hs)) (by rw [eF, eR]; exact hρs)
    rw [eF] at h1
    have h2 := congrArg (Measure.map (Prod.map id encodeAll)) h1
    have m1 : Measurable fun r : Full × (((s → Seeds) × (s → Seeds)) × (s → Seeds)) => ((K13.frameOf r.1).1.1,r.2) :=
      ((measurable_fst.comp (measurable_fst.comp mf)).comp measurable_fst).prodMk measurable_snd
    have iF : IsProbabilityMeasure ((fieldInputLaw .marks x).map (inputFields .marks)) :=
      (Measure.isProbabilityMeasure_map_iff (P589.inputFields_measurable P589.gaugeTarget_measurable _).aemeasurable).2 inferInstance
    rw [Measure.map_map (measurable_id.prodMap encodeAll_measurable) m1,
      ← Measure.map_prod_map _ _ measurable_id encodeAll_measurable, Measure.map_id, encodeAll_law.map_eq] at h2
    rw [eκ]
    refine ⟨Kernel.IsMarkovKernel.map _ encodeAll_measurable, ?_⟩
    rw [← h2]
    change (Λ ⊗ₘ _).map _ = _
    have m2 : Measurable fun r : Full × (s → Seeds) => (inputFields .marks r.1.1,r.2) :=
      ((P589.inputFields_measurable P589.gaugeTarget_measurable .marks).comp measurable_fst.fst).prodMk measurable_snd
    rw [Measure.compProd_map encodeAll_measurable, Measure.map_map m2 (measurable_id.prodMap encodeAll_measurable)]
    rfl
  · -- shell against prototype
    obtain ⟨G₁, h1, m1⟩ := hρ.moved
    obtain ⟨G₂, h2, m2⟩ := hD.moved
    obtain ⟨G₃, h3, m3⟩ := hE.moved
    refine ⟨{w | rootView w.1 ∈ G₁ ∧ K13.frameOf w ∈ G₂ ∧ w ∈ G₃}, ?_, fun s hs hf c i hi w hw w' hw' ha => ?_⟩
    · have k1 : ∀ᵐ w ∂Λ, rootView w.1 ∈ G₁ := by
        rw [← eR] at h1
        exact ae_of_ae_map mf.aemeasurable (ae_of_ae_map measurable_fst.aemeasurable h1)
      filter_upwards [k1, ae_of_ae_map mf.aemeasurable h2, h3] with w a b c using ⟨a, b, c⟩
    · obtain ⟨iρs, -⟩ := hρ.shells s hs hf
      have k1 := m1 s hs hf c i hi _ hw.1 _ hw'.1 ha.1.1.1
      have k2 := m2 c i (hf c c.2) hi _ hw.2.1 _ hw'.2.1 ⟨ha.1.1.1, ha.1.1.2.1⟩
      have k3 := m3 c i (hf c c.2) hi _ hw.2.2 _ hw'.2.2 ha
      have e1 : (κ s w).map (fun p => p c) = ((((ρ s (rootView w.1)).map fun p => p c).prod (D (.shell c) (K13.frameOf w))).prod
          (E (.shell c) w)).map encode₃ := by
        have : κ s = (((((ρ s).comap (Prod.fst : P1759.Frame → RootView) measurable_fst) ×ₖ piKernel fun c : s => D (.shell c)).comap
            K13.frameOf mf) ×ₖ piKernel fun c : s => E (.shell c)).map encodeAll := by
          change (if h : _ then _ else _) = _
          rw [dite_eq_left iρs]
        rw [this, Kernel.map_apply _ encodeAll_measurable, Kernel.prod_apply, Kernel.comap_apply, Kernel.prod_apply]
        exact encodeAll_eval (ρ s (rootView w.1)) (fun c : s => D (.shell c) (K13.frameOf w)) (fun c : s => E (.shell c) w) c
      have e2 : κ₀ w' = (((ρ₀ (rootView w'.1)).prod (D .proto (K13.frameOf w'))).prod (E .proto w')).map encode₃ := by
        change ((((ρ₀.comap (Prod.fst : P1759.Frame → RootView) measurable_fst ×ₖ D .proto).comap K13.frameOf mf) ×ₖ E .proto).map encode₃) w' = _
        rw [Kernel.map_apply _ encode₃.measurable, Kernel.prod_apply, Kernel.comap_apply, Kernel.prod_apply]
        rfl
      rw [e1, e2]
      have : IsProbabilityMeasure ((ρ s (rootView w.1)).map fun p => p c) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply c).aemeasurable).2 inferInstance
      exact ((k1.prod k2).prod k3).map encode₃.measurable

end CriticalFK.P1868
#print axioms CriticalFK.P1868.samplePools_of
