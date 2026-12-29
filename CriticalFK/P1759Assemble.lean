import CriticalFK.P1759Knows
import CriticalFK.P1602Moved
import CriticalFK.P1759Proto

/-! P1759: `P1602.SamplePools` from a recipe for directions and a recipe for endpoints, each for one spot. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1759
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P557 CriticalFK.P701 CriticalFK.S11 CriticalFK.P1602

theorem apart_shells {s : Finset GridCode} (hs : Separated s) : Apart fun c : s => Spot.shell c := by
  have h : ∀ c : GridCode, (shellWindow c : Set ℂ) ⊆ shellBand ringGeometry (ringAt c) := fun c w hw => by
    change ringGeometry.inner * (ringAt c).radius < dist w (ringAt c).center ∧
      dist w (ringAt c).center < ringGeometry.outer * (ringAt c).radius
    rw [dist_eq_norm]
    exact hw
  intro c d hcd
  exact (hs c c.2 d d.2 fun e => hcd (Subtype.ext e)).mono (h c) (h d)

/-- One spot is a family with one member. -/
theorem single_law {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A) [IsProbabilityMeasure μ] {g : A → B}
    (hg : Measurable g) (D : Kernel A Seeds) [IsMarkovKernel D]
    (h : (μ ⊗ₘ piKernel fun _ : Unit => D).map (fun r => (g r.1,r.2)) = (μ.map g).prod (Measure.pi fun _ => seedsLaw)) :
    (μ ⊗ₘ D).map (fun r => (g r.1,r.2)) = (μ.map g).prod seedsLaw := by
  have : IsProbabilityMeasure (μ.map g) := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  have m : Measurable fun p : Unit → Seeds => p () := measurable_pi_apply ()
  have e : (piKernel fun _ : Unit => D).map (fun p => p ()) = D := by
    ext1 a
    rw [Kernel.map_apply _ m]
    exact (measurePreserving_eval (fun _ : Unit => D a) ()).map_eq
  have h1 := congrArg (Measure.map (Prod.map id fun p : Unit → Seeds => p ())) h
  rw [Measure.map_map (measurable_id.prodMap m) (by fun_prop), ← Measure.map_prod_map _ _ measurable_id m, Measure.map_id,
    (measurePreserving_eval (fun _ : Unit => seedsLaw) ()).map_eq] at h1
  conv_lhs => rw [← e]
  rw [Measure.compProd_map m, Measure.map_map (by fun_prop) (measurable_id.prodMap m)]
  exact h1

/-- One member of a family of three pools. -/
theorem encodeAll_eval {I : Type} [Fintype I] (α : Measure (I → Seeds)) [IsProbabilityMeasure α] (β γ : I → Measure Seeds)
    [∀ i, IsProbabilityMeasure (β i)] [∀ i, IsProbabilityMeasure (γ i)] (i : I) :
    (((α.prod (Measure.pi β)).prod (Measure.pi γ)).map encodeAll).map (fun p => p i) =
      (((α.map fun p => p i).prod (β i)).prod (γ i)).map encode₃ := by
  have m : Measurable fun p : I → Seeds => p i := measurable_pi_apply i
  have : IsProbabilityMeasure (α.map fun p => p i) := (Measure.isProbabilityMeasure_map_iff m.aemeasurable).2 inferInstance
  rw [← (measurePreserving_eval β i).map_eq, ← (measurePreserving_eval γ i).map_eq]
  change _ = (((α.map fun p => p i).prod ((Measure.pi β).map fun p => p i)).prod ((Measure.pi γ).map fun p => p i)).map encode₃
  rw [Measure.map_prod_map _ _ m m, Measure.map_prod_map _ _ (m.prodMap m) m, Measure.map_map m encodeAll_measurable,
    Measure.map_map encode₃.measurable ((m.prodMap m).prodMap m)]
  rfl

theorem samplePools_of (hF : FieldInputMeasurable) (hD : ForLaws fun Λ => DirectionPoolExists (Λ.map frameOf))
    (hS : ForLaws fun Λ => SignedLocal (Λ.map frameOf)) (hE : ForLaws EndpointPoolExists) : SamplePools := by
  intro Ω _ x hx q hq ρ₀ ρ hρ
  obtain ⟨D, iD, hD⟩ := hD Ω x hx q hq
  obtain ⟨E, iE, hE⟩ := hE Ω x hx q hq
  have hS := hS Ω x hx q hq
  have iq : IsMarkovKernel q := hq.1
  have iρ : IsMarkovKernel ρ₀ := hρ.markov
  have hin := hF .free Ω x hx .marks (by decide)
  have i0 := hin.1
  have ip : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff hin.2.2.1).2 i0
  let Λ : Measure Full := P598.jointInput .marks x q
  have iΛ : IsProbabilityMeasure Λ := P598.joint_probability q
  let μ : Measure Frame := Λ.map frameOf
  have mf := frameOf_measurable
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
    (((ρ₀.comap (Prod.fst : Frame → RootView) measurable_fst ×ₖ D .proto).comap frameOf mf) ×ₖ E .proto).map encode₃
  let κ : (s : Finset GridCode) → Kernel Full (s → Seeds) := fun s =>
    if h : IsMarkovKernel (ρ s) then
      (((((ρ s).comap (Prod.fst : Frame → RootView) measurable_fst) ×ₖ piKernel fun c : s => D (.shell c)).comap frameOf mf) ×ₖ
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
    have m1 : Measurable fun r : Full × ((Seeds × Seeds) × Seeds) => ((frameOf r.1).1.1,r.2) :=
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
    refine knows_encode _ encode₃ (hE.shows .proto protoWindow_room (Seeds × Seeds) _ ?_)
    intro _
    obtain ⟨N, f, hN, hf, hl⟩ := hρ.list
    have h1 := hS protoWindow protoWindow_room protoWindow_connected (Seeds × Seeds)
      (ρ₀.comap (Prod.fst : Frame → RootView) measurable_fst ×ₖ D .proto) (hD.shows .proto protoWindow_room Seeds _)
    have h2 := root_classes (μ := μ) ρ₀ (D .proto) hN hf (by rw [eR]; exact hl)
    filter_upwards [h1, h2] with l h1 h2
    filter_upwards [h1, h2] with ω h1 h2
    exact ⟨h1, h2⟩
  · -- the pools of the shells
    obtain ⟨iρs, hρs⟩ := hρ.shells s hs hf
    have eκ : κ s = (((((ρ s).comap (Prod.fst : Frame → RootView) measurable_fst) ×ₖ piKernel fun c : s => D (.shell c)).comap
        frameOf mf) ×ₖ piKernel fun c : s => E (.shell c)).map encodeAll := by
      change (if h : _ then _ else _) = _
      rw [dite_eq_left iρs]
    have h1 := joint_law Λ mf measurable_fst measurable_fst (ρ s) (piKernel fun c : s => D (.shell c))
      (piKernel fun c : s => E (.shell c)) (hE.fresh s (fun c => .shell c) (apart_shells hs))
      (hD.fresh s (fun c => .shell c) (apart_shells hs)) (by rw [eF, eR]; exact hρs)
    rw [eF] at h1
    have h2 := congrArg (Measure.map (Prod.map id encodeAll)) h1
    have m1 : Measurable fun r : Full × (((s → Seeds) × (s → Seeds)) × (s → Seeds)) => ((frameOf r.1).1.1,r.2) :=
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
    refine ⟨{w | rootView w.1 ∈ G₁ ∧ frameOf w ∈ G₂ ∧ w ∈ G₃}, ?_, fun s hs hf c i hi w hw w' hw' ha => ?_⟩
    · have k1 : ∀ᵐ w ∂Λ, rootView w.1 ∈ G₁ := by
        rw [← eR] at h1
        exact ae_of_ae_map mf.aemeasurable (ae_of_ae_map measurable_fst.aemeasurable h1)
      filter_upwards [k1, ae_of_ae_map mf.aemeasurable h2, h3] with w a b c using ⟨a, b, c⟩
    · obtain ⟨iρs, -⟩ := hρ.shells s hs hf
      have k1 := m1 s hs hf c i hi _ hw.1 _ hw'.1 ha.1
      have k2 := m2 c i (hf c c.2) hi _ hw.2.1 _ hw'.2.1 ⟨ha.1, ha.2.1⟩
      have k3 := m3 c i (hf c c.2) hi _ hw.2.2 _ hw'.2.2 ha
      have e1 : (κ s w).map (fun p => p c) = ((((ρ s (rootView w.1)).map fun p => p c).prod (D (.shell c) (frameOf w))).prod
          (E (.shell c) w)).map encode₃ := by
        have : κ s = (((((ρ s).comap (Prod.fst : Frame → RootView) measurable_fst) ×ₖ piKernel fun c : s => D (.shell c)).comap
            frameOf mf) ×ₖ piKernel fun c : s => E (.shell c)).map encodeAll := by
          change (if h : _ then _ else _) = _
          rw [dite_eq_left iρs]
        rw [this, Kernel.map_apply _ encodeAll_measurable, Kernel.prod_apply, Kernel.comap_apply, Kernel.prod_apply]
        exact encodeAll_eval (ρ s (rootView w.1)) (fun c : s => D (.shell c) (frameOf w)) (fun c : s => E (.shell c) w) c
      have e2 : κ₀ w' = (((ρ₀ (rootView w'.1)).prod (D .proto (frameOf w'))).prod (E .proto w')).map encode₃ := by
        change ((((ρ₀.comap (Prod.fst : Frame → RootView) measurable_fst ×ₖ D .proto).comap frameOf mf) ×ₖ E .proto).map encode₃) w' = _
        rw [Kernel.map_apply _ encode₃.measurable, Kernel.prod_apply, Kernel.comap_apply, Kernel.prod_apply]
        rfl
      rw [e1, e2]
      have : IsProbabilityMeasure ((ρ s (rootView w.1)).map fun p => p c) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply c).aemeasurable).2 inferInstance
      exact ((k1.prod k2).prod k3).map encode₃.measurable

end CriticalFK.P1759
#print axioms CriticalFK.P1759.samplePools_of
