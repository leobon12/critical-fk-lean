import CriticalFK.P1899Defs

/-! P1899: `StandardPools` from its three parts: the proof of `P1868.pooledShells_of`, for standard Borel sample spaces. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1899
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P557 CriticalFK.P701 CriticalFK.S11
open CriticalFK.P1602 hiding Full SliceAlike SharedSlices PooledShells RootPools SamplePools IsRingPools pooledShells_of
open K13 (Data IsExploration)
open P1868 (Full RootPools SamplePools)

/-- The three pieces give the pools with their coupling: draw the pool from the exploration at the shell. -/
theorem pooledShells_of (hF : FieldInputMeasurable) (h1 : RootPools) (h2 : SamplePools) (h3 : StandardSlices) :
    StandardPools := by
  intro Ω₀ _ x₀ hx₀ hP q hq ht
  obtain ⟨ρ₀, ρ, hρ⟩ := h1 Ω₀ x₀ hx₀ hP
  obtain ⟨κ₀, κ, h⟩ := h2 Ω₀ x₀ hx₀ q hq ht ρ₀ ρ hρ
  have iq : IsMarkovKernel q := hq.markov
  have iκ₀ : IsMarkovKernel κ₀ := h.pool.1
  have hin := hF .free Ω₀ x₀ hx₀ .marks (by decide)
  have i0 := hin.1
  have ip : IsProbabilityMeasure (fieldInputLaw .marks x₀) := (Measure.isProbabilityMeasure_map_iff hin.2.2.1).2 i0
  obtain ⟨G, hG, hmoved⟩ := h.moved
  refine ⟨κ₀, fun s => K13.averaged q (κ s), h.pool, h.knows, fun s hs hf => ?_⟩
  have hps := h.shells s hs hf
  have iκ : IsMarkovKernel (κ s) := hps.1
  have hi := P589.inputFields_measurable P589.gaugeTarget_measurable .marks
  refine ⟨inferInstance, ?_, fun c i hci Ω Ω' _ _ _ _ x y T T' F F' L N bx by' sx sy hsc => ?_⟩
  · have hm : Measurable fun v : FieldInput × (s → Seeds) => (inputFields .marks v.1,v.2) :=
      (hi.comp measurable_fst).prodMk measurable_snd
    rw [K13.averaged_law, Measure.map_map hm (by fun_prop)]
    exact hps.2
  obtain ⟨Λ, hΛ, l1, l2, cov, acX, ac, hae⟩ := h3 Ω₀ x₀ hx₀ q hq ht c i (hf c c.2) hci Ω Ω' x y T T' F F' L N bx by' sx sy hsc
  have mc : Measurable fun p : s → Seeds => p c := measurable_pi_apply c
  let k : Kernel Full Seeds := (κ s).map fun p => p c
  have ik : IsMarkovKernel k := Kernel.IsMarkovKernel.map _ mc
  -- the two readings are measurable up to null sets
  have aX : AEMeasurable (fun r : (Pt Ω × Data) × (Pt Ω' × Data) => ((ptInput x r.1.1,r.1.2) : Full)) Λ := by
    have hX := (hF .free Ω x bx.1 .marks (by decide)).2.2.1
    have q1 : Measure.QuasiMeasurePreserving (fun r : (Pt Ω × Data) × (Pt Ω' × Data) => r.1.1.1) Λ
        (surfaceLaw .marks x) := by
      refine ⟨measurable_fst.fst.fst, ?_⟩
      have := (l1.map (measurable_fst (α := Ω × S10.WallSample) (β := MosaicMarks))).trans (fst_ac x)
      rwa [Measure.map_map measurable_fst measurable_fst.fst] at this
    exact (hX.comp_quasiMeasurePreserving q1).prodMk measurable_fst.snd.aemeasurable
  have aY : AEMeasurable (fun r : (Pt Ω × Data) × (Pt Ω' × Data) => ((ptInput y r.2.1,r.2.2) : Full)) Λ := by
    have hY := (hF .free Ω' y by'.1 .marks (by decide)).2.2.1
    have q2 : Measure.QuasiMeasurePreserving (fun r : (Pt Ω × Data) × (Pt Ω' × Data) => r.2.1.1) Λ
        (surfaceLaw .marks y) := by
      refine ⟨measurable_snd.fst.fst, ?_⟩
      have := (l2.map (measurable_fst (α := Ω' × S10.WallSample) (β := MosaicMarks))).trans (fst_ac y)
      rwa [Measure.map_map measurable_fst measurable_snd.fst] at this
    exact (hY.comp_quasiMeasurePreserving q2).prodMk measurable_snd.snd.aemeasurable
  let X := aX.mk _
  have mX : Measurable X := aX.measurable_mk
  have eX := aX.ae_eq_mk
  let K : Kernel ((Pt Ω × Data) × (Pt Ω' × Data)) Seeds := k.comap X mX
  have iK : IsMarkovKernel K := by infer_instance
  let g : ((Pt Ω × Data) × (Pt Ω' × Data)) × Seeds → (Pt Ω × Pt Ω') × Seeds :=
    fun r => ((r.1.1.1,r.1.2.1),r.2)
  have mg : Measurable g := by fun_prop
  have fstΛ : (Λ ⊗ₘ K).map Prod.fst = Λ := Measure.fst_compProd Λ K
  -- laws of input and pool, on both sides
  have eXp : (Λ ⊗ₘ K).map (fun r => (((ptInput x r.1.1.1,r.1.1.2) : Full),r.2)) =
      Λ.map (fun r => ((ptInput x r.1.1,r.1.2) : Full)) ⊗ₘ k :=
    P599.map_compProd_pull Λ K k aX (eX.mono fun r hr => congrArg k hr.symm)
  have acY : (Λ ⊗ₘ K).map (fun r => (((ptInput y r.1.2.1,r.1.2.2) : Full),r.2)) ≪ K13.jointInput x₀ q ⊗ₘ κ₀ := by
    let Y := aY.mk _
    have mY : Measurable Y := aY.measurable_mk
    have eY := aY.ae_eq_mk
    have e : (fun r : ((Pt Ω × Data) × (Pt Ω' × Data)) × Seeds =>
        (((ptInput y r.1.2.1,r.1.2.2) : Full),r.2)) =ᵐ[Λ ⊗ₘ K] fun r => (Y r.1,r.2) :=
      (P599.ae_fst_compProd Λ K eY).mono fun r hr => Prod.ext hr rfl
    rw [Measure.map_congr e]
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    have mYp : Measurable fun r : ((Pt Ω × Data) × (Pt Ω' × Data)) × Seeds => (Y r.1,r.2) :=
      (mY.comp measurable_fst).prodMk measurable_snd
    rw [Measure.map_apply mYp hA, Measure.compProd_apply (mYp hA),
      lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left (mYp hA))]
    rw [Measure.compProd_apply hA, lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hA)] at h0
    filter_upwards [ae_of_ae_map aY (ac.ae_le (h0.and hG)), ae_of_ae_map aX (acX.ae_le hG), hae, eX, eY]
      with r h5 h6 h7 h8 h9
    have h10 := hmoved s hs hf c i hci _ h6 _ h5.2 h7.1
    rw [h9] at h5 h10
    change k (X r) _ = 0
    rw [show X r = (ptInput x r.1.1,r.1.2) from h8.symm, show k (ptInput x r.1.1,r.1.2) = (κ s (ptInput x r.1.1,r.1.2)).map (fun p => p c) from
      Kernel.map_apply _ mc _]
    exact h10 h5.1
  have ig : IsProbabilityMeasure ((Λ ⊗ₘ K).map g) := (Measure.isProbabilityMeasure_map_iff mg.aemeasurable).2 inferInstance
  have proj {Z : Type} [MeasurableSpace Z] {f : (Pt Ω × Data) × (Pt Ω' × Data) → Z} (hf : Measurable f) :
      (Λ ⊗ₘ K).map (fun r => f r.1) = Λ.map f := by
    conv_rhs => rw [← fstΛ]
    rw [Measure.map_map hf measurable_fst]; rfl
  have aXp : AEMeasurable (fun r : (Pt Ω × Pt Ω') × Seeds => (ptInput x r.1.1,r.2)) ((Λ ⊗ₘ K).map g) := by
    refine AEMeasurable.prodMk ?_ measurable_snd.aemeasurable
    have hX := (hF .free Ω x bx.1 .marks (by decide)).2.2.1
    refine hX.comp_quasiMeasurePreserving (f := fun r : (Pt Ω × Pt Ω') × Seeds => r.1.1.1) ⟨by fun_prop, ?_⟩
    rw [Measure.map_map (by fun_prop) mg]
    change (Λ ⊗ₘ K).map (fun r => r.1.1.1.1) ≪ _
    rw [proj (f := fun r => r.1.1.1) (by fun_prop)]
    have := (l1.map (measurable_fst (α := Ω × S10.WallSample) (β := MosaicMarks))).trans (fst_ac x)
    rwa [Measure.map_map measurable_fst measurable_fst.fst] at this
  have aYp : AEMeasurable (fun r : (Pt Ω × Pt Ω') × Seeds => (ptInput y r.1.2,r.2)) ((Λ ⊗ₘ K).map g) := by
    refine AEMeasurable.prodMk ?_ measurable_snd.aemeasurable
    have hY := (hF .free Ω' y by'.1 .marks (by decide)).2.2.1
    refine hY.comp_quasiMeasurePreserving (f := fun r : (Pt Ω × Pt Ω') × Seeds => r.1.2.1) ⟨by fun_prop, ?_⟩
    rw [Measure.map_map (by fun_prop) mg]
    change (Λ ⊗ₘ K).map (fun r => r.1.2.1.1) ≪ _
    rw [proj (f := fun r => r.2.1.1) (by fun_prop)]
    have := (l2.map (measurable_fst (α := Ω' × S10.WallSample) (β := MosaicMarks))).trans (fst_ac y)
    rwa [Measure.map_map measurable_fst measurable_snd.fst] at this
  have md : Measurable fun r : Full × Seeds => (r.1.1,r.2) := by fun_prop
  refine ⟨(Λ ⊗ₘ K).map g, ig, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Measure.map_map (by fun_prop) mg]
    exact (proj (f := fun r => r.1.1) (by fun_prop)).le.absolutelyContinuous.trans l1
  · rw [Measure.map_map (by fun_prop) mg]
    exact (proj (f := fun r => r.2.1) (by fun_prop)).le.absolutelyContinuous.trans l2
  · have e1 : fieldInputLaw .marks x₀ ⊗ₘ (K13.averaged q (κ s)).map (fun p => p c) =
        (K13.jointInput x₀ q ⊗ₘ k).map fun r => (r.1.1,r.2) := by
      rw [Measure.compProd_map mc, K13.averaged_law, Measure.map_map (measurable_id.prodMap mc) (by fun_prop)]
      change _ = (K13.jointInput x₀ q ⊗ₘ (κ s).map fun p => p c).map _
      rw [Measure.compProd_map mc, Measure.map_map md (measurable_id.prodMap mc)]; rfl
    have h4 := (cov.compProd_left k).map md
    rw [← eXp] at h4
    rw [e1]
    refine h4.trans (le_of_eq ?_).absolutelyContinuous
    rw [AEMeasurable.map_map_of_aemeasurable md.aemeasurable, AEMeasurable.map_map_of_aemeasurable aXp mg.aemeasurable]
    · rfl
    · exact AEMeasurable.prodMk (AEMeasurable.comp_aemeasurable (f := Prod.fst) (by rw [fstΛ]; exact aX)
        measurable_fst.aemeasurable) measurable_snd.aemeasurable
  · have h4 := acY.map md
    rw [K13.averaged_law]
    refine (le_of_eq ?_).absolutelyContinuous.trans h4
    rw [AEMeasurable.map_map_of_aemeasurable md.aemeasurable, AEMeasurable.map_map_of_aemeasurable aYp mg.aemeasurable]
    · rfl
    · exact AEMeasurable.prodMk (AEMeasurable.comp_aemeasurable (f := Prod.fst) (by rw [fstΛ]; exact aY)
        measurable_fst.aemeasurable) measurable_snd.aemeasurable
  · let e : (Pt Ω × Data) × (Pt Ω' × Data) ≃ᵐ (Pt Ω × Pt Ω') × (Data × Data) :=
      ⟨⟨fun r => ((r.1.1,r.2.1),(r.1.2,r.2.2)),fun r => ((r.1.1,r.2.1),(r.1.2,r.2.2)),fun _ => rfl,fun _ => rfl⟩,
        by simp only [Equiv.coe_fn_mk]; fun_prop, by simp only [Equiv.coe_fn_symm_mk]; fun_prop⟩
    let P : Pt Ω × Pt Ω' → Prop := fun a => S16.localFields protoWindow (ptFields y a.2) =
        S16.localFields protoWindow (zoomFields (shellShift c) ((ringAt c).radius : ℂ) (i * Real.log 2) (ptFields x a.1)) ∧
      (onRed (ptInput x a.1) → onRed (ptInput y a.2)) ∧
      ∃ c' b, P1629.Normal c' ∧ SamePieces x y (shellShift c) ((ringAt c).radius : ℂ) protoBand protoWindow c' b (ptChart a.1,ptChart a.2) ∧
        SameNames L N c' b (ptChart a.1,ptChart a.2)
    have h5 : ∀ᵐ r ∂Λ.map e, P r.1 := by
      refine (e.measurableEmbedding.ae_map_iff).2 (hae.mono fun r hr => ?_)
      exact ⟨hr.1.1.1.1.1, hr.2.1, hr.2.2⟩
    have ie : IsProbabilityMeasure (Λ.map e) := (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).2 hΛ
    have h6 := ae_fst_of h5
    rw [Measure.map_map measurable_fst e.measurable] at h6
    have h7 : ((Λ ⊗ₘ K).map g).map Prod.fst = Λ.map (Prod.fst ∘ e) := by
      rw [Measure.map_map measurable_fst mg]
      exact proj (f := Prod.fst ∘ e) (measurable_fst.comp e.measurable)
    rw [← h7] at h6
    exact ae_of_ae_map measurable_fst.aemeasurable h6

end CriticalFK.P1899
#print axioms CriticalFK.P1899.pooledShells_of
