import CriticalFK.P1831Removal
import CriticalFK.P704Main

/-! P1831. The assembly of P704 with the repaired history: the targets of `P704Plan` from its Gaps 1, 2, 3, 4, 8 and the repaired
Gaps 5, 6, 7 of `P1831Defs`. The proofs are those of P704Assemble, P704Main, P704Plan. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1831
open I01 P704

private theorem pair_read {O E F : Type} (m : MeasurableSpace O) [MeasurableSpace E] [MeasurableSpace F] {f : O → E}
    {k : O → F} (h : Measurable[m] f) (h' : Measurable[m] k) : Measurable[m] fun o => (f o,k o) := h.prodMk h'

/-- The fresh surface: kernels in the two charts, and how the marks move one to the other. -/
theorem fresh_kernel {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω}
    {T : CostUnits} {y : RawSurfaceData Ω'} {X : Ω' → SurfaceInput} (f : IsFresh x T y X)
    [IsProbabilityMeasure y.primary.law] (hn : MarksNear y) (hG : SamplerAt y (label .marks y))
    (hs : Settled y fun ω => (y.primary.limit ω).tree) (hlr : Measurable[readSpace y] (label .marks y))
    {ρ : Label × Label → P704.Marks} (hρ : Measurable ρ)
    (hr : ∀ᵐ ω ∂y.primary.law, ρ (label .sphere y ω,label .marks y ω) = (y.sphere ω).1.2) :
    ∃ (Q κ : Kernel Label SurfaceProfiles), IsMarkovKernel Q ∧ IsMarkovKernel κ ∧
      y.primary.law.map (fun ω => ((X ω,mainLimit y ω),surfaceProfiles .sphere y T ω)) =
        (y.primary.law.map fun ω => (X ω,mainLimit y ω)) ⊗ₘ Q.comap (inputLabel .sphere) (inputLabel_measurable .sphere) ∧
      ∀ᵐ q ∂(y.primary.law.map fun ω => inputLabel .sphere (X ω,mainLimit y ω)) ⊗ₘ marksKernel,
        (Q q.1).map (fun v => chartMove (q.2,v)) = κ (gaugeLabel q) := by
  obtain ⟨κ', hy, _⟩ := f.surface
  obtain ⟨q, hq, hj⟩ := f.neutral
  let μ := y.primary.law
  let t := fun ω => (y.primary.limit ω).tree
  let l := label .marks y
  let Z := surfaceProfiles .marks y T
  have hb := bare_measurable hy
  have ht : Measurable t := (P589.surface_core κ' y hy).2.1.fst
  have hl : Measurable l := label_measurable hy .marks
  have hp : Measurable (surfaceProfiles .sphere y T) := f.profiles
  have hX := f.input
  have hw : Measurable fun ω => (y.sphere ω).1.2 := (P589.surface_core κ' y hy).2.2.1.fst.snd
  have hZ : Measurable Z := by
    have := chartMove_measurable.comp (hw.prodMk hp)
    exact (show Z = _ from funext fun ω => profiles_move y T ω) ▸ this
  have hm := mainLimit_measurable hy
  have hu : Measurable fun ω => (X ω,mainLimit y ω) := hX.prodMk hm
  have hZr := profiles_read hn f.values f.limits
  let κ := condDistrib Z l μ
  have h1 := tree_removed hb rfl hl hG hlr ht hs hZ hZr
  have h2 := neutral_limit hb ht hX.snd (hl.prodMk hZ) (pair_read _ hlr hZr) q hj
  have h3 := chain ht hX.snd hl hZ κ q h1 h2
  -- input, colour number and fresh marks from the input and the label
  let θ : (S12.PrimaryInput × EmbeddedPart) × Label → (SurfaceInput × ℝ) × P704.Marks := fun v =>
    (((v.1.1,v.1.2),v.2.2),ρ (inputLabel .sphere ((v.1.1,v.1.2),v.2.2),v.2))
  have hθ : Measurable θ := by
    have a : Measurable fun v : (S12.PrimaryInput × EmbeddedPart) × Label => (((v.1.1,v.1.2),v.2.2) : SurfaceInput × ℝ) := by
      fun_prop
    exact a.prodMk (hρ.comp (((inputLabel_measurable .sphere).comp a).prodMk measurable_snd))
  have el : ∀ᵐ ω ∂μ, inputLabel .sphere (X ω,mainLimit y ω) = label .sphere y ω := f.core.mono fun ω h => by
    simp only [inputLabel, label, coreData, gaugeTarget, reduceCtorEq, ite_false, h.2.1, h.2.2]
  have eθ : ∀ᵐ ω ∂μ, θ ((t ω,(X ω).2),l ω) = ((X ω,mainLimit y ω),(y.sphere ω).1.2) := by
    filter_upwards [f.core, el, hr] with ω a b c
    have e1 : (t ω,(X ω).2) = X ω := Prod.ext a.1 rfl
    have e2 : (l ω).2 = mainLimit y ω := rfl
    simp only [θ, e2]
    rw [e1, b, c]
  have hc : Measurable fun p : (SurfaceInput × ℝ) × P704.Marks => gaugeLabel (inputLabel .sphere p.1,p.2) :=
    gaugeLabel_measurable.comp (((inputLabel_measurable .sphere).comp measurable_fst).prodMk measurable_snd)
  have h4 : μ.map (fun ω => (((X ω,mainLimit y ω),(y.sphere ω).1.2),Z ω)) =
      (μ.map fun ω => ((X ω,mainLimit y ω),(y.sphere ω).1.2)) ⊗ₘ
        κ.comap (fun p : (SurfaceInput × ℝ) × P704.Marks => gaugeLabel (inputLabel .sphere p.1,p.2)) hc := by
    refine of_rule (hu.prodMk hw) hZ fun k hk => ?_
    have hk' : Measurable fun v : ((S12.PrimaryInput × EmbeddedPart) × Label) × SurfaceProfiles => k (θ v.1,v.2) :=
      hk.comp ((hθ.comp measurable_fst).prodMk measurable_snd)
    have := rule ((ht.prodMk hX.snd).prodMk hl) hZ h3 hk'
    simp only [Kernel.comap_apply] at this ⊢
    refine (lintegral_congr_ae (eθ.mono fun ω h => by simp only [h])).symm.trans (this.trans (lintegral_congr_ae ?_))
    filter_upwards [eθ, el] with ω a b
    simp only [a, b, ← label_marks]
    rfl
  obtain ⟨Q, hQ, h5, h6⟩ := two_charts hu hw hp hZ (inputLabel_measurable .sphere) gaugeLabel_measurable
    chartMove_measurable chartBack_measurable (Eventually.of_forall (profiles_move y T))
    (Eventually.of_forall (profiles_back y T)) κ marksKernel h4 f.marks
  exact ⟨Q, κ, hQ, inferInstance, h5, h6⟩


/-- One surface x, with a fresh surface y next to it. -/
theorem decide_of_fresh (hf : FieldInputMeasurable) {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {κ₀ : SurfaceKind}
    {x : RawSurfaceData Ω} (hx : IsSurface κ₀ x) {T : CostUnits} (hl : HasSurfaceLimits x T) {y : RawSurfaceData Ω'}
    {X : Ω' → SurfaceInput} (f : IsFresh x T y X) (hn : MarksNear y)
    (hr : ∀ C, MeasurableSet C → ReadSet y (label .marks y ⁻¹' C)) (hG : SamplerAt y (label .marks y))
    (hs : ∀ [IsProbabilityMeasure y.primary.law], Settled y fun ω => (y.primary.limit ω).tree)
    (hm : MarksFromLabels y) (hw : MarksSpread x) (hc : ColoursFromInput x) (hF : LabelFromFields x)
    (g : ReadChart) (hg : g ≠ .finite) (K : Set ℂ) [IsFiniteMeasure x.primary.law] :
    ∃ k : Kernel (PlaneField × S10.AuxiliaryField) SurfaceProfiles, IsMarkovKernel k ∧
      ∀ᵐ s ∂surfaceLaw' g x, condDistrib (fun ω => restrictProfiles K (surfaceProfiles g x T ω)) (surfaceInput x)
        x.primary.law (surfaceInput x s.1) = k (inputFields g (fieldInput x s)) := by
  have := (P589.surface_core κ₀ x hx).1
  obtain ⟨κ', hy, _⟩ := f.surface
  have := (P589.surface_core κ' y hy).1
  obtain ⟨ρ, hρ, hρ'⟩ := hm
  obtain ⟨R, hR, hR'⟩ := hc
  obtain ⟨F, hFm, hF⟩ := hF g hg
  have hlr : Measurable[readSpace y] (label .marks y) := fun C hC =>
    ⟨(label_measurable hy .marks hC).nullMeasurableSet, hr C hC⟩
  obtain ⟨Q, κ, _, _, e1, e2⟩ := fresh_kernel f hn hG hs hlr hρ hρ'
  have hX := (P589.SurfaceInputMeasurable_of κ₀ Ω x hx).2
  have hU : AEMeasurable (fun ω => (surfaceInput x ω,mainLimit x ω)) x.primary.law :=
    hX.prodMk (mainLimit_measurable hx).aemeasurable
  have hV : Measurable fun ω => (X ω,mainLimit y ω) := f.input.prodMk (mainLimit_measurable hy)
  have e3 : (y.primary.law.map fun ω => (X ω,mainLimit y ω)) = x.primary.law.map fun ω => (surfaceInput x ω,mainLimit x ω) := by
    have := congrArg (Measure.map Prod.fst) f.same
    rwa [Measure.map_map measurable_fst (hV.prodMk f.profiles),
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hU.prodMk (hl .sphere).2.1.aemeasurable)] at this
  have hi := inputLabel_measurable .sphere
  have e4 : (y.primary.law.map fun ω => inputLabel .sphere (X ω,mainLimit y ω)) = x.primary.law.map (label .sphere x) := by
    have := congrArg (Measure.map (inputLabel .sphere)) e3
    rwa [Measure.map_map hi hV, AEMeasurable.map_map_of_aemeasurable hi.aemeasurable hU] at this
  rw [f.same, e3] at e1
  rw [e4] at e2
  obtain ⟨k, hk, e⟩ := label_decides hx hl Q κ e1 e2 hw hR hR' g hg
  have hKm := restrictProfiles_measurable K
  have : IsMarkovKernel (k.map (restrictProfiles K)) := Kernel.IsMarkovKernel.map _ hKm
  refine ⟨(k.map (restrictProfiles K)).comap F hFm, inferInstance, ?_⟩
  have q : Measure.QuasiMeasurePreserving Prod.fst (surfaceLaw' g x) x.primary.law :=
    ⟨measurable_fst, (fst_surfaceLaw' hf hx hg).le.absolutelyContinuous⟩
  have a := ae_of_ae_map hX (condDistrib_comp hX (hl g).2.1.aemeasurable hKm)
  filter_upwards [q.ae a, q.ae e, hF] with s a b c
  rw [Kernel.comap_apply, c, Kernel.map_apply _ hKm, ← b, ← Kernel.map_apply _ hKm]
  exact a

section Assembly
variable (hf : FieldInputMeasurable) (hP : P8_5_surface) (hL : S16.L8_6) (hW : S10.P6_1) (hE : S03.E3_1a) (hE' : S03.E3_1b)
  (hR : S08.P5_11) (hC : S09.P5_16) (hA : S09.P5_17)
  (h1 : P704.Gap1) (h2 : P704.Gap2) (h3 : P704.Gap3) (h4 : P704.Gap4) (h5 : Gap5') (h6 : Gap6') (h7 : Gap7') (h8 : P704.Gap8)
include hf hP hL hW hE hE' hR hC hA h1 h2 h3 h4 h5 h6 h7 h8

theorem fieldsDecide_repaired : FieldsDecide' := by
  intro κ Ω _ x T hx hsh hT hl g hg _ K _
  obtain ⟨Ω', _, y, X, f⟩ := h8 κ Ω x T hx hsh hT hl
  obtain ⟨κ', hy, hys⟩ := f.surface
  obtain ⟨hn, hr⟩ := h3 hP κ' Ω' y hy hys
  obtain ⟨b, r, hs⟩ := h6 hR hC κ' Ω' y hy hn
  obtain ⟨hc, hF⟩ := h2 hf hL hW κ Ω x hx
  exact decide_of_fresh hf hx hl f hn hr (h5 h4 hE hE' hC hA κ' Ω' y hy hn)
    (tree_settled b r fun a s => s.rec (h7 hR hC κ' Ω' y hy hn a) (hs a)) (h1 κ' Ω' y hy).1 (h1 κ Ω x hx).2 hc hF g hg K

theorem U8_7c_repaired : I01.U8_7c_actual := U8_7c_from' hf (fieldsDecide_repaired hf hP hL hW hE hE' hR hC hA h1 h2 h3 h4 h5 h6 h7 h8)

theorem U8_7e_repaired : I01.U8_7e_actual := U8_7e_from' hf (fieldsDecide_repaired hf hP hL hW hE hE' hR hC hA h1 h2 h3 h4 h5 h6 h7 h8)

end Assembly

end CriticalFK.P1831
