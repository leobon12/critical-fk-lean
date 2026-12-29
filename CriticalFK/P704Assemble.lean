import CriticalFK.P704Fresh
import CriticalFK.P704Near

/-! P704. The law of the profiles given the embedded input is a function of the label, in both charts (`label_decides`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P704
open I01

private theorem pair_read {O E F : Type} (m : MeasurableSpace O) [MeasurableSpace E] [MeasurableSpace F] {f : O → E}
    {k : O → F} (h : Measurable[m] f) (h' : Measurable[m] k) : Measurable[m] fun o => (f o,k o) := h.prodMk h'

/-- The fresh surface: kernels in the two charts, and how the marks move one to the other. -/
theorem fresh_kernel {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω}
    {T : CostUnits} {y : RawSurfaceData Ω'} {X : Ω' → SurfaceInput} (f : IsFresh x T y X)
    [IsProbabilityMeasure y.primary.law] (hn : MarksNear y) (hG : SamplerAt y (label .marks y))
    (hs : Settled y fun ω => (y.primary.limit ω).tree) (hlr : Measurable[readSpace y] (label .marks y))
    {ρ : Label × Label → Marks} (hρ : Measurable ρ)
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
  have h1 := tree_removed hb hl hG hlr ht hs hZ hZr
  have h2 := neutral_limit hb ht hX.snd (hl.prodMk hZ) (pair_read _ hlr hZr) q hj
  have h3 := chain ht hX.snd hl hZ κ q h1 h2
  -- input, colour number and fresh marks from the input and the label
  let θ : (S12.PrimaryInput × EmbeddedPart) × Label → (SurfaceInput × ℝ) × Marks := fun v =>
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
  have hc : Measurable fun p : (SurfaceInput × ℝ) × Marks => gaugeLabel (inputLabel .sphere p.1,p.2) :=
    gaugeLabel_measurable.comp (((inputLabel_measurable .sphere).comp measurable_fst).prodMk measurable_snd)
  have h4 : μ.map (fun ω => (((X ω,mainLimit y ω),(y.sphere ω).1.2),Z ω)) =
      (μ.map fun ω => ((X ω,mainLimit y ω),(y.sphere ω).1.2)) ⊗ₘ
        κ.comap (fun p : (SurfaceInput × ℝ) × Marks => gaugeLabel (inputLabel .sphere p.1,p.2)) hc := by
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

/-- Moving a variable by a map which knows the input. -/
theorem condDistrib_move {O A M P : Type} [MeasurableSpace O] [MeasurableSpace A] [MeasurableSpace M] [MeasurableSpace P]
    [StandardBorelSpace P] [Nonempty P] (μ : Measure O) [IsFiniteMeasure μ] {X : O → A} (hX : AEMeasurable X μ) {p : O → P}
    (hp : Measurable p) {m : A → M} (hm : Measurable m) {G : M × P → P} (hG : Measurable G) :
    ∀ᵐ o ∂μ, condDistrib (fun o => G (m (X o),p o)) X μ (X o) = (condDistrib p X μ (X o)).map fun y => G (m (X o),y) := by
  have hY := hX.measurable_mk
  have e := hX.ae_eq_mk
  have e1 : condDistrib p X μ = condDistrib p (hX.mk X) μ := condDistrib_congr (ae_eq_refl p) e
  have e2 : condDistrib (fun o => G (m (X o),p o)) X μ = condDistrib (fun o => G (m (hX.mk X o),p o)) (hX.mk X) μ :=
    condDistrib_congr (e.mono fun o h => by simp only [h]) e
  have hz : Measurable fun o => G (m (hX.mk X o),p o) := hG.comp ((hm.comp hY).prodMk hp)
  have := push_markov (condDistrib p (hX.mk X) μ) hm hG
  have h : μ.map (fun o => (hX.mk X o,G (m (hX.mk X o),p o))) =
      μ.map (hX.mk X) ⊗ₘ push (condDistrib p (hX.mk X) μ) hm G := by
    refine of_rule hY hz fun f hf => ?_
    have hf' : Measurable fun v : A × P => f (v.1,G (m v.1,v.2)) :=
      hf.comp (measurable_fst.prodMk (hG.comp ((hm.comp measurable_fst).prodMk measurable_snd)))
    refine (rule hY hp (compProd_map_condDistrib hY.aemeasurable hp.aemeasurable).symm hf').trans (lintegral_congr fun o => ?_)
    exact (push_rule _ hm hG _ (hf.comp measurable_prodMk_left)).symm
  have h' := ae_of_ae_map hY.aemeasurable (condDistrib_ae_eq_of_measure_eq_compProd hY.aemeasurable hz.aemeasurable h)
  filter_upwards [h', e] with o a b
  rw [e1, e2, b, a, push_apply _ hm hG]

/-- The law of the profiles given the embedded input is a function of the label. -/
theorem label_decides {Ω : Type} [MeasurableSpace Ω] {κ₀ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ₀ x)
    [IsProbabilityMeasure x.primary.law] {T : CostUnits} (hl : HasSurfaceLimits x T) (Q κ : Kernel Label SurfaceProfiles)
    [IsMarkovKernel Q] [IsMarkovKernel κ]
    (h1 : x.primary.law.map (fun ω => ((surfaceInput x ω,mainLimit x ω),surfaceProfiles .sphere x T ω)) =
      (x.primary.law.map fun ω => (surfaceInput x ω,mainLimit x ω)) ⊗ₘ
        Q.comap (inputLabel .sphere) (inputLabel_measurable .sphere))
    (h2 : ∀ᵐ q ∂(x.primary.law.map (label .sphere x)) ⊗ₘ marksKernel,
      (Q q.1).map (fun v => chartMove (q.2,v)) = κ (gaugeLabel q))
    (hs : x.primary.law.map (fun ω => (label .sphere x ω,(x.sphere ω).1.2)) ≪
      (x.primary.law.map (label .sphere x)) ⊗ₘ marksKernel)
    {R : SurfaceInput → ℝ} (hR : Measurable R) (hR' : ∀ᵐ ω ∂x.primary.law, mainLimit x ω = R (surfaceInput x ω))
    (g : ReadChart) (hg : g ≠ .finite) :
    ∃ k : Kernel Label SurfaceProfiles, IsMarkovKernel k ∧ ∀ᵐ ω ∂x.primary.law,
      condDistrib (surfaceProfiles g x T) (surfaceInput x) x.primary.law (surfaceInput x ω) = k (label g x ω) := by
  let μ := x.primary.law
  have hX := (P589.SurfaceInputMeasurable_of κ₀ Ω x hx).2
  have hp : Measurable (surfaceProfiles .sphere x T) := (hl .sphere).2.1
  have hU : AEMeasurable (fun ω => (surfaceInput x ω,mainLimit x ω)) μ := hX.prodMk (mainLimit_measurable hx).aemeasurable
  have e0 (ω : Ω) : inputLabel .sphere (surfaceInput x ω,mainLimit x ω) = label .sphere x ω := rfl
  have a1 := ae_of_ae_map hU (condDistrib_ae_eq_of_measure_eq_compProd hU hp.aemeasurable h1)
  have hh : Measurable fun v : SurfaceInput => inputLabel .sphere (v,R v) :=
    (inputLabel_measurable .sphere).comp (measurable_id.prodMk hR)
  have a2 : ∀ᵐ ω ∂μ, condDistrib (surfaceProfiles .sphere x T) (surfaceInput x) μ (surfaceInput x ω) =
      Q (label .sphere x ω) := by
    filter_upwards [condDistrib_of_factor μ hp.aemeasurable hU (measurable_fst (α := SurfaceInput) (β := ℝ)) hh Q (by
      filter_upwards [a1, hR'] with ω a b
      rw [a, Kernel.comap_apply, b]), hR'] with ω a b
    rw [a, ← b, e0]
  cases g with
  | finite => exact absurd rfl hg
  | sphere => exact ⟨Q, inferInstance, a2⟩
  | marks =>
    refine ⟨κ, inferInstance, ?_⟩
    have hz : Measurable fun v : SurfaceInput => (v.2.1.1.1.2 : Marks) := by fun_prop
    have hlm : Measurable fun ω => (label .sphere x ω,(x.sphere ω).1.2) :=
      (label_measurable hx .sphere).prodMk (P589.surface_core κ₀ x hx).2.2.1.fst.snd
    have a3 := condDistrib_move μ hX hp hz chartMove_measurable
    have a4 : ∀ᵐ ω ∂μ, (Q (label .sphere x ω)).map (fun v => chartMove ((x.sphere ω).1.2,v)) =
        κ (gaugeLabel (label .sphere x ω,(x.sphere ω).1.2)) := ae_of_ae_map hlm.aemeasurable (hs.ae_le h2)
    have e1 : (fun ω => chartMove ((surfaceInput x ω).2.1.1.1.2,surfaceProfiles .sphere x T ω)) = surfaceProfiles .marks x T :=
      funext fun ω => (profiles_move x T ω).symm
    rw [e1] at a3
    filter_upwards [a2, a3, a4] with ω a b c
    rw [b, a, label_marks]
    exact c

end CriticalFK.P704
