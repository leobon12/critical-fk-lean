import CriticalFK.P1759Defs

/-! P1759: laws of joint pools; two pools of seeds in one. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1759
open CriticalFK.I01

/-! Two seeds in one. -/

instance seedLaw_prob : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
instance seedsLaw_prob : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance

theorem encode_exists : ∃ e : Seeds × Seeds ≃ᵐ Seeds, (seedsLaw.prod seedsLaw).map e = seedsLaw := by
  obtain ⟨k⟩ : Nonempty (Fin 2 × SeedKey ≃ SeedKey) := inferInstance
  let e₀ : (Fin 2 → Seeds) ≃ᵐ Seeds × Seeds := MeasurableEquiv.finTwoArrow
  let e₁ : (Fin 2 → Seeds) ≃ᵐ (Fin 2 × SeedKey → ℝ) := (MeasurableEquiv.curry (Fin 2) SeedKey ℝ).symm
  let e₂ : (Fin 2 × SeedKey → ℝ) ≃ᵐ Seeds := MeasurableEquiv.piCongrLeft (fun _ => ℝ) k
  have h0 : (Measure.pi fun _ : Fin 2 => seedsLaw).map e₀ = seedsLaw.prod seedsLaw :=
    (measurePreserving_finTwoArrow seedsLaw).map_eq
  have h1 : (Measure.pi fun _ : Fin 2 => seedsLaw).map e₁ = Measure.infinitePi fun _ => seedLaw := by
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_map_curry_symm fun (_ : Fin 2) (_ : SeedKey) => seedLaw
  have h2 : (Measure.infinitePi fun _ : Fin 2 × SeedKey => seedLaw).map e₂ = seedsLaw :=
    Measure.infinitePi_map_piCongrLeft (μ := fun _ : SeedKey => seedLaw) k
  refine ⟨e₀.symm.trans (e₁.trans e₂), ?_⟩
  have h3 : (Measure.pi fun _ : Fin 2 => seedsLaw).map (e₂ ∘ e₁) = seedsLaw := by
    rw [← Measure.map_map e₂.measurable e₁.measurable, h1, h2]
  refine Eq.trans ?_ h3
  rw [← h0, Measure.map_map (MeasurableEquiv.measurable _) e₀.measurable]
  congr 1
  funext x; simp

def encode : Seeds × Seeds ≃ᵐ Seeds := encode_exists.choose
theorem encode_law : MeasurePreserving encode (seedsLaw.prod seedsLaw) seedsLaw :=
  ⟨encode.measurable,encode_exists.choose_spec⟩

/-- Three seeds in one. -/
def encode₃ : (Seeds × Seeds) × Seeds ≃ᵐ Seeds := (encode.prodCongr (MeasurableEquiv.refl _)).trans encode

theorem encode₃_law : MeasurePreserving encode₃ ((seedsLaw.prod seedsLaw).prod seedsLaw) seedsLaw :=
  encode_law.comp (encode_law.prod (MeasurePreserving.id _))

theorem encode₃_apply (t : (Seeds × Seeds) × Seeds) : encode₃ t = encode (encode t.1,t.2) := rfl

/-- Coordinatewise. -/
def encodeAll {I : Type} (t : ((I → Seeds) × (I → Seeds)) × (I → Seeds)) : I → Seeds :=
  fun i => encode₃ ((t.1.1 i,t.1.2 i),t.2 i)

theorem encodeAll_measurable {I : Type} : Measurable (encodeAll (I := I)) :=
  measurable_pi_iff.2 fun i => encode₃.measurable.comp (by fun_prop)

theorem encodeAll_law {I : Type} [Fintype I] : MeasurePreserving (encodeAll (I := I))
    (((Measure.pi fun _ => seedsLaw).prod (Measure.pi fun _ => seedsLaw)).prod (Measure.pi fun _ => seedsLaw))
    (Measure.pi fun _ => seedsLaw) := by
  have a := (measurePreserving_arrowProdEquivProdArrow Seeds Seeds I (fun _ => seedsLaw) (fun _ => seedsLaw)).symm
  have b := (measurePreserving_arrowProdEquivProdArrow (Seeds × Seeds) Seeds I (fun _ => seedsLaw.prod seedsLaw)
    (fun _ => seedsLaw)).symm
  exact (measurePreserving_pi _ _ fun _ => encode₃_law).comp (b.comp (a.prod (MeasurePreserving.id _)))

/-! The law of three pools, each drawn from more than the last one reads. -/

variable {W U R F A B C : Type*} [MeasurableSpace W] [MeasurableSpace U] [MeasurableSpace R] [MeasurableSpace F]
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

/-- A pool which is independent of the reading g is independent of everything which is drawn from g. -/
theorem peel (μ : Measure W) [IsProbabilityMeasure μ] {g : W → U} (hg : Measurable g) (K : Kernel W C) [IsMarkovKernel K]
    {γ : Measure C} [IsProbabilityMeasure γ] (h : (μ ⊗ₘ K).map (fun r => (g r.1,r.2)) = (μ.map g).prod γ)
    (ρ : Kernel U A) [IsMarkovKernel ρ] :
    (μ ⊗ₘ (ρ.comap g hg ×ₖ K)).map (fun r => ((g r.1,r.2.1),r.2.2)) = ((μ.map g) ⊗ₘ ρ).prod γ := by
  have : IsProbabilityMeasure (μ.map g) := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have m1 : Measurable fun r : W × (A × C) => ((g r.1,r.2.1),r.2.2) := by fun_prop
  have m2 : Measurable fun r : W × C => (g r.1,r.2) := by fun_prop
  let H : U × C → ℝ≥0∞ := fun z => ∫⁻ a, f ((z.1,a),z.2) ∂ρ z.1
  have hH : Measurable H := by
    have h1 : Measurable fun t : (U × C) × A => f ((t.1.1,t.2),t.1.2) := hf.comp (by fun_prop)
    exact h1.lintegral_kernel_prod_right' (κ := ρ.comap (Prod.fst : U × C → U) measurable_fst)
  have m3 : Measurable fun r : W × C => H (g r.1,r.2) := hH.comp m2
  have m4 : Measurable fun r : W × (A × C) => f ((g r.1,r.2.1),r.2.2) := hf.comp m1
  have h2 := congrArg (fun m => ∫⁻ z, H z ∂m) h
  rw [lintegral_map hH m2, Measure.lintegral_compProd m3, lintegral_prod _ hH.aemeasurable] at h2
  rw [lintegral_map hf m1, Measure.lintegral_compProd m4, lintegral_prod _ hf.aemeasurable,
    Measure.lintegral_compProd hf.lintegral_prod_right']
  calc _ = ∫⁻ w, ∫⁻ c, H (g w,c) ∂K w ∂μ := by
        refine lintegral_congr fun w => ?_
        have m5 : Measurable fun b : A × C => f ((g w,b.1),b.2) := hf.comp (by fun_prop)
        rw [Kernel.prod_apply]
        exact lintegral_prod_symm' _ m5
    _ = _ := h2
    _ = _ := by
        refine lintegral_congr fun u => ?_
        have m6 : Measurable (Function.uncurry fun (c : C) (a : A) => f ((u,a),c)) :=
          hf.comp (by fun_prop : Measurable fun t : C × A => ((u,t.2),t.1))
        exact lintegral_lintegral_swap (μ := γ) (ν := ρ u) m6.aemeasurable

/-- Three pools: `ρ` reads g₂ ∘ g₁, `D` reads g₁, `K` reads everything. -/
theorem joint_law (μ : Measure W) [IsProbabilityMeasure μ] {g₁ : W → U} (h₁ : Measurable g₁) {g₂ : U → R} (h₂ : Measurable g₂)
    {φ : R → F} (hφ : Measurable φ) (ρ : Kernel R A) [IsMarkovKernel ρ] (D : Kernel U B) [IsMarkovKernel D] (K : Kernel W C)
    [IsMarkovKernel K] {α : Measure A} {β : Measure B} {γ : Measure C} [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    [IsProbabilityMeasure γ]
    (hK : (μ ⊗ₘ K).map (fun r => (g₁ r.1,r.2)) = (μ.map g₁).prod γ)
    (hD : ((μ.map g₁) ⊗ₘ D).map (fun r => (g₂ r.1,r.2)) = ((μ.map g₁).map g₂).prod β)
    (hρ : (((μ.map g₁).map g₂) ⊗ₘ ρ).map (fun r => (φ r.1,r.2)) = (((μ.map g₁).map g₂).map φ).prod α) :
    (μ ⊗ₘ (((ρ.comap g₂ h₂ ×ₖ D).comap g₁ h₁) ×ₖ K)).map (fun r => (φ (g₂ (g₁ r.1)),r.2)) =
      (((μ.map g₁).map g₂).map φ).prod ((α.prod β).prod γ) := by
  have i1 : IsProbabilityMeasure (μ.map g₁) := (Measure.isProbabilityMeasure_map_iff h₁.aemeasurable).2 inferInstance
  have i2 : IsProbabilityMeasure ((μ.map g₁).map g₂) := (Measure.isProbabilityMeasure_map_iff h₂.aemeasurable).2 inferInstance
  have i3 : IsProbabilityMeasure (((μ.map g₁).map g₂).map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).2 inferInstance
  have p1 := peel μ h₁ K hK (ρ.comap g₂ h₂ ×ₖ D)
  have p2 := peel (μ.map g₁) h₂ D hD ρ
  have m1 : Measurable fun t : (U × (A × B)) × C => (φ (g₂ t.1.1),(t.1.2,t.2)) := by fun_prop
  have m0 : Measurable fun r : W × ((A × B) × C) => ((g₁ r.1,r.2.1),r.2.2) := by fun_prop
  have q1 := congrArg (Measure.map fun t : (U × (A × B)) × C => (φ (g₂ t.1.1),(t.1.2,t.2))) p1
  rw [Measure.map_map m1 m0] at q1
  refine Eq.trans ?_ (q1.trans ?_)
  · rfl
  have e2 : ((μ.map g₁) ⊗ₘ (ρ.comap g₂ h₂ ×ₖ D)).map (fun r => (φ (g₂ r.1),r.2)) =
      (((μ.map g₁).map g₂).map φ).prod (α.prod β) := by
    have q2 := congrArg (Measure.map fun t : (R × A) × B => (φ t.1.1,(t.1.2,t.2))) p2
    rw [Measure.map_map (by fun_prop) (by fun_prop)] at q2
    refine Eq.trans ?_ (q2.trans ?_)
    · rfl
    have q3 := congrArg (fun m : Measure (F × A) => (m.prod β).map MeasurableEquiv.prodAssoc) hρ
    rw [(measurePreserving_prodAssoc _ α β).map_eq] at q3
    rw [← q3]
    conv_rhs => rw [← Measure.map_id (μ := β)]
    rw [Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop)]
    rfl
  have q4 := congrArg (fun m : Measure (F × (A × B)) => (m.prod γ).map MeasurableEquiv.prodAssoc) e2
  rw [(measurePreserving_prodAssoc _ (α.prod β) γ).map_eq] at q4
  rw [← q4]
  conv_rhs => rw [← Measure.map_id (μ := γ)]
  rw [Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop)]
  rfl

end CriticalFK.P1759
