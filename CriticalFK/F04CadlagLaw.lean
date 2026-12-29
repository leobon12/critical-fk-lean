import CriticalFK.F04LevyTransfer

/-! # Packaging regular paths as measurable random elements. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.F04.CanonicalLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma cadlag_version {X : Ω → CoordinatePath} (hm : Measurable X)
    (hc : ∀ᵐ ω ∂P, IsCadlag (X ω)) :
    ∃ φ : Ω → CadlagPath, Measurable φ ∧ ∀ᵐ ω ∂P, (φ ω).val = X ω := by
  obtain ⟨B, hB, hBm, hB0⟩ := exists_measurable_superset_of_null (ae_iff.mp hc)
  let G := Bᶜ
  have hG : ∀ ω ∈ G, IsCadlag (X ω) := by
    intro ω hω
    by_contra hn
    exact hω (hB hn)
  have hGm : MeasurableSet G := hBm.compl
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := measure_eq_zero_iff_ae_notMem.mp hB0
  let φ : Ω → CadlagPath := fun ω =>
    if h : ω ∈ G then ⟨X ω, hG ω h⟩ else ⟨fun _ => 0, IsCadlag.const⟩
  have hφ : Measurable φ := by
    have he : (fun ω => (φ ω).val) = G.indicator X := by
      funext ω
      by_cases h : ω ∈ G <;> simp [φ, h] <;> rfl
    have hmv : Measurable (fun ω => (φ ω).val) := by
      rw [he]
      exact hm.indicator hGm
    exact hmv.subtype_mk
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hGae] with ω hω
  simp only [φ, dif_pos hω]

lemma law_map {E : Type*} [MeasurableSpace E] {ν : Measure E}
    {φ : Ω → CadlagPath} (hφ : Measurable φ) {f : CadlagPath → E} (hf : Measurable f)
    (h : HasLaw (fun ω => f (φ ω)) ν P) : HasLaw f ν (P.map φ) := by
  refine ⟨hf.aemeasurable, ?_⟩
  rw [Measure.map_map hf hφ]
  exact h.map_eq

theorem pair_law [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ × ℝ}
    (hm : ∀ t, Measurable (X t))
    (hL : MoT.Lev.IsLevy (fun t ω => (X t ω).1) P)
    (hR : MoT.Lev.IsLevy (fun t ω => (X t ω).2) P)
    (hi : IndepFun (fun ω t => (X t ω).1) (fun ω t => (X t ω).2) P)
    (hl : ∀ t, HasLaw (fun ω => (X t ω).1) (cauchyMeasure 0 (cauchyTimeScale t)) P)
    (hr : ∀ t, HasLaw (fun ω => (X t ω).2) (cauchyMeasure 0 (cauchyTimeScale t)) P) :
    ∃ Q : Measure CadlagPath, IsCauchyPairLaw Q := by
  have hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω) := by
    filter_upwards [hL.cadlag, hR.cadlag] with ω hωL hωR
    exact hωL.continuous_comp₂ hωR (φ := fun x y : ℝ => (x, y)) continuous_id
  obtain ⟨φ, hφ, he⟩ := cadlag_version (Measurable.of_eval hm) hc
  have hmL : ∀ t, Measurable (fun w : CadlagPath => (w.val t).1) := fun t =>
    ((measurable_pi_apply t).comp measurable_subtype_coe).fst
  have hmR : ∀ t, Measurable (fun w : CadlagPath => (w.val t).2) := fun t =>
    ((measurable_pi_apply t).comp measurable_subtype_coe).snd
  have heL : ∀ᵐ ω ∂P, ∀ t, (X t ω).1 = ((φ ω).val t).1 := by
    filter_upwards [he] with ω hω t
    exact (congrArg (fun w : CoordinatePath => (w t).1) hω).symm
  have heR : ∀ᵐ ω ∂P, ∀ t, (X t ω).2 = ((φ ω).val t).2 := by
    filter_upwards [he] with ω hω t
    exact (congrArg (fun w : CoordinatePath => (w t).2) hω).symm
  refine ⟨P.map φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
  · exact Transfer.levy_map hmL
      (fun w => w.property.continuous_comp continuous_fst) hφ (Transfer.levy_congr hL heL)
  · exact Transfer.levy_map hmR
      (fun w => w.property.continuous_comp continuous_snd) hφ (Transfer.levy_congr hR heR)
  · apply (Transfer.independent_pair_map_iff hφ (Measurable.of_eval hmL) (Measurable.of_eval hmR)).mpr
    exact hi.congr (heL.mono fun ω hω => funext hω) (heR.mono fun ω hω => funext hω)
  · intro t
    exact law_map hφ (hmL t) ((hl t).congr (heL.mono fun ω hω => (hω t).symm))
  · intro t
    exact law_map hφ (hmR t) ((hr t).congr (heR.mono fun ω hω => (hω t).symm))

#print axioms pair_law

end CriticalFK.F04.CanonicalLaw
