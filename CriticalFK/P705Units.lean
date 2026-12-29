import CriticalFK.P705Values

/-! P705: a change of the passage unit by a constant factor. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P705
open I01

theorem weight_add (ξ : ℝ) (m i : ℤ) : S18.weight ξ i = S18.weight ξ m * S18.weight ξ (i - m) := by
  unfold S18.weight
  rw [← Real.rpow_add two_pos]
  congr 1
  push_cast
  ring

theorem div_iso {c : ℝ≥0∞} (h0 : c ≠ 0) (h1 : c ≠ ∞) : ∃ e : ℝ≥0∞ ≃o ℝ≥0∞, ∀ t, e t = t / c := by
  have h2 : c⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 h1
  have h3 : c⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 h0
  refine ⟨⟨⟨fun t => t / c, fun t => t * c, fun t => ENNReal.div_mul_cancel h0 h1,
    fun t => ENNReal.mul_div_cancel_right h0 h1⟩, fun {s t} => ?_⟩, fun t => rfl⟩
  refine ⟨fun h => ?_, fun h => ENNReal.div_le_div_right h c⟩
  have := mul_le_mul_left h c
  simpa only [Equiv.coe_fn_mk, ENNReal.div_mul_cancel h0 h1] using this

section Array
variable {W : ℕ → Type} {a b : S12.ObservationArray W} {c : ℝ≥0∞}

theorem lower_div (h0 : c ≠ 0) (h1 : c ≠ ∞) (h : ∀ j q k, b.value j q k = a.value j q k / c) (q : ℕ) :
    b.lowerProfile q = a.lowerProfile q / c := by
  obtain ⟨e, he⟩ := div_iso h0 h1
  simp only [S12.ObservationArray.lowerProfile, h, ENNReal.iSup_div]
  refine iSup_congr fun k => ?_
  simp only [← he]
  exact (OrderIso.liminf_apply e).symm

theorem upper_div (h0 : c ≠ 0) (h1 : c ≠ ∞) (h : ∀ j q k, b.value j q k = a.value j q k / c) (q : ℕ) :
    b.upperProfile q = a.upperProfile q / c := by
  obtain ⟨e, he⟩ := div_iso h0 h1
  simp only [S12.ObservationArray.upperProfile, h, ENNReal.iSup_div]
  refine iSup_congr fun k => ?_
  simp only [← he]
  exact (OrderIso.limsup_apply e).symm

end Array

/-- T' has the length units of T, and its passage units are l times those of T. -/
def Rescaled (T T' : CostUnits) (l : ℝ) : Prop :=
  (∀ a j, T'.passage a j = T.passage a j * l) ∧ T'.length = T.length

theorem placed_value {T T' : CostUnits} {l : ℝ} (hl : 0 < l) (h : Rescaled T T' l)
    (x : ℕ → Σ k : ℕ, FiniteSample k) (f : ℕ → C(ST1.Sphere,ST1.Sphere)) (a j q k : ℕ) :
    (placedPassage x f (T'.passage a)).value j q k =
      (placedPassage x f (T.passage a)).value j q k / ENNReal.ofReal l := by
  have h0 : ENNReal.ofReal l ≠ 0 := (ENNReal.ofReal_pos.2 hl).ne'
  unfold S12.ObservationArray.value
  rw [ENNReal.iInf_div_of_ne h0 ENNReal.ofReal_ne_top]
  refine iInf_congr fun w => ?_
  change ENNReal.ofReal _ = ENNReal.ofReal _ / _
  rw [h.1, ← div_div, ENNReal.ofReal_div_of_pos hl]

variable {Ω : Type} [MeasurableSpace Ω]

theorem profiles_rescaled {T T' : CostUnits} {l : ℝ} (hl : 0 < l) (h : Rescaled T T' l) (g : ReadChart)
    (y : RawSurfaceData Ω) (ω : Ω) (a q : ℕ) :
    (surfaceProfiles g y T' ω a q).1 = ((surfaceProfiles g y T ω a q).1.1 / ENNReal.ofReal l,
      (surfaceProfiles g y T ω a q).1.2 / ENNReal.ofReal l) := by
  have h0 : ENNReal.ofReal l ≠ 0 := (ENNReal.ofReal_pos.2 hl).ne'
  exact Prod.ext (lower_div h0 ENNReal.ofReal_ne_top (fun j q k => placed_value hl h _ _ a j q k) q)
    (upper_div h0 ENNReal.ofReal_ne_top (fun j q k => placed_value hl h _ _ a j q k) q)

theorem limits_rescaled {T T' : CostUnits} {l : ℝ} (hl : 0 < l) (h : Rescaled T T' l) {y : RawSurfaceData Ω}
    (hy : HasSurfaceLimits y T) : HasSurfaceLimits y T' := by
  have h0 : ENNReal.ofReal l ≠ 0 := (ENNReal.ofReal_pos.2 hl).ne'
  let D : StageValues → StageValues := fun v a q k => ((v a q k).1 / ENNReal.ofReal l,(v a q k).2)
  have hD : Continuous D := by
    refine continuous_pi fun a => continuous_pi fun q => continuous_pi fun k => ?_
    have h1 : Continuous fun v : StageValues => v a q k :=
      (continuous_apply k).comp ((continuous_apply q).comp (continuous_apply a))
    exact ((ENNReal.continuous_div_const _ h0).comp (continuous_fst.comp h1)).prodMk (continuous_snd.comp h1)
  have hDm : Measurable D := by
    refine Measurable.of_eval fun a => Measurable.of_eval fun q => Measurable.of_eval fun k => ?_
    have h1 : Measurable fun v : StageValues => v a q k :=
      (measurable_pi_apply k).comp ((measurable_pi_apply q).comp (measurable_pi_apply a))
    exact (h1.fst.div_const _).prodMk h1.snd
  have hv (g : ReadChart) (j : ℕ) : surfaceValues g y T' j = D ∘ surfaceValues g y T j := by
    funext ω a q k
    refine Prod.ext (placed_value hl h _ _ a j q k) ?_
    change (placedLength _ (T'.length a)).value j q k = (placedLength _ (T.length a)).value j q k
    rw [h.2]
  have hp (g : ReadChart) : surfaceProfiles g y T' = fun ω a q =>
      (((surfaceProfiles g y T ω a q).1.1 / ENNReal.ofReal l,(surfaceProfiles g y T ω a q).1.2 / ENNReal.ofReal l),
        (surfaceProfiles g y T ω a q).2) := by
    funext ω a q
    refine Prod.ext (profiles_rescaled hl h g y ω a q) ?_
    change ((placedLength _ (T'.length a)).lowerProfile q,(placedLength _ (T'.length a)).upperProfile q) =
      ((placedLength _ (T.length a)).lowerProfile q,(placedLength _ (T.length a)).upperProfile q)
    rw [h.2]
  refine fun g => ⟨fun j => ?_, ?_, fun hg => ?_, (hy g).2.2.2.mono fun ω h1 a q => ?_⟩
  · rw [hv]; exact hDm.comp ((hy g).1 j)
  · rw [hp]
    refine Measurable.of_eval fun a => Measurable.of_eval fun q => ?_
    have h1 : Measurable fun ω => surfaceProfiles g y T ω a q :=
      (measurable_pi_apply q).comp ((measurable_pi_apply a).comp (hy g).2.1)
    exact ((h1.fst.fst.div_const _).prodMk (h1.fst.snd.div_const _)).prodMk h1.snd
  · filter_upwards [(hy g).2.2.1 hg] with ω ⟨v, hω⟩
    exact ⟨D v, by simp only [hv]; exact (hD.tendsto v).comp hω⟩
  · rw [hp]
    exact ⟨congrArg (· / ENNReal.ofReal l) (h1 a q).1, (h1 a q).2⟩

theorem ordinary_rescaled (x : OrdinaryData Ω) (ξ : ℝ) (m i : ℤ) (r : ℕ → ℕ) :
    Rescaled (ordinaryUnits x ξ m r) (ordinaryUnits x ξ i r) (S18.weight ξ (i - m)) :=
  ⟨fun a j => by
    change x.unit (r j) * _ = x.unit (r j) * _ * _
    rw [weight_add ξ m i, mul_assoc], rfl⟩

end CriticalFK.P705
