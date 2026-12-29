import CriticalFK.P1049Representatives

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P1049
open S49 ST3 P719 P890

theorem indicator_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {B : Set X} (hB : MeasurableSet B) :
    (∫⁻ y, B.indicator (fun _ => (1 : ℝ≥0∞)) y ∂μ) = μ B :=
  lintegral_indicator_one hB

theorem indicator_eq_off_envelope {X : Type*} {E B Z : Set X}
    (hsub : symmDiff E B ⊆ Z) {y : X} (hy : y ∉ Z) :
    E.indicator (fun _ => (1 : ℝ≥0∞)) y = B.indicator (fun _ => 1) y := by
  by_cases he : y ∈ E <;> by_cases hb : y ∈ B
  · simp [he, hb]
  · exact (hy (hsub (Or.inl ⟨he, hb⟩))).elim
  · exact (hy (hsub (Or.inr ⟨hb, he⟩))).elim
  · simp [he, hb]

theorem avoid_of_indicator_integral_zero {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {u : X → Y}
    (hu : AEMeasurable u μ) {Z : Set Y} (hZ : MeasurableSet Z)
    (h : ∫⁻ x, Z.indicator (fun _ => (1 : ℝ≥0∞)) (u x) ∂μ = 0) :
    ∀ᵐ x ∂μ, u x ∉ Z := by
  have he := (lintegral_eq_zero_iff'
    ((measurable_const.indicator hZ).comp_aemeasurable hu)).1 h
  filter_upwards [he] with x hx
  intro hz
  simpa only [Function.comp_apply, indicator_of_mem hz, Pi.zero_apply, one_ne_zero] using hx

theorem cell_null_envelope (R : Reader) (law : RoundLaw R) {Z : Set Core}
    (hz : ∀ᵐ l ∂volume.restrict (Ioi (0 : ℝ)), coreLaw l Z = 0) :
    ∀ᵐ x ∂S44.duoLaw, ∀ s σ v, S44.cell s x σ = some v →
      coreLaw (total v.duo.1) Z = 0 := by
  have h := (ae_restrict_iff' measurableSet_Ioi).1 hz
  obtain ⟨N, hsub, hN, hn⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  filter_upwards [law.lengths, law.null_lengths N hN hn] with x hx havoid
  intro s σ v hv
  by_contra hbad
  apply havoid s σ v hv
  apply hsub
  change ¬ (total v.duo.1 ∈ Ioi 0 → coreLaw (total v.duo.1) Z = 0)
  exact fun hh => hbad (hh (hx.2.2 s σ v hv).2)

theorem root_avoids (R : Reader) (law : RoundLaw R) {Z : Set Core}
    (hZ : MeasurableSet Z)
    (hz : ∀ᵐ l ∂volume.restrict (Ioi (0 : ℝ)), coreLaw l Z = 0) :
    ∀ᵐ p ∂markedLaw, view R p ∉ Z := by
  apply avoid_of_indicator_integral_zero law.mview hZ
  calc _ = ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal l⁻¹ *
        ∫⁻ y, Z.indicator (fun _ => 1) y ∂coreLaw l :=
      law.outer (fun t => Z.indicator (fun _ => 1) t.2)
        ((measurable_const.indicator hZ).comp measurable_snd)
    _ = 0 := by
      apply (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [hz] with l hl
      rw [indicator_integral _ hZ, hl, mul_zero]

theorem cells_avoid (R : Reader) (law : RoundLaw R) {Z : Set Core}
    (hZ : MeasurableSet Z)
    (hz : ∀ᵐ l ∂volume.restrict (Ioi (0 : ℝ)), coreLaw l Z = 0)
    (s : Side) (σ : List ℕ) (hσ : σ ≠ []) :
    ∀ᵐ p ∂markedLaw.restrict (At s σ), view R (content s σ p) ∉ Z := by
  apply avoid_of_indicator_integral_zero (law.mcell s σ hσ).2 hZ
  calc _ = ∫⁻ x, (S44.cell s x σ).elim 0 (fun v =>
        ∫⁻ y, Z.indicator (fun _ => 1) y ∂coreLaw (total v.duo.1)) ∂S44.duoLaw :=
      law.cells s σ hσ (fun t => Z.indicator (fun _ => 1) t.2)
        ((measurable_const.indicator hZ).comp measurable_snd)
    _ = 0 := by
      apply (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [cell_null_envelope R law hz] with x hx
      cases hv : S44.cell s x σ with
      | none => rfl
      | some v =>
        simp only [Option.elim_some]
        rw [indicator_integral _ hZ, hx s σ v hv]

theorem transport_of : Transport := by
  intro R law E B Z hB hZ hsub hz
  have he : ∀ᵐ l ∂volume.restrict (Ioi (0 : ℝ)), coreLaw l E = coreLaw l B :=
    hz.mono fun l hl => measure_congr (ae_eq_of_envelope (coreLaw l) hsub hl)
  have hIB : Measurable (B.indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hB
  constructor
  · intro f hf
    calc _ = ∫⁻ p, f (total p.1.1) * B.indicator (fun _ => 1) (view R p) ∂markedLaw := by
          apply lintegral_congr_ae
          filter_upwards [root_avoids R law hZ hz] with p hp
          rw [indicator_eq_off_envelope hsub hp]
      _ = ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal l⁻¹ *
          ∫⁻ y, f l * B.indicator (fun _ => 1) y ∂coreLaw l :=
        law.outer (fun t => f t.1 * B.indicator (fun _ => 1) t.2)
          ((hf.comp measurable_fst).mul (hIB.comp measurable_snd))
      _ = _ := by
        apply lintegral_congr_ae
        filter_upwards [he] with l hl
        rw [lintegral_const_mul _ hIB, indicator_integral _ hB, hl]
  · intro s σ hσ f hf
    calc _ = ∫⁻ p in At s σ, f (total p.1.1) *
          B.indicator (fun _ => 1) (view R (content s σ p)) ∂markedLaw := by
          apply lintegral_congr_ae
          filter_upwards [cells_avoid R law hZ hz s σ hσ] with p hp
          rw [indicator_eq_off_envelope hsub hp]
      _ = ∫⁻ x, (S44.cell s x σ).elim 0 (fun v =>
          ∫⁻ y, f (total x.1) * B.indicator (fun _ => 1) y
            ∂coreLaw (total v.duo.1)) ∂S44.duoLaw :=
        law.cells s σ hσ (fun t => f t.1 * B.indicator (fun _ => 1) t.2)
          ((hf.comp measurable_fst).mul (hIB.comp measurable_snd))
      _ = _ := by
        apply lintegral_congr_ae
        filter_upwards [cell_null_envelope R law hz] with x hx
        cases hv : S44.cell s x σ with
        | none => rfl
        | some v =>
          simp only [Option.elim_some]
          rw [lintegral_const_mul _ hIB, indicator_integral _ hB,
            measure_congr (ae_eq_of_envelope (coreLaw (total v.duo.1))
              hsub (hx s σ v hv))]

end CriticalFK.P1049

#print axioms CriticalFK.P1049.transport_of
