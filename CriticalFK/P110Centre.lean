import CriticalFK.P110Shift

/-! P110: a Borel set of fields with a well defined centre, on which the translation to the centre is a Borel map
(Lusin and Souslin). Nothing is assumed on the measurability of the centre itself. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Real
namespace CriticalFK.P110
open CriticalFK.S04

instance : StandardBorelSpace StripField := LQGMetric.standardBorelSpace_distOn _

/-- `T` is a set of fields with a centre and `C` puts the centre at `0`. -/
structure Centred (γ : ℝ) (P : Measure StripField) (T : Set StripField) (C : StripField → StripField) : Prop where
  setMeas : MeasurableSet T
  meas : Measurable C
  ae : ∀ᵐ h ∂P, h ∈ T ∧ C h = h
  inv : ∀ (h : StripField) (t : ℝ), tra γ t h ∈ T ↔ h ∈ T
  shift : ∀ (h : StripField) (t : ℝ), C (tra γ t h) = C h
  centre : ∀ h ∈ T, tra γ (S05.fieldGauge h) h = C h

theorem exists_centre (γ : ℝ) {P : Measure StripField} (hP : ∀ᵐ h ∂P, Nice h ∧ S05.fieldGauge h = 0) :
    ∃ T C, Centred γ P T C := by
  obtain ⟨S, hS, hSm, hS1⟩ := ae_iff_exists_measurableSet_conull hP
  let Θ : StripField × ℝ → StripField := fun q => tra γ q.2 q.1
  have hΘ : Measurable Θ := measurable_tra γ
  have hi : InjOn Θ (S ×ˢ univ) := by
    rintro ⟨h, s⟩ hq ⟨k, t⟩ hq' (e : tra γ s h = tra γ t k)
    have h1 := hS h hq.1
    have h2 := hS k hq'.1
    have h3 := congrArg S05.fieldGauge e
    rw [gauge_tra h1.1, gauge_tra h2.1, h1.2, h2.2] at h3
    have h4 : s = t := by linarith
    subst h4
    have h5 := congrArg (tra γ (-s)) e
    rw [tra_tra, tra_tra, neg_add_cancel, tra_zero, tra_zero] at h5
    rw [h5]
  let T := Θ '' (S ×ˢ univ)
  have hIm : ∀ B : Set StripField, MeasurableSet B → MeasurableSet (Θ '' ((S ∩ B) ×ˢ univ)) := fun B hB =>
    ((hSm.inter hB).prod MeasurableSet.univ).image_of_measurable_injOn hΘ (hi.mono (prod_mono inter_subset_left subset_rfl))
  have hT : MeasurableSet T := (hSm.prod MeasurableSet.univ).image_of_measurable_injOn hΘ hi
  classical
  let C : StripField → StripField := fun h => if H : ∃ k ∈ S, ∃ t, tra γ t k = h then H.choose else 0
  have hC : ∀ k ∈ S, ∀ t, C (tra γ t k) = k := fun k hk t => by
    have H : ∃ k' ∈ S, ∃ t', tra γ t' k' = tra γ t k := ⟨k, hk, t, rfl⟩
    simp only [C]
    rw [dite_eq_left H]
    obtain ⟨h1, t', h2⟩ := H.choose_spec
    exact congrArg Prod.fst (hi (x₁ := (H.choose, t')) (x₂ := (k, t)) ⟨h1, trivial⟩ ⟨hk, trivial⟩ h2)
  have hC0 : ∀ h, h ∉ T → C h = 0 := fun h hh => by
    simp only [C]
    exact dite_eq_right fun ⟨k, hk, t, e⟩ => hh ⟨(k, t), ⟨hk, trivial⟩, e⟩
  have hinv : ∀ (h : StripField) (t : ℝ), h ∈ T → tra γ t h ∈ T := by
    rintro _ t ⟨⟨k, s⟩, hq, rfl⟩
    exact ⟨(k, t + s), hq, (tra_tra γ t s k).symm⟩
  have hinv' : ∀ (h : StripField) (t : ℝ), tra γ t h ∈ T ↔ h ∈ T := fun h t => ⟨fun h' => by
    have := hinv _ (-t) h'
    rwa [tra_tra, neg_add_cancel, tra_zero] at this, hinv h t⟩
  refine ⟨T, C, hT, fun B hB => ?_, ?_, hinv', fun h t => ?_, ?_⟩
  · have e : C ⁻¹' B = Θ '' ((S ∩ B) ×ˢ univ) ∪ (Tᶜ ∩ {_h | (0 : StripField) ∈ B}) := by
      ext h
      by_cases hh : h ∈ T
      · obtain ⟨⟨k, t⟩, hq, rfl⟩ := hh
        have h1 : C (Θ (k, t)) = k := hC k hq.1 t
        rw [mem_preimage, h1]
        constructor
        · intro hk; exact Or.inl ⟨(k, t), ⟨⟨hq.1, hk⟩, trivial⟩, rfl⟩
        · rintro (⟨q', hq', e'⟩ | h')
          · have := hi (x₁ := q') (x₂ := (k, t)) ⟨hq'.1.1, trivial⟩ hq e'
            rw [this] at hq'
            exact hq'.1.2
          · exact absurd ⟨_, hq, rfl⟩ h'.1
      · rw [mem_preimage, hC0 h hh]
        constructor
        · intro h'; exact Or.inr ⟨hh, h'⟩
        · rintro (⟨q', hq', e'⟩ | h')
          · exact absurd ⟨q', ⟨hq'.1.1, trivial⟩, e'⟩ hh
          · exact h'.2
    rw [e]
    exact (hIm B hB).union (hT.compl.inter (MeasurableSet.const _))
  · filter_upwards [hS1] with h hh
    have e : tra γ 0 h = h := tra_zero γ h
    refine ⟨⟨(h, 0), ⟨hh, trivial⟩, e⟩, ?_⟩
    have := hC h hh 0
    rwa [e] at this
  · by_cases hh : h ∈ T
    · obtain ⟨⟨k, s⟩, hq, rfl⟩ := hh
      show C (tra γ t (tra γ s k)) = C (tra γ s k)
      rw [tra_tra, hC k hq.1, hC k hq.1]
    · rw [hC0 h hh, hC0 _ fun h' => hh ((hinv' h t).1 h')]
  · rintro _ ⟨⟨k, s⟩, hq, rfl⟩
    have h1 := hS k hq.1
    show tra γ (S05.fieldGauge (tra γ s k)) (tra γ s k) = C (tra γ s k)
    rw [gauge_tra h1.1, h1.2, tra_tra, hC k hq.1, zero_sub, neg_add_cancel, tra_zero]

end CriticalFK.P110
