import CriticalFK.P32CauchyUnbounded
import CriticalFK.P32RecordMeas
import MoT.LevRegen

/-! Regeneration of the closed Cauchy record set with its observed process. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32.CauchyRecords
open MoT.Lev MoT.S32L1A RecordPath CauchyRegularity
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

lemma ae_unbounded (hX : IsLevy X P) (hm : ∀ t, Measurable (X t))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P) :
    ∀ᵐ ω ∂P, ¬ BddAbove (infSet (path X ω)) := by
  filter_upwards [ae_good hX hm hLaw, unbounded_below hX hm hLaw] with ω hg hb
  exact hg.unbounded hb

lemma ae_next (hX : IsLevy X P) (hm : ∀ t, Measurable (X t))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P) :
    ∀ᵐ ω ∂P, next (infSet (path X ω)) = nxt (path X ω) := by
  filter_upwards [ae_good hX hm hLaw, ae_unbounded hX hm hLaw] with ω hg hb
  exact hg.next_eq hb

lemma regenerative (hX : IsLevy X P) (h𝓕 : IsIncrFilt 𝓕 X P)
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P) :
    IsRegen 𝓕 (fun ω => infSet (path X ω)) X P := by
  have hm : ∀ t, Measurable (X t) := fun t => (h𝓕.adapted t).mono (𝓕.le t) le_rfl
  have hpairm : Measurable fun x : ℝ≥0 → ℝ => (nxt x, x) := measurable_nxt.prodMk measurable_id
  refine ⟨h𝓕.null, ?_, ?_, ae_unbounded hX hm hLaw, ?_, ?_, h𝓕.adapted,
    hX.cadlag, hX.zero, ?_⟩
  · exact (ae_good hX hm hLaw).mono fun ω h => h.isClosed
  · exact (ae_good hX hm hLaw).mono fun ω h => h.zero_mem
  · intro c hc
    have hY := levy_rescale hX c (inv_pos.2 hc)
    have hmY := fun t => (hm (c⁻¹ * t)).const_mul (c : ℝ)
    have hYL := scale_law hLaw hc
    refine ident_congr ((scale_ident hX hLaw hc).comp measurable_nxt) ?_ ?_
    · filter_upwards [hX.cadlag, ae_next hY hmY hYL] with ω hx he
      rw [scale_record_set hx hc hc]
      exact he.symm
    · exact (ae_next hX hm hLaw).mono fun ω h => h.symm
  · intro s t hst
    refine ⟨{ω | path X ω ∈ Meets s t}, ?_, ?_⟩
    · exact @measurableSet_meets Ω (𝓕 t) (path X) s t hst
        fun u hu => (h𝓕.adapted u).mono (𝓕.mono hu) le_rfl
    · filter_upwards [ae_good hX hm hLaw] with ω h
      exact propext (h.meets_iff hst).symm
  · intro S hS hSF
    obtain ⟨hid, hind⟩ := F04.Markov.strong_markov_path hX h𝓕 S hS
    let Z : Ω → ℝ≥0 → ℝ := fun ω t => X (S ω + t) ω - X (S ω) ω
    have hpair : ∀ᵐ ω ∂P,
        (next (shiftSet (infSet (path X ω)) (S ω)), Z ω) = (nxt (Z ω), Z ω) := by
      filter_upwards [ae_good hX hm hLaw, ae_unbounded hX hm hLaw, hSF] with ω h1 h2 h3
      have h4 : shiftSet (infSet (path X ω)) (S ω) = infSet (Z ω) := h1.shiftSet_eq h3
      have h5 : ¬ BddAbove (infSet (Z ω)) := by
        rw [← h4]
        rintro ⟨T, hT⟩
        refine h2 ⟨S ω + T, fun u hu => ?_⟩
        rcases le_total (S ω) u with h6 | h6
        · have h7 : u - S ω ∈ shiftSet (infSet (path X ω)) (S ω) := by
            show S ω + (u - S ω) ∈ infSet (path X ω)
            rwa [add_tsub_cancel_of_le h6]
          exact tsub_le_iff_left.1 (hT h7)
        · exact h6.trans le_self_add
      rw [h4, show next (infSet (Z ω)) = nxt (Z ω) from (h1.shift (S ω)).next_eq h5]
    refine ⟨ident_congr (hid.comp hpairm) (hpair.mono fun ω h => h.symm) ?_,
      fun G hG A hA => ?_⟩
    · exact (ae_next hX hm hLaw).mono fun ω h => Prod.ext h.symm rfl
    · have hB : MeasurableSet[MeasurableSpace.comap Z MeasurableSpace.pi]
          {ω | (nxt (Z ω), Z ω) ∈ A} := ⟨_, hpairm hA, rfl⟩
      have hAe : ({ω | (next (shiftSet (infSet (path X ω)) (S ω)), Z ω) ∈ A} : Set Ω)
          =ᵐ[P] {ω | (nxt (Z ω), Z ω) ∈ A} := by
        filter_upwards [hpair] with ω h
        exact propext (by show _ ∈ A ↔ _ ∈ A; rw [h])
      have hAG : (G ∩ {ω | (next (shiftSet (infSet (path X ω)) (S ω)), Z ω) ∈ A} : Set Ω)
          =ᵐ[P] (G ∩ {ω | (nxt (Z ω), Z ω) ∈ A} : Set Ω) := by
        filter_upwards [hpair] with ω h
        exact propext (and_congr_right fun _ => by show _ ∈ A ↔ _ ∈ A; rw [h])
      rw [measure_congr hAG, measure_congr hAe]
      exact (Indep_iff _ _ P).1 hind G _ hG hB

lemma exists_localTime (hX : IsLevy X P) (hm : ∀ t, Measurable (X t))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧ ∃ ℓ : ℝ≥0 → Ω → ℝ≥0,
      IsLocalTime (augFilt X P) (fun ω => infSet (path X ω)) X β ℓ P :=
  lemma_2_1 (regenerative hX (F04.Markov.natural_increment_filtration hX hm) hLaw)

#print axioms regenerative
#print axioms exists_localTime
end CriticalFK.P32.CauchyRecords
