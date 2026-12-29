import CriticalFK.P32RecordReversal
import MoT.S32L1BG

/-! Symmetry identifies the Cauchy record clock as half-stable. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32.CauchyRecords
open MoT.Lev MoT.S32L1B RecordPath CauchyRegularity
universe u
variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

lemma record_index (hX : IsLevy X P) (hm : ∀ t, Measurable (X t))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P)
    (hpoint : ∀ a : ℝ, a ≠ 0 → ∀ᵐ ω ∂P, ∀ t, X t ω ≠ a)
    {β : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} (h0 : 0 < β) (h1 : β ≤ 1)
    (hℓ : IsLocalTime 𝓕 (fun ω => infSet (path X ω)) X β ℓ P) : β = (1 / 2 : ℝ) := by
  have hβ : β ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨h0, lt_of_le_of_ne h1 ?_⟩
    rintro rfl
    obtain ⟨ω, h2, h3⟩ := ((MoT.Pf.S02_B6b.localTime_one hℓ).and
      (not_record_at hX hm hLaw one_pos)).exists
    exact h3 (h2.1 ▸ mem_univ _)
  obtain ⟨φ, H⟩ := exists_phi.{u} hβ
  have L := H.law hℓ.sub (MoT.Pf.S02_B6b.ae_pathR hℓ)
  have he : ∀ s t : ℝ≥0, φ s t = P {ω | (infSet (path X ω) ∩ Icc s t).Nonempty} := by
    intro s t
    rw [← L.1 s t]
    apply measure_congr
    filter_upwards [ae_good hX hm hLaw, ae_unbounded hX hm hLaw, hℓ.range]
      with ω hg hb hr
    have hF : MoT.Pf.S02_B4a.Good (infSet (path X ω)) := ⟨hg.isClosed, hg.zero_mem, hb⟩
    have he : closure (range fun v => invR (path ℓ ω) v) = infSet (path X ω) := hr.symm
    apply propext
    rw [he]
    constructor
    · intro hh
      exact ⟨_, (MoT.Pf.S02_B4a.nx_spec hF s).1,
        (MoT.Pf.S02_B4a.nx_spec hF s).2, hh⟩
    · rintro ⟨v, hv, hsv, hvt⟩
      exact (MoT.Pf.S02_B4a.nx_le hv hsv).trans hvt
  have hadd : ∀ s t, 0 < s → s < t → φ s t + φ (t - s) t = 1 := by
    intro s t hs hst
    rw [he, he]
    exact record_meets_add hX hm hLaw hpoint hs hst
  have hh := wgt_add H.meas hadd
  rw [H.wgt, ← ENNReal.ofReal_add h0.le h0.le, ENNReal.ofReal_eq_one] at hh
  linarith

lemma exists_half_localTime (hX : IsLevy X P) (hm : ∀ t, Measurable (X t))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P)
    (hpoint : ∀ a : ℝ, a ≠ 0 → ∀ᵐ ω ∂P, ∀ t, X t ω ≠ a) :
    ∃ ℓ : ℝ≥0 → Ω → ℝ≥0,
      IsLocalTime (augFilt X P) (fun ω => infSet (path X ω)) X (1 / 2) ℓ P := by
  obtain ⟨β, h0, h1, ℓ, hℓ⟩ := exists_localTime hX hm hLaw
  have he := record_index hX hm hLaw hpoint h0 h1 hℓ
  exact ⟨ℓ, he ▸ hℓ⟩

#print axioms record_index
#print axioms exists_half_localTime
end CriticalFK.P32.CauchyRecords
