import CriticalFK.P32RecordRegen
import CriticalFK.P32RecordFixed

/-! A measurable compact minimum and its atomless law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32.CauchyRecords
open MoT.Lev MoT.S32L1B RecordPath CauchyRegularity

def minimumGrid (t : ℝ≥0) : Set ℝ≥0 := (exists_refl (zero_le : 0 ≤ t)).choose

lemma minimumGrid_spec (t : ℝ≥0) : Refl t (minimumGrid t) :=
  (exists_refl (zero_le : 0 ≤ t)).choose_spec.1

def minimumCode (t : ℝ≥0) (x : ℝ≥0 → ℝ) : ℝ := -hgt (minimumGrid t) x

lemma measurable_minimumCode (t : ℝ≥0) : Measurable (minimumCode t) :=
  (measurable_hgt (minimumGrid_spec t).count).neg

lemma minimumCode_eq {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (t : ℝ≥0) :
    minimumCode t x = infOn x 0 t := by
  rw [minimumCode, hgt_infOn (minimumGrid_spec t)
    (fun r => continuousWithinAt_Ioi_iff_Ici.1 (hx.isRightContinuous r))
    (bddBelow_cadlag hx t), neg_neg]

lemma minimumCode_eq_of_min {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {t u : ℝ≥0}
    (hu : u ≤ t) (hmin : ∀ r ≤ t, x u ≤ x r) : minimumCode t x = x u := by
  rw [minimumCode_eq hx]
  exact le_antisymm (csInf_le (bddBelow_cadlag hx t) ⟨u, ⟨zero_le, hu⟩, rfl⟩)
    (le_csInf ⟨x u, u, ⟨zero_le, hu⟩, rfl⟩ (by rintro _ ⟨r, hr, rfl⟩; exact hmin r hr.2))

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}

lemma minimumCode_adapted {𝓕 : Filtration ℝ≥0 mΩ} (ha : Adapted 𝓕 X) (t : ℝ≥0) :
    Measurable[𝓕 t] (fun ω => minimumCode t (path X ω)) := by
  have := (minimumGrid_spec t).count.to_subtype
  exact (Measurable.iSup fun v : minimumGrid t =>
    ((ha v).mono (𝓕.mono ((minimumGrid_spec t).le v v.2)) le_rfl).neg).neg

lemma minimumCode_diffuse (hX : IsLevy X P) (hm : ∀ t, Measurable (X t))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P)
    (hpoint : ∀ a : ℝ, a ≠ 0 → ∀ᵐ ω ∂P, ∀ t, X t ω ≠ a)
    {t : ℝ≥0} (ht : 0 < t) (a : ℝ) :
    ∀ᵐ ω ∂P, minimumCode t (path X ω) ≠ a := by
  by_cases ha : a = 0
  · subst a
    filter_upwards [ae_good hX hm hLaw, ae_falls hX hm hLaw] with ω hg hf he
    obtain ⟨s, hs, hv⟩ := hf t ht
    rw [minimumCode_eq hg.cadlag] at he
    have hh := csInf_le (bddBelow_cadlag hg.cadlag t) ⟨s, ⟨zero_le, hs⟩, rfl⟩
    change infOn (path X ω) 0 t ≤ X s ω at hh
    rw [he] at hh
    exact (not_lt_of_ge hh) hv
  · filter_upwards [ae_good hX hm hLaw, hpoint a ha] with ω hg hp he
    obtain ⟨u, hu, hmin⟩ := hg.attains (zero_le : 0 ≤ t)
    have hh := minimumCode_eq_of_min hg.cadlag hu.2 (fun r hr => hmin r ⟨zero_le, hr⟩)
    exact hp u (hh.symm.trans he)

#print axioms minimumCode_diffuse
end CriticalFK.P32.CauchyRecords
